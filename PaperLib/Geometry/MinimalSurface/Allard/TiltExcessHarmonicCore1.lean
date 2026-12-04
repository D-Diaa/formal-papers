/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicityCore1
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Tilt-Excess Inequality, Lipschitz Approximation, and Vitali Covering

Core regularity infrastructure for rectifiable `k`-varifolds in `ℝⁿ` with bounded generalized
mean curvature:
1. Projections onto orthogonal complements, Hilbert–Schmidt norm, scale-invariant `L²` tilt and
   height excesses, and the Caccioppoli / tilt-excess inequality bounding tilt excess on a
   half-ball by height excess plus a mean-curvature term.
2. Lipschitz graph approximation of cone-bounded sets via coordinatewise McShane–Whitney
   extension.
3. The bad tilt-excess set and the finite Vitali `5r`-covering lemma in metric spaces.

All results are proved under standard Lean axioms.

## Main definitions

- `perpProj`: orthogonal projection `P_P^⊥ = id - P_P` onto the orthogonal complement `Pᗮ`.
- `hsNormSq`: squared Hilbert–Schmidt norm of a continuous linear endomorphism of `ℝⁿ`.
- `tiltExcess`: scale-invariant `L²` tilt excess of a rectifiable varifold relative to a plane.
- `heightExcess`: scale-invariant `L²` height excess of a rectifiable varifold relative to a
  plane.
- `IsConeBounded`: cone-boundedness predicate for subsets over a linear subspace.
- `badTiltSet`: points in `B(x₀, r/2)` where the tilt excess exceeds `δ` at some scale in
  `(0, r/2]`.

## Main results

- `hsNormSq_planeProj_sub_eq`: Hilbert–Schmidt identity `‖P_S - P_P‖_HS² = 2 ‖P_P^⊥ ∘ P_S‖_HS²`
  for subspaces of equal dimension.
- `caccioppoli_tiltExcess_inequality`: Caccioppoli / tilt-excess inequality for rectifiable
  varifolds with bounded generalized mean curvature.
- `stationary_tiltExcess_inequality`: specialization of the tilt-excess inequality to
  stationary varifolds.
- `exists_lipschitz_graph_of_isConeBounded`: McShane–Whitney Lipschitz graph approximation of
  cone-bounded sets.
- `finite_vitali_five_covering`: finite Vitali `5r`-covering lemma in pseudo-metric spaces.

## References

- William K. Allard, *On the First Variation of a Varifold*, Annals of Mathematics 95 (1972),
  no. 3, 417–491. DOI: `10.2307/1970868`.
- Leon Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for
  Mathematical Analysis, Australian National University, Vol. 3, 1984.
-/

public section

namespace PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonic

open scoped BigOperators NNReal
open MeasureTheory Filter Topology
open PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity

/-! ### Section 1: Projections, Hilbert–Schmidt Norm, and Tilt/Height Excess -/

/-- Orthogonal projection onto the orthogonal complement `Pᗮ` of a subspace `P ⊆ ℝⁿ`. -/
@[expose]
noncomputable def perpProj {n : ℕ} (P : Submodule ℝ (Euc n)) : Euc n →L[ℝ] Euc n :=
  ContinuousLinearMap.id ℝ (Euc n) - planeProj P

/-- Squared Hilbert–Schmidt (Frobenius) norm of a continuous linear operator on `ℝⁿ`. -/
@[expose]
noncomputable def hsNormSq {n : ℕ} (A : Euc n →L[ℝ] Euc n) : ℝ :=
  ∑ i : Fin n, ‖A (EuclideanSpace.single i (1 : ℝ))‖ ^ 2

/-- Scale-invariant tilt excess of a `k`-varifold `V` relative to a subspace `P` on `B(x₀, r)`. -/
@[expose]
noncomputable def tiltExcess {n k : ℕ} (V : RectifiableVarifold n k)
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) (r : ℝ) : ℝ :=
  r⁻¹ ^ k *
    ∫ y in Metric.ball x₀ r, hsNormSq (planeProj (V.tangentPlane y) - planeProj P) ∂V.weight

/-- Scale-invariant `L²` height excess of `V` relative to `P` on `B(x₀, r)`. -/
@[expose]
noncomputable def heightExcess {n k : ℕ} (V : RectifiableVarifold n k)
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) (r : ℝ) : ℝ :=
  r⁻¹ ^ (k + 2) * ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight

/-- Definitional unfolding of `perpProj`. -/
theorem perpProj_def {n : ℕ} (P : Submodule ℝ (Euc n)) :
    perpProj P = ContinuousLinearMap.id ℝ (Euc n) - planeProj P := rfl

/-- Pointwise evaluation of `perpProj P`. -/
theorem perpProj_apply {n : ℕ} (P : Submodule ℝ (Euc n)) (x : Euc n) :
    perpProj P x = x - planeProj P x := rfl

/-- Annihilation of `planeProj P` by `perpProj P`. -/
@[simp]
theorem perpProj_planeProj {n : ℕ} (P : Submodule ℝ (Euc n)) (x : Euc n) :
    perpProj P (planeProj P x) = 0 := by
  rw [perpProj_apply, planeProj_idempotent, sub_self]

/-- Annihilation of `perpProj P` by `planeProj P`. -/
@[simp]
theorem planeProj_perpProj {n : ℕ} (P : Submodule ℝ (Euc n)) (x : Euc n) :
    planeProj P (perpProj P x) = 0 := by
  rw [perpProj_apply, map_sub, planeProj_idempotent, sub_self]

/-- Idempotence of the orthogonal complement projection `perpProj P`. -/
@[simp]
theorem perpProj_idempotent {n : ℕ} (P : Submodule ℝ (Euc n)) (x : Euc n) :
    perpProj P (perpProj P x) = perpProj P x := by
  rw [perpProj_apply, planeProj_perpProj, sub_zero]

/-- Symmetry (self-adjointness) of `perpProj P`. -/
theorem perpProj_selfAdjoint {n : ℕ} (P : Submodule ℝ (Euc n)) (x y : Euc n) :
    inner ℝ (perpProj P x) y = inner ℝ x (perpProj P y) := by
  simp only [perpProj_apply, inner_sub_left, inner_sub_right, planeProj_selfAdjoint P x y]

/-- Contraction bound `‖perpProj P x‖ ≤ ‖x‖`. -/
theorem norm_perpProj_le {n : ℕ} (P : Submodule ℝ (Euc n)) (x : Euc n) :
    ‖perpProj P x‖ ≤ ‖x‖ := by
  have hsq : ‖perpProj P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [perpProj_apply]
    linarith [norm_sq_planeProj_add_perp P x, sq_nonneg ‖planeProj P x‖]
  nlinarith [norm_nonneg (perpProj P x), norm_nonneg x]

/-- Definitional unfolding of `hsNormSq`. -/
theorem hsNormSq_def {n : ℕ} (A : Euc n →L[ℝ] Euc n) :
    hsNormSq A = ∑ i : Fin n, ‖A (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := rfl

/-- The squared Hilbert–Schmidt norm of the zero operator vanishes. -/
@[simp]
theorem hsNormSq_zero {n : ℕ} : hsNormSq (0 : Euc n →L[ℝ] Euc n) = 0 := by
  simp [hsNormSq_def]

/-- Definitional unfolding of `tiltExcess`. -/
theorem tiltExcess_def {n k : ℕ} (V : RectifiableVarifold n k)
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) (r : ℝ) :
    tiltExcess V P x₀ r =
      r⁻¹ ^ k *
        ∫ y in Metric.ball x₀ r,
          hsNormSq (planeProj (V.tangentPlane y) - planeProj P) ∂V.weight := rfl

/-- The tilt excess is nonnegative for `0 ≤ r`. -/
theorem tiltExcess_nonneg {n k : ℕ} (V : RectifiableVarifold n k)
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ tiltExcess V P x₀ r := by
  rw [tiltExcess_def]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr) k)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Definitional unfolding of `heightExcess`. -/
theorem heightExcess_def {n k : ℕ} (V : RectifiableVarifold n k)
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) (r : ℝ) :
    heightExcess V P x₀ r =
      r⁻¹ ^ (k + 2) * ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight := rfl

/-- The height excess is nonnegative for `0 ≤ r`. -/
theorem heightExcess_nonneg {n k : ℕ} (V : RectifiableVarifold n k)
    (P : Submodule ℝ (Euc n)) (x₀ : Euc n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ heightExcess V P x₀ r := by
  rw [heightExcess_def]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr) (k + 2))
    (integral_nonneg fun _ => sq_nonneg _)

/-- The squared Hilbert–Schmidt norm is nonnegative. -/
lemma hsNormSq_nonneg {n : ℕ} (A : Euc n →L[ℝ] Euc n) : 0 ≤ hsNormSq A := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Operator action is bounded by the Hilbert–Schmidt norm: `‖A w‖² ≤ ‖A‖_HS² ‖w‖²`. -/
lemma hsNormSq_apply_le {n : ℕ} (A : Euc n →L[ℝ] Euc n) (w : Euc n) :
    ‖A w‖ ^ 2 ≤ hsNormSq A * ‖w‖ ^ 2 := by
  have hw : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hAw : A w = ∑ i : Fin n, w i • A (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hw]
    simp [map_sum, map_smul]
  have hnorm : ‖A w‖ ≤ ∑ i : Fin n, ‖A (EuclideanSpace.single i (1 : ℝ))‖ * |w i| := by
    rw [hAw]
    calc
      ‖∑ i : Fin n, w i • A (EuclideanSpace.single i (1 : ℝ))‖
          ≤ ∑ i : Fin n, ‖w i • A (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖A (EuclideanSpace.single i (1 : ℝ))‖ * |w i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
  calc
    ‖A w‖ ^ 2
        ≤ (∑ i : Fin n, ‖A (EuclideanSpace.single i (1 : ℝ))‖ * |w i|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ i : Fin n, ‖A (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) * ∑ i : Fin n, |w i| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = hsNormSq A * ‖w‖ ^ 2 := by
          rw [hsNormSq, EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs]

/-- Adjoint symmetry of the Hilbert–Schmidt norm for composed orthogonal projections:
`‖P_S ∘ P_P^⊥‖_HS² = ‖P_P^⊥ ∘ P_S‖_HS²`. -/
lemma hsNormSq_planeProj_comp_perpProj {n : ℕ} (S P : Submodule ℝ (Euc n)) :
    hsNormSq ((planeProj S).comp (perpProj P)) =
      hsNormSq ((perpProj P).comp (planeProj S)) := by
  have hnorm : ∀ v : Euc n,
      ‖v‖ ^ 2 = ∑ j : Fin n, (inner ℝ (EuclideanSpace.single j (1 : ℝ)) v) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left]
    simp
  unfold hsNormSq
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [← planeProj_selfAdjoint S, ← perpProj_selfAdjoint P, real_inner_comm]

/-- For two subspaces `S, P ⊆ ℝⁿ` of equal dimension,
`‖P_S - P_P‖_HS² = 2 ‖P_P^⊥ ∘ P_S‖_HS²`. -/
lemma hsNormSq_planeProj_sub_eq {n : ℕ} (S P : Submodule ℝ (Euc n))
    (hdim : Module.finrank ℝ S = Module.finrank ℝ P) :
    hsNormSq (planeProj S - planeProj P) = 2 * hsNormSq ((perpProj P).comp (planeProj S)) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he : ∀ i : Fin n, e i = EuclideanSpace.single i (1 : ℝ) := fun i => by
    simp [e, EuclideanSpace.basisFun_apply]
  have hperp_norm_sq : ∀ (U : Submodule ℝ (Euc n)) (x : Euc n),
      ‖perpProj U x‖ ^ 2 = ‖x‖ ^ 2 - ‖planeProj U x‖ ^ 2 := by
    intro U x
    rw [perpProj_apply, norm_sub_sq_real, inner_planeProj_self]
    ring
  have hproj_expand : ∀ (U : Submodule ℝ (Euc n)) (x : Euc n),
      planeProj U x = ∑ k, inner ℝ ((stdOrthonormalBasis ℝ U k : U) : Euc n) x •
        ((stdOrthonormalBasis ℝ U k : U) : Euc n) := by
    intro U x
    set b := stdOrthonormalBasis ℝ U
    have hrep := (b.sum_repr' (U.orthogonalProjectionOnto x)).symm
    rw [planeProj_apply_eq_coe, hrep, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul]
    congr 1
    rw [Submodule.coe_inner, ← planeProj_apply_eq_coe, inner_planeProj_left]
  have hs_comp_proj : ∀ (U : Submodule ℝ (Euc n)) (T : Euc n →L[ℝ] Euc n),
      hsNormSq (T.comp (planeProj U)) =
        ∑ k, ‖T ((stdOrthonormalBasis ℝ U k : U) : Euc n)‖ ^ 2 := by
    intro U T
    set b := stdOrthonormalBasis ℝ U
    unfold hsNormSq
    have hterm : ∀ i : Fin n,
        ‖(T.comp (planeProj U)) (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
          ∑ k, ∑ l, (inner ℝ ((b k : U) : Euc n) (e i) * inner ℝ (e i) ((b l : U) : Euc n)) *
            inner ℝ (T ((b k : U) : Euc n)) (T ((b l : U) : Euc n)) := by
      intro i
      rw [← he i, ContinuousLinearMap.comp_apply, hproj_expand U (e i), map_sum]
      simp_rw [map_smul, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_comm (e i) ((b l : U) : Euc n)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l,
        (∑ i : Fin n, (inner ℝ ((b k : U) : Euc n) (e i) * inner ℝ (e i) ((b l : U) : Euc n)) *
          inner ℝ (T ((b k : U) : Euc n)) (T ((b l : U) : Euc n))) =
        (if k = l then (1 : ℝ) else 0) *
          inner ℝ (T ((b k : U) : Euc n)) (T ((b l : U) : Euc n)) := by
      intro l
      rw [← Finset.sum_mul, e.sum_inner_mul_inner, ← Submodule.coe_inner,
        orthonormal_iff_ite.mp b.orthonormal k l]
    simp [hinner]
  have hs_proj : ∀ (U : Submodule ℝ (Euc n)),
      hsNormSq (planeProj U) = (Module.finrank ℝ U : ℝ) := by
    intro U
    have h1 := hs_comp_proj U (ContinuousLinearMap.id ℝ (Euc n))
    simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply] at h1
    rw [h1]
    have hnorm : ∀ k : Fin (Module.finrank ℝ U),
        ‖((stdOrthonormalBasis ℝ U k : U) : Euc n)‖ ^ 2 = 1 := by
      intro k
      change ‖(stdOrthonormalBasis ℝ U) k‖ ^ 2 = 1
      rw [(stdOrthonormalBasis ℝ U).orthonormal.1 k, one_pow]
    simp [hnorm]
  have hcross : ∑ i : Fin n,
      inner ℝ (planeProj S (EuclideanSpace.single i (1 : ℝ)))
        (planeProj P (EuclideanSpace.single i (1 : ℝ))) =
      ∑ k, ‖planeProj P ((stdOrthonormalBasis ℝ S k : S) : Euc n)‖ ^ 2 := by
    set b := stdOrthonormalBasis ℝ S
    have hterm : ∀ i : Fin n,
        inner ℝ (planeProj S (EuclideanSpace.single i (1 : ℝ)))
          (planeProj P (EuclideanSpace.single i (1 : ℝ))) =
        ∑ k, inner ℝ ((b k : S) : Euc n) (e i) *
          inner ℝ (e i) (planeProj P ((b k : S) : Euc n)) := by
      intro i
      rw [← he i, hproj_expand S (e i), sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, ← planeProj_selfAdjoint P ((b k : S) : Euc n) (e i),
        real_inner_comm (e i) (planeProj P ((b k : S) : Euc n))]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e.sum_inner_mul_inner, inner_planeProj_self]
  have hlhs : hsNormSq (planeProj S - planeProj P) =
      (Module.finrank ℝ S : ℝ) -
        2 * ∑ k, ‖planeProj P ((stdOrthonormalBasis ℝ S k : S) : Euc n)‖ ^ 2 +
      (Module.finrank ℝ P : ℝ) := by
    unfold hsNormSq
    have hterm : ∀ i : Fin n,
        ‖(planeProj S - planeProj P) (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
          ‖planeProj S (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 -
            2 * inner ℝ (planeProj S (EuclideanSpace.single i (1 : ℝ)))
              (planeProj P (EuclideanSpace.single i (1 : ℝ))) +
            ‖planeProj P (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
      intro i
      rw [sub_apply, norm_sub_sq_real]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change hsNormSq (planeProj S) -
        2 * ∑ i : Fin n, inner ℝ (planeProj S (EuclideanSpace.single i (1 : ℝ)))
          (planeProj P (EuclideanSpace.single i (1 : ℝ))) +
        hsNormSq (planeProj P) = _
    rw [hs_proj S, hs_proj P, hcross]
  have hrhs : hsNormSq ((perpProj P).comp (planeProj S)) =
      (Module.finrank ℝ S : ℝ) -
        ∑ k, ‖planeProj P ((stdOrthonormalBasis ℝ S k : S) : Euc n)‖ ^ 2 := by
    rw [hs_comp_proj S (perpProj P)]
    simp_rw [hperp_norm_sq, Finset.sum_sub_distrib]
    have hnorm : ∀ k : Fin (Module.finrank ℝ S),
        ‖((stdOrthonormalBasis ℝ S k : S) : Euc n)‖ ^ 2 = 1 := by
      intro k
      change ‖(stdOrthonormalBasis ℝ S) k‖ ^ 2 = 1
      rw [(stdOrthonormalBasis ℝ S).orthonormal.1 k, one_pow]
    simp [hnorm]
  rw [hlhs, hrhs]
  have hdim' : (Module.finrank ℝ S : ℝ) = (Module.finrank ℝ P : ℝ) := by exact_mod_cast hdim
  linarith

/-- Exact tangential divergence formula for the Caccioppoli test field
`X(y) = φ(y)² • P_P^⊥(y - x₀)`. -/
lemma tangentialDiv_cutoff_perpProj {n : ℕ} (S P : Submodule ℝ (Euc n)) (x₀ y : Euc n)
    (φ : Euc n → ℝ) (hφ : DifferentiableAt ℝ φ y) :
    tangentialDiv S (fun z => (φ z) ^ 2 • perpProj P (z - x₀)) y =
      (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj S)) +
      2 * φ y * fderiv ℝ φ y (planeProj S (perpProj P (y - x₀))) := by
  have hf : HasFDerivAt (fun z => (φ z) ^ 2) ((2 * φ y) • fderiv ℝ φ y) y := by
    have h1 := hφ.hasFDerivAt.pow 2
    have h2 : ((2 : ℕ) • (φ y) ^ (2 - 1)) • fderiv ℝ φ y = (2 * φ y) • fderiv ℝ φ y := by
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rwa [h2] at h1
  have hg : HasFDerivAt (fun z => perpProj P (z - x₀)) (perpProj P) y := by
    have h1 := (perpProj P).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  have hfderiv :
      fderiv ℝ (fun z => (φ z) ^ 2 • perpProj P (z - x₀)) y =
        (φ y) ^ 2 • perpProj P +
          ((2 * φ y) • fderiv ℝ φ y).smulRight (perpProj P (y - x₀)) :=
    (hf.smul hg).fderiv
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [tangentialDiv_def, hfderiv]
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum, hsNormSq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply, ContinuousLinearMap.comp_apply]
    have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    set u := planeProj S (EuclideanSpace.single i (1 : ℝ))
    calc
      inner ℝ (b i) (planeProj S (perpProj P (planeProj S (b i))))
          = inner ℝ (EuclideanSpace.single i (1 : ℝ)) (planeProj S (perpProj P u)) := by
            rw [hbi]
      _ = inner ℝ u (perpProj P u) := by
            rw [← planeProj_selfAdjoint S]
      _ = inner ℝ u (perpProj P (perpProj P u)) := by
            rw [perpProj_idempotent]
      _ = inner ℝ (perpProj P u) (perpProj P u) := by
            rw [← perpProj_selfAdjoint]
      _ = ‖perpProj P u‖ ^ 2 := real_inner_self_eq_norm_sq _
  · have hsum :
        ∑ i : Fin n, (2 * φ y * fderiv ℝ φ y (planeProj S (b i))) *
            b.repr (planeProj S (perpProj P (y - x₀))) i =
          2 * φ y * fderiv ℝ φ y (planeProj S (perpProj P (y - x₀))) := by
      have h1 : ∀ i : Fin n,
          (2 * φ y * fderiv ℝ φ y (planeProj S (b i))) *
              b.repr (planeProj S (perpProj P (y - x₀))) i =
            2 * φ y * fderiv ℝ φ y
              (planeProj S (b.repr (planeProj S (perpProj P (y - x₀))) i • b i)) := by
        intro i
        rw [map_smul, map_smul, smul_eq_mul]
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum, ← map_sum, ← map_sum, b.sum_repr, planeProj_idempotent]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hsum

/-- Pointwise Caccioppoli inequality obtained from `tangentialDiv_cutoff_perpProj`
and Young's inequality. -/
lemma pointwise_caccioppoli_bound {n : ℕ} (S P : Submodule ℝ (Euc n)) (x₀ y : Euc n)
    (φ : Euc n → ℝ) (hφ : DifferentiableAt ℝ φ y) :
    (1 / 2 : ℝ) * (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj S)) ≤
      tangentialDiv S (fun z => (φ z) ^ 2 • perpProj P (z - x₀)) y +
      2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 := by
  rw [tangentialDiv_cutoff_perpProj S P x₀ y φ hφ]
  set w : Euc n := perpProj P (y - x₀)
  have h1 : ‖planeProj S w‖ ^ 2 ≤ hsNormSq ((perpProj P).comp (planeProj S)) * ‖w‖ ^ 2 := by
    rw [← hsNormSq_planeProj_comp_perpProj]
    have hcomp : ((planeProj S).comp (perpProj P)) w = planeProj S w := by
      simp [ContinuousLinearMap.comp_apply, w]
    rw [← hcomp]
    exact hsNormSq_apply_le ((planeProj S).comp (perpProj P)) w
  have h2 : |fderiv ℝ φ y (planeProj S w)| ≤ ‖fderiv ℝ φ y‖ * ‖planeProj S w‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ φ y).le_opNorm (planeProj S w)
  have h2_sq : (fderiv ℝ φ y (planeProj S w)) ^ 2 ≤ ‖fderiv ℝ φ y‖ ^ 2 * ‖planeProj S w‖ ^ 2 := by
    calc (fderiv ℝ φ y (planeProj S w)) ^ 2
        = |fderiv ℝ φ y (planeProj S w)| ^ 2 := (sq_abs _).symm
      _ ≤ (‖fderiv ℝ φ y‖ * ‖planeProj S w‖) ^ 2 := by gcongr
      _ = ‖fderiv ℝ φ y‖ ^ 2 * ‖planeProj S w‖ ^ 2 := mul_pow _ _ _
  set X : ℝ := (1 / 2 : ℝ) * (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj S))
  set Y : ℝ := 2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖w‖ ^ 2
  set Z : ℝ := 2 * φ y * fderiv ℝ φ y (planeProj S w)
  have hX : 0 ≤ X := by
    have := hsNormSq_nonneg ((perpProj P).comp (planeProj S))
    positivity
  have hY : 0 ≤ Y := by positivity
  have hZ : Z ^ 2 ≤ (X + Y) ^ 2 := by
    have h4 : Z ^ 2 ≤ 4 * X * Y := by
      calc Z ^ 2
          = 4 * (φ y) ^ 2 * (fderiv ℝ φ y (planeProj S w)) ^ 2 := by ring
        _ ≤ 4 * (φ y) ^ 2 * (‖fderiv ℝ φ y‖ ^ 2 * ‖planeProj S w‖ ^ 2) := by gcongr
        _ ≤ 4 * (φ y) ^ 2 * (‖fderiv ℝ φ y‖ ^ 2 *
              (hsNormSq ((perpProj P).comp (planeProj S)) * ‖w‖ ^ 2)) := by gcongr
        _ = 4 * X * Y := by ring
    nlinarith [sq_nonneg (X - Y)]
  have hmain : -Z ≤ X + Y := by
    by_contra h
    push Not at h
    nlinarith
  have h2X : (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj S)) = 2 * X := by
    dsimp only [X]; ring
  linarith [hmain, h2X]

/-- Existence of a `C¹` radial cutoff `φ` equal to `1` on `B(x₀, r/2)`, vanishing outside
`B(x₀, r)`, with `0 ≤ φ ≤ 1`, compact support, and gradient bound `‖∇φ‖ ≤ 4 / r`. -/
lemma exists_radial_cutoff {n : ℕ} (x₀ : Euc n) {r : ℝ} (hr : 0 < r) :
    ∃ φ : Euc n → ℝ, ContDiff ℝ 1 φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y ∈ Metric.ball x₀ (r / 2), φ y = 1) ∧
      (∀ y, y ∉ Metric.ball x₀ r → φ y = 0) ∧
      HasCompactSupport φ ∧
      (∀ y, ‖fderiv ℝ φ y‖ ≤ 4 / r) := by
  let a : ℝ := r ^ 2 / 4
  let b : ℝ := r ^ 2
  let d : ℝ := 3 * r ^ 2 / 4
  have hd : 0 < d := by positivity
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hba : b - a = d := by dsimp [a, b, d]; ring
  let p : ℝ → ℝ := fun t => 1 - 3 * ((t - a) / d) ^ 2 + 2 * ((t - a) / d) ^ 3
  let p' : ℝ → ℝ := fun t => -6 * ((t - a) / d) * (1 - (t - a) / d) / d
  let ψ : ℝ → ℝ := fun t => if t ≤ a then 1 else if t ≤ b then p t else 0
  let ψ' : ℝ → ℝ := fun t => if t ≤ a then 0 else if t ≤ b then p' t else 0
  have hpa : p a = 1 := by simp [p]
  have hpb : p b = 0 := by
    simp only [p, hba, div_self hd.ne']
    ring
  have hp'a : p' a = 0 := by simp [p']
  have hp'b : p' b = 0 := by
    simp only [p', hba, div_self hd.ne']
    ring
  have hp' : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    have hu : HasDerivAt (fun s => (s - a) / d) (1 / d) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const d
    have h2 := (hu.pow 2).const_mul 3
    have h3 := (hu.pow 3).const_mul 2
    convert ((hasDerivAt_const t (1 : ℝ)).sub h2).add h3 using 1
    dsimp [p']
    ring
  have hψ' : ∀ t, HasDerivAt ψ (ψ' t) t := by
    intro t
    by_cases hta : t < a
    · have hψ't : ψ' t = 0 := by simp [ψ', hta.le]
      rw [hψ't]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hta] with s hs
      simp [ψ, hs.le]
    · by_cases htab : t = a
      · subst htab
        have hψ'a : ψ' a = 0 := by simp [ψ']
        rw [hψ'a]
        have hleft : HasDerivWithinAt ψ 0 (Set.Iic a) a :=
          (hasDerivAt_const a (1 : ℝ)).hasDerivWithinAt.congr
            (fun s hs => by simp [ψ, Set.mem_Iic.mp hs]) (by simp [ψ])
        have hright : HasDerivWithinAt ψ 0 (Set.Ici a) a := by
          have hp_right : HasDerivWithinAt p 0 (Set.Ici a) a := by
            rw [← hp'a]; exact (hp' a).hasDerivWithinAt
          refine hp_right.congr_of_eventuallyEq ?_ (by simp [ψ, hpa])
          have hmem : Set.Ici a ∩ Set.Iio b ∈ 𝓝[Set.Ici a] a :=
            inter_mem_nhdsWithin (Set.Ici a) (Iio_mem_nhds hab)
          filter_upwards [hmem] with s hs
          by_cases hsa : s ≤ a
          · have : s = a := le_antisymm hsa hs.1
            simp [ψ, this, hpa]
          · simp [ψ, hsa, hs.2.le]
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · have hta' : a < t := lt_of_le_of_ne (not_lt.mp hta) (Ne.symm htab)
        by_cases htb : t < b
        · have hψ't : ψ' t = p' t := by simp [ψ', not_le.mpr hta', htb.le]
          rw [hψ't]
          refine (hp' t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hta' htb] with s hs
          simp [ψ, not_le.mpr hs.1, hs.2.le]
        · by_cases htbe : t = b
          · subst htbe
            have hψ'b : ψ' b = 0 := by simp [ψ', not_le.mpr hab, hp'b]
            rw [hψ'b]
            have hright : HasDerivWithinAt ψ 0 (Set.Ici b) b := by
              refine (hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.congr ?_
                (by simp [ψ, not_le.mpr hab, hpb])
              intro s hs
              by_cases hsb : s ≤ b
              · have : s = b := le_antisymm hsb hs
                simp [ψ, this, not_le.mpr hab, hpb]
              · have hsa : ¬ s ≤ a := not_le.mpr (lt_of_lt_of_le hab hs)
                simp [ψ, hsa, hsb]
            have hleft : HasDerivWithinAt ψ 0 (Set.Iic b) b := by
              have hp_left : HasDerivWithinAt p 0 (Set.Iic b) b := by
                rw [← hp'b]; exact (hp' b).hasDerivWithinAt
              refine hp_left.congr_of_eventuallyEq ?_ (by simp [ψ, not_le.mpr hab, hpb])
              have hmem : Set.Iic b ∩ Set.Ioi a ∈ 𝓝[Set.Iic b] b :=
                inter_mem_nhdsWithin (Set.Iic b) (Ioi_mem_nhds hab)
              filter_upwards [hmem] with s hs
              have hsb : s ≤ b := Set.mem_Iic.mp hs.1
              have hsa : ¬ s ≤ a := not_le.mpr (Set.mem_Ioi.mp hs.2)
              simp [ψ, hsa, hsb]
            have hunion := hleft.union hright
            rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          · have htb' : b < t := lt_of_le_of_ne (not_lt.mp htb) (Ne.symm htbe)
            have hψ't : ψ' t = 0 := by simp [ψ', not_le.mpr hta', not_le.mpr htb']
            rw [hψ't]
            refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [Ioi_mem_nhds htb'] with s hs
            have hsa : ¬ s ≤ a := not_le.mpr (lt_trans hab hs)
            simp [ψ, hsa, not_le.mpr hs]
  have hp'_cont : Continuous p' := by
    dsimp [p']
    fun_prop
  have hψ'_cont : Continuous ψ' := by
    have hinner : Continuous (fun t => if t ≤ b then p' t else 0) :=
      Continuous.if_le hp'_cont continuous_const continuous_id continuous_const
        (fun t ht => by rw [ht, hp'b])
    exact Continuous.if_le continuous_const hinner continuous_id continuous_const
      (fun t ht => by
        have htb : t ≤ b := by linarith
        simp [ht, hp'a])
  let g : Euc n → ℝ := fun y => ‖y - x₀‖ ^ 2
  let g' : Euc n → (Euc n →L[ℝ] ℝ) := fun y => (2 : ℝ) • innerSL ℝ (y - x₀)
  have hg' : ∀ y, HasFDerivAt g (g' y) y := by
    intro y
    have hsub : HasFDerivAt (fun z : Euc n => z - x₀) (ContinuousLinearMap.id ℝ (Euc n)) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hbil := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).hasFDerivAt (y - x₀, y - x₀)
    have hcomp := hbil.comp y (hsub.prodMk hsub)
    have hgeq : g = fun z => inner ℝ (z - x₀) (z - x₀) := by
      funext z
      exact (real_inner_self_eq_norm_sq (z - x₀)).symm
    have hL : ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).deriv (y - x₀, y - x₀)).comp
        ((ContinuousLinearMap.id ℝ (Euc n)).prod (ContinuousLinearMap.id ℝ (Euc n))) = g' y := by
      ext v
      simp only [g', ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm v (y - x₀)]
      ring
    rw [hgeq, ← hL]
    exact hcomp
  let φ : Euc n → ℝ := fun y => ψ (g y)
  let φ' : Euc n → (Euc n →L[ℝ] ℝ) := fun y => ψ' (g y) • g' y
  have hφ' : ∀ y, HasFDerivAt φ (φ' y) y := fun y => (hψ' (g y)).comp_hasFDerivAt y (hg' y)
  have hφ'_cont : Continuous φ' := by
    have hg_cont : Continuous g := by
      dsimp [g]
      fun_prop
    have hg'_cont : Continuous g' :=
      ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).const_smul (2 : ℝ)
    exact (hψ'_cont.comp hg_cont).smul hg'_cont
  refine ⟨φ, contDiff_one_iff_hasFDerivAt.mpr ⟨φ', hφ'_cont, hφ'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    dsimp [φ, ψ]
    split_ifs with h1 h2
    · exact ⟨by norm_num, le_rfl⟩
    · have hu0 : 0 ≤ (g y - a) / d := div_nonneg (by linarith) hd.le
      have hu1 : (g y - a) / d ≤ 1 := (div_le_one hd).mpr (by linarith)
      set u := (g y - a) / d
      have hp0 : 0 ≤ 1 - 3 * u ^ 2 + 2 * u ^ 3 := by
        have : 1 - 3 * u ^ 2 + 2 * u ^ 3 = (1 - u) ^ 2 * (1 + 2 * u) := by ring
        rw [this]; nlinarith
      have hp1 : 1 - 3 * u ^ 2 + 2 * u ^ 3 ≤ 1 := by
        have : 1 - (1 - 3 * u ^ 2 + 2 * u ^ 3) = u ^ 2 * (3 - 2 * u) := by ring
        nlinarith
      exact ⟨hp0, hp1⟩
    · exact ⟨le_rfl, by norm_num⟩
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hgy : g y ≤ a := by
      dsimp [g, a]
      nlinarith [norm_nonneg (y - x₀)]
    simp [φ, ψ, hgy]
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
    have hgy : b ≤ g y := by
      dsimp [g, b]
      nlinarith [norm_nonneg (y - x₀)]
    have hna : ¬ g y ≤ a := not_le.mpr (lt_of_lt_of_le hab hgy)
    dsimp [φ, ψ]
    rw [ite_eq_right hna]
    split_ifs with hle
    · have : g y = b := le_antisymm hle hgy
      rw [this, hpb]
    · rfl
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hnotball : y ∉ Metric.ball x₀ r := fun hb => hnot (Metric.ball_subset_closedBall hb)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotball
    have hgy : b ≤ g y := by
      dsimp [g, b]
      nlinarith [norm_nonneg (y - x₀)]
    have hna : ¬ g y ≤ a := not_le.mpr (lt_of_lt_of_le hab hgy)
    apply hy
    dsimp [φ, ψ]
    rw [ite_eq_right hna]
    split_ifs with hle
    · rw [le_antisymm hle hgy, hpb]
    · rfl
  · intro y
    rw [(hφ' y).fderiv]
    dsimp [φ', g']
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), innerSL_apply_norm]
    by_cases h1 : g y ≤ a
    · simp only [h1, ↓reduceIte, abs_zero, zero_mul, ψ']
      positivity
    · by_cases h2 : g y ≤ b
      · have hψ'y : ψ' (g y) = p' (g y) := by simp [ψ', h1, h2]
        rw [hψ'y]
        set u := (g y - a) / d
        have hu0 : 0 ≤ u := div_nonneg (by linarith) hd.le
        have hu1 : u ≤ 1 := (div_le_one hd).mpr (by linarith)
        have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
        have hp'_bound : |p' (g y)| ≤ 2 / r ^ 2 := by
          have hp'_eq : p' (g y) = -(6 * (u * (1 - u)) / d) := by dsimp [p', u]; ring
          rw [hp'_eq, abs_neg, abs_of_nonneg (by positivity)]
          rw [div_le_div_iff₀ hd (by positivity)]
          dsimp [d]
          nlinarith
        have hynorm : ‖y - x₀‖ ≤ r := by
          have hsq : ‖y - x₀‖ ^ 2 ≤ r ^ 2 := h2
          nlinarith [norm_nonneg (y - x₀)]
        calc |p' (g y)| * (2 * ‖y - x₀‖)
            ≤ (2 / r ^ 2) * (2 * r) := by gcongr
          _ = 4 / r := by field_simp; ring
      · simp only [h1, ↓reduceIte, h2, abs_zero, zero_mul, ψ']
        positivity

private lemma measurable_planeProj_single {n k : ℕ} (V : RectifiableVarifold n k) (i : Fin n) :
    Measurable fun y => planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ)) := by
  have hrep : (fun y => planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ))) =
      fun y => ∑ j : Fin n,
        inner ℝ (planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single j (1 : ℝ)) • EuclideanSpace.single j (1 : ℝ) := by
    funext y
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr'
      (planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ)))
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.basisFun_apply, real_inner_comm]
  rw [hrep]
  exact Finset.measurable_sum _ fun j _ =>
    (V.measurable_proj i j).smul_const (EuclideanSpace.single j (1 : ℝ))

private lemma measurable_planeProj_apply {n k : ℕ} (V : RectifiableVarifold n k)
    {g : Euc n → Euc n} (hg : Measurable g) :
    Measurable fun y => planeProj (V.tangentPlane y) (g y) := by
  have hrep : (fun y => planeProj (V.tangentPlane y) (g y)) =
      fun y => ∑ i : Fin n,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (g y) •
          planeProj (V.tangentPlane y) (EuclideanSpace.single i (1 : ℝ)) := by
    funext y
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (g y)
    conv_lhs => rw [← h]
    simp_rw [map_sum, map_smul, EuclideanSpace.basisFun_apply]
  rw [hrep]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_const.prodMk hg)).smul
    (measurable_planeProj_single V i)

private lemma measurable_hsNormSq_perpProj_comp_planeProj {n k : ℕ}
    (V : RectifiableVarifold n k) (P : Submodule ℝ (Euc n)) :
    Measurable fun y => hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))) := by
  unfold hsNormSq
  exact Finset.measurable_sum _ fun i _ =>
    (((perpProj P).continuous.measurable.comp
      (measurable_planeProj_single V i)).norm).pow_const 2

private lemma hsNormSq_perpProj_comp_planeProj_le {n : ℕ} (S P : Submodule ℝ (Euc n)) :
    hsNormSq ((perpProj P).comp (planeProj S)) ≤ (n : ℝ) * ‖perpProj P‖ ^ 2 := by
  unfold hsNormSq
  calc ∑ i : Fin n, ‖((perpProj P).comp (planeProj S)) (EuclideanSpace.single i (1 : ℝ))‖ ^ 2
      ≤ ∑ _i : Fin n, ‖perpProj P‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖perpProj P (planeProj S (EuclideanSpace.single i (1 : ℝ)))‖ ≤
            ‖perpProj P‖ := by
          calc ‖perpProj P (planeProj S (EuclideanSpace.single i (1 : ℝ)))‖
              ≤ ‖perpProj P‖ * ‖planeProj S (EuclideanSpace.single i (1 : ℝ))‖ :=
                (perpProj P).le_opNorm _
            _ ≤ ‖perpProj P‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                mul_le_mul_of_nonneg_left (norm_planeProj_le S _) (norm_nonneg _)
            _ = ‖perpProj P‖ := by simp [PiLp.norm_single]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (n : ℝ) * ‖perpProj P‖ ^ 2 := by simp

/-- **Caccioppoli / Tilt-Excess Inequality**: for a `k`-varifold `V` with generalized mean
curvature bounded by `Λ` and a `k`-plane `P`, the tilt excess on `B(x₀, r/2)` is controlled
by the height excess on `B(x₀, r)` plus a mean-curvature term. -/
theorem caccioppoli_tiltExcess_inequality {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ r : ℝ} (hH : HasBoundedMeanCurvature V H Λ)
    (hr : 0 < r) (P : Submodule ℝ (Euc n)) (hP : Module.finrank ℝ P = k)
    (x₀ : Euc n) :
    tiltExcess V P x₀ (r / 2) ≤
      2 ^ (k + 2) * (33 * heightExcess V P x₀ r +
        (1 / 2 : ℝ) * (Λ * r) ^ 2 * massRatio V.weight k x₀ r) := by
  have : IsFiniteMeasureOnCompacts V.weight := V.locallyFinite
  have hB_lt_top : V.weight (Metric.ball x₀ r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall x₀ r).measure_lt_top
  have : IsFiniteMeasure (V.weight.restrict (Metric.ball x₀ r)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hB_lt_top⟩
  obtain ⟨φ, hφ_c1, hφ_bounds, hφ_one, hφ_zero, hφ_supp, hφ_grad⟩ :=
    exists_radial_cutoff x₀ hr
  let X : Euc n → Euc n := fun y => (φ y) ^ 2 • perpProj P (y - x₀)
  have hX_c1 : ContDiff ℝ 1 X :=
    (hφ_c1.pow 2).smul ((perpProj P).contDiff.comp (contDiff_id.sub contDiff_const))
  have hX_supp : HasCompactSupport X :=
    hφ_supp.mono fun y hy h0 => hy (by simp [X, h0])
  have hX_zero : ∀ y, y ∉ Metric.ball x₀ r → X y = 0 := fun y hy => by
    simp [X, hφ_zero y hy]
  have hφ_diff : ∀ y, DifferentiableAt ℝ φ y := fun y =>
    hφ_c1.differentiable one_ne_zero y
  have hdiv_zero : ∀ y, y ∉ Metric.ball x₀ r →
      tangentialDiv (V.tangentPlane y) X y = 0 := fun y hy => by
    rw [tangentialDiv_cutoff_perpProj (V.tangentPlane y) P x₀ y φ (hφ_diff y), hφ_zero y hy]
    simp
  have hΛ_nonneg : 0 ≤ Λ := hH.1
  have hH_int_cl : IntegrableOn H (Metric.closedBall x₀ r) V.weight :=
    hH.2.1.1 _ (isCompact_closedBall x₀ r)
  have hFV : firstVariation V X = - ∫ y, inner ℝ (H y) (X y) ∂V.weight :=
    hH.2.1.2 X hX_c1 hX_supp
  have hH_ae : ∀ᵐ y ∂V.weight, ‖H y‖ ≤ Λ := hH.2.2
  -- Integrability on B = Metric.ball x₀ r
  have hint_hs : IntegrableOn
      (fun y => (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))))
      (Metric.ball x₀ r) V.weight := by
    refine Integrable.of_bound
      (((hφ_c1.continuous.pow 2).measurable.mul
        (measurable_hsNormSq_perpProj_comp_planeProj V P)).aestronglyMeasurable)
      ((n : ℝ) * ‖perpProj P‖ ^ 2) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    have h0 : 0 ≤ (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))) :=
      mul_nonneg (sq_nonneg _) (hsNormSq_nonneg _)
    rw [Real.norm_of_nonneg h0]
    have hφ1 : (φ y) ^ 2 ≤ 1 := by
      nlinarith [(hφ_bounds y).1, (hφ_bounds y).2]
    calc (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))
        ≤ 1 * ((n : ℝ) * ‖perpProj P‖ ^ 2) :=
          mul_le_mul hφ1 (hsNormSq_perpProj_comp_planeProj_le _ P)
            (hsNormSq_nonneg _) zero_le_one
      _ = (n : ℝ) * ‖perpProj P‖ ^ 2 := one_mul _
  have hint_cross : IntegrableOn
      (fun y => 2 * φ y * fderiv ℝ φ y
        (planeProj (V.tangentPlane y) (perpProj P (y - x₀))))
      (Metric.ball x₀ r) V.weight := by
    have hmeas_vec : Measurable fun y =>
        planeProj (V.tangentPlane y) (perpProj P (y - x₀)) :=
      measurable_planeProj_apply V
        ((perpProj P).continuous.comp (continuous_id.sub continuous_const)).measurable
    have hmeas_df : Measurable fun y => fderiv ℝ φ y :=
      (hφ_c1.continuous_fderiv one_ne_zero).measurable
    have hmeas_eval : Measurable fun y =>
        fderiv ℝ φ y (planeProj (V.tangentPlane y) (perpProj P (y - x₀))) :=
      (isBoundedBilinearMap_apply.continuous.measurable).comp (hmeas_df.prodMk hmeas_vec)
    have hmeas : Measurable fun y =>
        2 * φ y * fderiv ℝ φ y (planeProj (V.tangentPlane y) (perpProj P (y - x₀))) :=
      (measurable_const.mul hφ_c1.continuous.measurable).mul hmeas_eval
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (2 * (4 / r) * (‖perpProj P‖ * r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy_norm : ‖y - x₀‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hφ_abs : ‖φ y‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hφ_bounds y).1]; exact (hφ_bounds y).2
    have hvec : ‖planeProj (V.tangentPlane y) (perpProj P (y - x₀))‖ ≤ ‖perpProj P‖ * r := by
      calc ‖planeProj (V.tangentPlane y) (perpProj P (y - x₀))‖
          ≤ ‖perpProj P (y - x₀)‖ := norm_planeProj_le _ _
        _ ≤ ‖perpProj P‖ * ‖y - x₀‖ := (perpProj P).le_opNorm _
        _ ≤ ‖perpProj P‖ * r := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
    calc ‖2 * φ y * fderiv ℝ φ y (planeProj (V.tangentPlane y) (perpProj P (y - x₀)))‖
        = 2 * ‖φ y‖ * ‖fderiv ℝ φ y (planeProj (V.tangentPlane y) (perpProj P (y - x₀)))‖ := by
          simp
      _ ≤ 2 * 1 * (‖fderiv ℝ φ y‖ * ‖planeProj (V.tangentPlane y) (perpProj P (y - x₀))‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * 1 * ((4 / r) * (‖perpProj P‖ * r)) := by
          gcongr
          exact hφ_grad y
      _ = 2 * (4 / r) * (‖perpProj P‖ * r) := by ring
  have hint_div : IntegrableOn (fun y => tangentialDiv (V.tangentPlane y) X y)
      (Metric.ball x₀ r) V.weight := by
    have heq : (fun y => tangentialDiv (V.tangentPlane y) X y) =
        fun y => (φ y) ^ 2 * hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))) +
          2 * φ y * fderiv ℝ φ y (planeProj (V.tangentPlane y) (perpProj P (y - x₀))) := by
      funext y
      exact tangentialDiv_cutoff_perpProj (V.tangentPlane y) P x₀ y φ (hφ_diff y)
    rw [heq]
    exact hint_hs.add hint_cross
  have hint_grad : IntegrableOn
      (fun y => 2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2)
      (Metric.ball x₀ r) V.weight := by
    have hcont : Continuous fun y => 2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 := by
      refine (continuous_const.mul ((hφ_c1.continuous_fderiv one_ne_zero).norm.pow 2)).mul ?_
      exact (((perpProj P).continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have hint_height : IntegrableOn (fun y => ‖perpProj P (y - x₀)‖ ^ 2)
      (Metric.ball x₀ r) V.weight := by
    have hcont : Continuous fun y => ‖perpProj P (y - x₀)‖ ^ 2 :=
      ((perpProj P).continuous.comp (continuous_id.sub continuous_const)).norm.pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have hint_H : IntegrableOn (fun y => - inner ℝ (H y) (X y))
      (Metric.ball x₀ r) V.weight := by
    have hH_aesm : AEStronglyMeasurable H (V.weight.restrict (Metric.ball x₀ r)) :=
      (hH_int_cl.mono_set Metric.ball_subset_closedBall).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun y => - inner ℝ (H y) (X y))
        (V.weight.restrict (Metric.ball x₀ r)) :=
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hH_aesm.prodMk hX_c1.continuous.aestronglyMeasurable)).neg
    refine Integrable.of_bound hmeas (Λ * (‖perpProj P‖ * r)) ?_
    filter_upwards [ae_restrict_of_ae hH_ae, ae_restrict_mem measurableSet_ball] with y hHy hy
    have hy_norm : ‖y - x₀‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hX_norm : ‖X y‖ ≤ ‖perpProj P‖ * r := by
      have hφ1 : (φ y) ^ 2 ≤ 1 := by nlinarith [(hφ_bounds y).1, (hφ_bounds y).2]
      calc ‖X y‖ = (φ y) ^ 2 * ‖perpProj P (y - x₀)‖ := by
            simp [X, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ 1 * (‖perpProj P‖ * ‖y - x₀‖) :=
            mul_le_mul hφ1 ((perpProj P).le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ ‖perpProj P‖ * r := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
    calc ‖- inner ℝ (H y) (X y)‖ = |inner ℝ (H y) (X y)| := by simp
      _ ≤ ‖H y‖ * ‖X y‖ := abs_real_inner_le_norm _ _
      _ ≤ Λ * (‖perpProj P‖ * r) :=
          mul_le_mul hHy hX_norm (norm_nonneg _) hΛ_nonneg
  -- Step 1: Relate tilt excess on B(x₀, r/2) to integral of (1/2) φ² ‖P_P^⊥ ∘ P_S‖_HS² on B(x₀, r)
  have hstep1 : ∫ y in Metric.ball x₀ (r / 2),
        hsNormSq (planeProj (V.tangentPlane y) - planeProj P) ∂V.weight ≤
      4 * ∫ y in Metric.ball x₀ r,
        (1 / 2 : ℝ) * (φ y) ^ 2 *
          hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))) ∂V.weight := by
    have hcongr : ∫ y in Metric.ball x₀ (r / 2),
          hsNormSq (planeProj (V.tangentPlane y) - planeProj P) ∂V.weight =
        ∫ y in Metric.ball x₀ (r / 2),
          2 * ((φ y) ^ 2 *
            hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) ∂V.weight := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae V.tangentPlane_dim,
        ae_restrict_mem measurableSet_ball] with y hdim hy
      rw [hsNormSq_planeProj_sub_eq (V.tangentPlane y) P (hdim.trans hP.symm), hφ_one y hy]
      ring
    rw [hcongr]
    have hmono : ∫ y in Metric.ball x₀ (r / 2),
          2 * ((φ y) ^ 2 *
            hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) ∂V.weight ≤
        ∫ y in Metric.ball x₀ r,
          2 * ((φ y) ^ 2 *
            hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) ∂V.weight := by
      refine setIntegral_mono_set (hint_hs.const_mul 2) ?_
        (Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
      exact Filter.Eventually.of_forall fun y =>
        mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (hsNormSq_nonneg _))
    calc ∫ y in Metric.ball x₀ (r / 2),
            2 * ((φ y) ^ 2 *
              hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) ∂V.weight
        ≤ ∫ y in Metric.ball x₀ r,
            2 * ((φ y) ^ 2 *
              hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) ∂V.weight := hmono
      _ = 4 * ∫ y in Metric.ball x₀ r,
            (1 / 2 : ℝ) * (φ y) ^ 2 *
              hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))) ∂V.weight := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  -- Step 2: Apply pointwise Caccioppoli bound on B(x₀, r)
  have hstep2 : ∫ y in Metric.ball x₀ r,
        (1 / 2 : ℝ) * (φ y) ^ 2 *
          hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y))) ∂V.weight ≤
      (∫ y in Metric.ball x₀ r, tangentialDiv (V.tangentPlane y) X y ∂V.weight) +
      (∫ y in Metric.ball x₀ r,
        2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight) := by
    rw [← integral_add hint_div hint_grad]
    refine integral_mono ?_ (hint_div.add hint_grad) fun y =>
      pointwise_caccioppoli_bound (V.tangentPlane y) P x₀ y φ (hφ_diff y)
    have heq : (fun y => (1 / 2 : ℝ) * (φ y) ^ 2 *
          hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) =
        fun y => (1 / 2 : ℝ) * ((φ y) ^ 2 *
          hsNormSq ((perpProj P).comp (planeProj (V.tangentPlane y)))) := by
      funext y; ring
    rw [heq]
    exact hint_hs.const_mul (1 / 2 : ℝ)
  -- Step 3: Bound the divergence integral using first variation and Young's inequality
  have hstep3 : ∫ y in Metric.ball x₀ r, tangentialDiv (V.tangentPlane y) X y ∂V.weight ≤
      (1 / 2 : ℝ) * (Λ * r) ^ 2 * (V.weight (Metric.ball x₀ r)).toReal +
      (1 / 2 : ℝ) * r⁻¹ ^ 2 * ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight := by
    have hdiv_eq : ∫ y in Metric.ball x₀ r, tangentialDiv (V.tangentPlane y) X y ∂V.weight =
        ∫ y in Metric.ball x₀ r, (- inner ℝ (H y) (X y)) ∂V.weight := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero]
      change firstVariation V X = _
      rw [hFV, ← integral_neg]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      simp [hX_zero y hy]
    rw [hdiv_eq]
    have hrhs_int : IntegrableOn
        (fun y => (1 / 2 : ℝ) * (Λ * r) ^ 2 +
          (1 / 2 : ℝ) * r⁻¹ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2)
        (Metric.ball x₀ r) V.weight :=
      (integrable_const _).add (hint_height.const_mul _)
    have hle : ∫ y in Metric.ball x₀ r, (- inner ℝ (H y) (X y)) ∂V.weight ≤
        ∫ y in Metric.ball x₀ r,
          ((1 / 2 : ℝ) * (Λ * r) ^ 2 +
            (1 / 2 : ℝ) * r⁻¹ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2) ∂V.weight := by
      refine integral_mono_ae hint_H hrhs_int ?_
      filter_upwards [ae_restrict_of_ae hH_ae] with y hHy
      have hφ1 : (φ y) ^ 2 ≤ 1 := by nlinarith [(hφ_bounds y).1, (hφ_bounds y).2]
      have hX_le : ‖X y‖ ≤ ‖perpProj P (y - x₀)‖ := by
        calc ‖X y‖ = (φ y) ^ 2 * ‖perpProj P (y - x₀)‖ := by
              simp [X, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ 1 * ‖perpProj P (y - x₀)‖ :=
              mul_le_mul_of_nonneg_right hφ1 (norm_nonneg _)
          _ = ‖perpProj P (y - x₀)‖ := one_mul _
      have h1 : - inner ℝ (H y) (X y) ≤ Λ * ‖perpProj P (y - x₀)‖ := by
        calc - inner ℝ (H y) (X y)
            ≤ |inner ℝ (H y) (X y)| := neg_le_abs _
          _ ≤ ‖H y‖ * ‖X y‖ := abs_real_inner_le_norm _ _
          _ ≤ Λ * ‖perpProj P (y - x₀)‖ :=
              mul_le_mul hHy hX_le (norm_nonneg _) hΛ_nonneg
      have h2 : Λ * ‖perpProj P (y - x₀)‖ ≤
          (1 / 2 : ℝ) * (Λ * r) ^ 2 +
            (1 / 2 : ℝ) * r⁻¹ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 := by
        have hsq : 0 ≤ (1 / 2 : ℝ) * (Λ * r - r⁻¹ * ‖perpProj P (y - x₀)‖) ^ 2 := by positivity
        have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        nlinarith [hsq, hrr, mul_assoc Λ r r⁻¹,
          show Λ * r * (r⁻¹ * ‖perpProj P (y - x₀)‖) = Λ * ‖perpProj P (y - x₀)‖ by
            rw [← mul_assoc, mul_assoc Λ, hrr, mul_one]]
      exact h1.trans h2
    calc ∫ y in Metric.ball x₀ r, (- inner ℝ (H y) (X y)) ∂V.weight
        ≤ ∫ y in Metric.ball x₀ r,
            ((1 / 2 : ℝ) * (Λ * r) ^ 2 +
              (1 / 2 : ℝ) * r⁻¹ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2) ∂V.weight := hle
      _ = (∫ _y in Metric.ball x₀ r, (1 / 2 : ℝ) * (Λ * r) ^ 2 ∂V.weight) +
          (∫ y in Metric.ball x₀ r,
            (1 / 2 : ℝ) * r⁻¹ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight) :=
          integral_add (integrable_const _) (hint_height.const_mul _)
      _ = (1 / 2 : ℝ) * (Λ * r) ^ 2 * (V.weight (Metric.ball x₀ r)).toReal +
          (1 / 2 : ℝ) * r⁻¹ ^ 2 *
            ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm (V.weight _).toReal,
            integral_const_mul]
  -- Step 4: Bound the gradient term
  have hstep4 : ∫ y in Metric.ball x₀ r,
        2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight ≤
      32 * r⁻¹ ^ 2 * ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight := by
    rw [← integral_const_mul]
    refine integral_mono hint_grad (hint_height.const_mul _) fun y => ?_
    have hgrad_sq : ‖fderiv ℝ φ y‖ ^ 2 ≤ (4 / r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hφ_grad y) 2
    have h32 : 2 * (4 / r) ^ 2 = 32 * r⁻¹ ^ 2 := by
      rw [div_eq_mul_inv]; ring
    calc 2 * ‖fderiv ℝ φ y‖ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2
        ≤ 2 * (4 / r) ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 := by gcongr
      _ = 32 * r⁻¹ ^ 2 * ‖perpProj P (y - x₀)‖ ^ 2 := by rw [h32]
  -- Step 5: Combine and rescale
  have hcomb : ∫ y in Metric.ball x₀ (r / 2),
        hsNormSq (planeProj (V.tangentPlane y) - planeProj P) ∂V.weight ≤
      4 * ((32 + 1 / 2 : ℝ) * r⁻¹ ^ 2 *
          (∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight) +
        (1 / 2 : ℝ) * (Λ * r) ^ 2 * (V.weight (Metric.ball x₀ r)).toReal) := by
    linarith [hstep1, hstep2, hstep3, hstep4]
  have hI_nonneg : 0 ≤ ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight :=
    integral_nonneg fun _ => sq_nonneg _
  have hscale : (r / 2)⁻¹ ^ k * 4 = 2 ^ (k + 2) * r⁻¹ ^ k := by
    rw [div_eq_mul_inv, mul_inv, inv_inv, mul_pow, pow_add]
    ring
  rw [tiltExcess_def, heightExcess_def, massRatio_def]
  have hpos : 0 ≤ (r / 2)⁻¹ ^ k := by positivity
  calc (r / 2)⁻¹ ^ k *
        ∫ y in Metric.ball x₀ (r / 2),
          hsNormSq (planeProj (V.tangentPlane y) - planeProj P) ∂V.weight
      ≤ (r / 2)⁻¹ ^ k *
        (4 * ((32 + 1 / 2 : ℝ) * r⁻¹ ^ 2 *
            (∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight) +
          (1 / 2 : ℝ) * (Λ * r) ^ 2 * (V.weight (Metric.ball x₀ r)).toReal)) :=
        mul_le_mul_of_nonneg_left hcomb hpos
    _ = 2 ^ (k + 2) *
        ((32 + 1 / 2 : ℝ) * (r⁻¹ ^ (k + 2) *
            ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight) +
          (1 / 2 : ℝ) * (Λ * r) ^ 2 * (r⁻¹ ^ k * (V.weight (Metric.ball x₀ r)).toReal)) := by
        rw [← mul_assoc, hscale, pow_add]
        ring
    _ ≤ 2 ^ (k + 2) *
        (33 * (r⁻¹ ^ (k + 2) *
            ∫ y in Metric.ball x₀ r, ‖perpProj P (y - x₀)‖ ^ 2 ∂V.weight) +
          (1 / 2 : ℝ) * (Λ * r) ^ 2 * (r⁻¹ ^ k * (V.weight (Metric.ball x₀ r)).toReal)) := by
        gcongr
        norm_num

/-- **Stationary Tilt-Excess Inequality**: specialization of `caccioppoli_tiltExcess_inequality`
to stationary rectifiable varifolds (`H = 0`, `Λ = 0`). -/
theorem stationary_tiltExcess_inequality {n k : ℕ} {V : RectifiableVarifold n k}
    (hV : IsStationary V) {r : ℝ} (hr : 0 < r)
    (P : Submodule ℝ (Euc n)) (hP : Module.finrank ℝ P = k) (x₀ : Euc n) :
    tiltExcess V P x₀ (r / 2) ≤ 2 ^ (k + 2) * 33 * heightExcess V P x₀ r := by
  have hH : HasBoundedMeanCurvature V 0 0 := hV.hasBoundedMeanCurvature_zero
  have h := caccioppoli_tiltExcess_inequality hH hr P hP x₀
  simpa [mul_assoc] using h

/-! ### Section 2: Lipschitz Graph Approximation and Vitali Bad-Set Estimate -/

/-- A set `G ⊆ ℝⁿ` is `L`-cone-bounded over a plane `P` if the vertical separation of any
two points of `G` is at most `L` times their horizontal separation. -/
@[expose]
def IsConeBounded {n : ℕ} (P : Submodule ℝ (Euc n)) (L : ℝ) (G : Set (Euc n)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ‖perpProj P (y - x)‖ ≤ L * ‖planeProj P (y - x)‖

/-- Characterization of `IsConeBounded P L G` in terms of pointwise cone inequalities. -/
theorem isConeBounded_iff {n : ℕ} (P : Submodule ℝ (Euc n)) (L : ℝ) (G : Set (Euc n)) :
    IsConeBounded P L G ↔
      ∀ x ∈ G, ∀ y ∈ G, ‖perpProj P (y - x)‖ ≤ L * ‖planeProj P (y - x)‖ := Iff.rfl

/-- Coordinatewise McShane–Whitney extension of a Lipschitz function defined along `P`. -/
lemma mcShane_coord_lipschitz {n : ℕ} (P : Submodule ℝ (Euc n)) {L : ℝ} (hL : 0 ≤ L)
    (G : Set (Euc n)) (hG : G.Nonempty) (i : Fin n)
    (hcone : IsConeBounded P L G) :
    ∃ f : Euc n → ℝ,
      LipschitzWith ⟨L, hL⟩ f ∧
      (∀ z, f (planeProj P z) = f z) ∧
      (∀ x ∈ G, f x = (perpProj P x) i) := by
  have hlip_G : ∀ a ∈ G, ∀ b ∈ G,
      (perpProj P b) i - (perpProj P a) i ≤ L * ‖planeProj P b - planeProj P a‖ := by
    intro a ha b hb
    calc (perpProj P b) i - (perpProj P a) i
        = (perpProj P (b - a)) i := by rw [map_sub]; rfl
      _ ≤ |(perpProj P (b - a)) i| := le_abs_self _
      _ = ‖(perpProj P (b - a)) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖perpProj P (b - a)‖ := PiLp.norm_apply_le _ i
      _ ≤ L * ‖planeProj P (b - a)‖ := hcone a ha b hb
      _ = L * ‖planeProj P b - planeProj P a‖ := by rw [map_sub]
  let S : Euc n → Set ℝ := fun z =>
    (fun a => (perpProj P a) i + L * ‖planeProj P z - planeProj P a‖) '' G
  have hS_ne : ∀ z, (S z).Nonempty := fun z => hG.image _
  have hS_bdd : ∀ z, BddBelow (S z) := by
    intro z
    rcases hG with ⟨a₀, ha₀⟩
    refine ⟨(perpProj P a₀) i - L * ‖planeProj P z - planeProj P a₀‖, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hlip_G a ha a₀ ha₀
    have h2 : ‖planeProj P a₀ - planeProj P a‖ ≤
        ‖planeProj P z - planeProj P a₀‖ + ‖planeProj P z - planeProj P a‖ := by
      calc ‖planeProj P a₀ - planeProj P a‖
          = ‖(planeProj P a₀ - planeProj P z) + (planeProj P z - planeProj P a)‖ := by
              congr 1; abel
        _ ≤ ‖planeProj P a₀ - planeProj P z‖ + ‖planeProj P z - planeProj P a‖ :=
              norm_add_le _ _
        _ = ‖planeProj P z - planeProj P a₀‖ + ‖planeProj P z - planeProj P a‖ := by
              rw [norm_sub_rev]
    nlinarith
  let f : Euc n → ℝ := fun z => sInf (S z)
  have hf_sub : ∀ x y : Euc n, f x - f y ≤ L * ‖x - y‖ := by
    intro x y
    have hle : f x - L * ‖x - y‖ ≤ f y := by
      refine le_csInf (hS_ne y) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hfx : f x ≤ (perpProj P a) i + L * ‖planeProj P x - planeProj P a‖ :=
        csInf_le (hS_bdd x) ⟨a, ha, rfl⟩
      have htri : ‖planeProj P x - planeProj P a‖ ≤
          ‖planeProj P x - planeProj P y‖ + ‖planeProj P y - planeProj P a‖ := by
        calc ‖planeProj P x - planeProj P a‖
            = ‖(planeProj P x - planeProj P y) + (planeProj P y - planeProj P a)‖ := by
                congr 1; abel
          _ ≤ ‖planeProj P x - planeProj P y‖ + ‖planeProj P y - planeProj P a‖ :=
                norm_add_le _ _
      have hpxy : ‖planeProj P x - planeProj P y‖ ≤ ‖x - y‖ := by
        rw [← map_sub]; exact norm_planeProj_le P (x - y)
      nlinarith
    linarith
  refine ⟨f, ?_, ?_, ?_⟩
  · refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |f x - f y| ≤ L * ‖x - y‖
    refine abs_sub_le_iff.mpr ⟨hf_sub x y, ?_⟩
    rw [norm_sub_rev]
    exact hf_sub y x
  · intro z
    change sInf (S (planeProj P z)) = sInf (S z)
    congr 1
    ext t
    simp [S]
  · intro x hx
    refine le_antisymm ?_ ?_
    · exact csInf_le (hS_bdd x) ⟨x, hx, by simp⟩
    · refine le_csInf (hS_ne x) ?_
      rintro _ ⟨a, ha, rfl⟩
      linarith [hlip_G a ha x hx]

/-- **Lipschitz Graph Approximation**: every `L`-cone-bounded subset `G ⊆ ℝⁿ` over a plane `P`
is contained in the graph of a `(√n · L)`-Lipschitz function `u : P → Pᗮ`. -/
theorem exists_lipschitz_graph_of_isConeBounded {n : ℕ} (P : Submodule ℝ (Euc n))
    {L : ℝ} (hL : 0 ≤ L) (G : Set (Euc n)) (hcone : IsConeBounded P L G) :
    ∃ u : Euc n → Euc n,
      LipschitzWith ⟨Real.sqrt n * L, by positivity⟩ u ∧
      (∀ z, u (planeProj P z) = u z) ∧
      (∀ z, perpProj P (u z) = u z) ∧
      (∀ x ∈ G, perpProj P x = u (planeProj P x)) := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · refine ⟨fun _ => 0, LipschitzWith.of_dist_le_mul fun x y => ?_,
      fun _ => rfl, fun _ => map_zero _, fun _ hx => False.elim hx⟩
    change dist (0 : Euc n) 0 ≤ Real.sqrt n * L * dist x y
    rw [dist_self]
    positivity
  · choose f hf_lip hf_proj hf_eq using fun i => mcShane_coord_lipschitz P hL G hG i hcone
    let v : Euc n → Euc n := fun z => WithLp.toLp 2 (fun i => f i z)
    let u : Euc n → Euc n := fun z => perpProj P (v z)
    have hv_proj : ∀ z, v (planeProj P z) = v z := by
      intro z
      ext i
      exact hf_proj i z
    have hu_proj : ∀ z, u (planeProj P z) = u z := by
      intro z
      simp only [u, hv_proj]
    refine ⟨u, ?_, hu_proj, fun z => perpProj_idempotent P (v z), ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      change dist (perpProj P (v x)) (perpProj P (v y)) ≤ Real.sqrt n * L * dist x y
      rw [dist_eq_norm, ← map_sub]
      refine (norm_perpProj_le P (v x - v y)).trans ?_
      have hv_sq : ‖v x - v y‖ ^ 2 ≤ (Real.sqrt n * L * dist x y) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin n, ‖(v x - v y) i‖ ^ 2 ≤ (L * dist x y) ^ 2 := by
          intro i
          have hd : ‖(v x - v y) i‖ ≤ L * dist x y := by
            have h1 : dist (f i x) (f i y) ≤ L * dist x y := (hf_lip i).dist_le_mul x y
            simpa [v, Real.dist_eq] using h1
          exact pow_le_pow_left₀ (norm_nonneg _) hd 2
        calc ∑ i : Fin n, ‖(v x - v y) i‖ ^ 2
            ≤ ∑ _i : Fin n, (L * dist x y) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (n : ℝ) * (L * dist x y) ^ 2 := by simp
          _ = (Real.sqrt n * L * dist x y) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
              ring
      have hnonneg : 0 ≤ Real.sqrt n * L * dist x y := by positivity
      nlinarith [norm_nonneg (v x - v y), hnonneg]
    · intro x hx
      rw [hu_proj x]
      have hvx : v x = perpProj P x := by
        ext i
        exact hf_eq i x hx
      simp only [u, hvx, perpProj_idempotent]

/-- The bad set in `B(x₀, r/2)` where the tilt excess exceeds `δ` at some scale `ρ ∈ (0, r/2]`. -/
@[expose]
def badTiltSet {n k : ℕ} (V : RectifiableVarifold n k) (P : Submodule ℝ (Euc n))
    (x₀ : Euc n) (r δ : ℝ) : Set (Euc n) :=
  {x ∈ Metric.ball x₀ (r / 2) | ∃ ρ ∈ Set.Ioc 0 (r / 2), δ < tiltExcess V P x ρ}

/-- Membership characterization for `badTiltSet`. -/
theorem mem_badTiltSet_iff {n k : ℕ} (V : RectifiableVarifold n k) (P : Submodule ℝ (Euc n))
    (x₀ : Euc n) (r δ : ℝ) (x : Euc n) :
    x ∈ badTiltSet V P x₀ r δ ↔
      x ∈ Metric.ball x₀ (r / 2) ∧ ∃ ρ ∈ Set.Ioc 0 (r / 2), δ < tiltExcess V P x ρ := Iff.rfl

/-- Finite Vitali `5r`-covering lemma in any metric space. -/
lemma finite_vitali_five_covering {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (s : Finset ι) (c : ι → X) (ρ : ι → ℝ) (hρ : ∀ i ∈ s, 0 < ρ i) :
    ∃ t ⊆ s,
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j →
        Disjoint (Metric.ball (c i) (ρ i)) (Metric.ball (c j) (ρ j))) ∧
      (⋃ i ∈ s, Metric.ball (c i) (ρ i)) ⊆ ⋃ j ∈ t, Metric.ball (c j) (5 * ρ j) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image ρ hs
      let s' := s.filter fun j => Disjoint (Metric.ball (c j) (ρ j)) (Metric.ball (c i₀) (ρ i₀))
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
      have hi₀_not_mem : i₀ ∉ s' := by
        simp only [s', Finset.mem_filter, not_and]
        intro _ hdisj
        have hmem : c i₀ ∈ Metric.ball (c i₀) (ρ i₀) := Metric.mem_ball_self (hρ i₀ hi₀)
        exact Set.disjoint_left.mp hdisj hmem hmem
      have hs'_lt : s'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card ⟨hs'_sub, fun h => hi₀_not_mem (h hi₀)⟩
      obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
        ih s'.card hs'_lt s' (fun i hi => hρ i (hs'_sub hi)) rfl
      refine ⟨insert i₀ t', Finset.insert_subset hi₀ (ht'_sub.trans hs'_sub), ?_, ?_⟩
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact (hij rfl).elim
        · exact ((Finset.mem_filter.mp (ht'_sub hj')).2).symm
        · exact (Finset.mem_filter.mp (ht'_sub hi')).2
        · exact ht'_disj i hi' j hj' hij
      · intro x hx
        simp only [Set.mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨i, hi, hxi⟩ := hx
        by_cases hdisj : Disjoint (Metric.ball (c i) (ρ i)) (Metric.ball (c i₀) (ρ i₀))
        · have hi' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hdisj⟩
          have hx' : x ∈ ⋃ k ∈ s', Metric.ball (c k) (ρ k) :=
            Set.mem_iUnion₂.mpr ⟨i, hi', hxi⟩
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (ht'_cov hx')
          exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        · refine ⟨i₀, Finset.mem_insert_self i₀ t', ?_⟩
          rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨y, hyi, hy0⟩ := hdisj
          rw [Metric.mem_ball] at hxi hyi hy0 ⊢
          have hle : ρ i ≤ ρ i₀ := hmax i hi
          have hρ0 : 0 < ρ i₀ := hρ i₀ hi₀
          have h1 := dist_triangle x y (c i₀)
          have h2 := dist_triangle x (c i) y
          rw [dist_comm (c i) y] at h2
          linarith

end PaperLib.Geometry.MinimalSurface.Allard.TiltExcessHarmonic
