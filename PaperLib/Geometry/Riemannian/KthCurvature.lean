/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IntermediateRicci
public import PaperLib.Geometry.Riemannian.SpectralCurvature
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling

import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Eigenvalue Sums of the Ricci Tensor and `k`-th Ricci Curvature

Spectral partial sums of the self-adjoint Ricci operator (`k`-th scalar curvature `ℛ_k`) and
Shen–Wu `k`-th Ricci curvature lower bounds (`Ric_{M, k} ≥ c`), pointwise and in integral form.

## Main declarations

* `Matrix.exists_eigenvalue_quadratic_lower_bound`: quantitative matrix eigenvalue–projection bound.
* `CovariantDerivative.ricciEnd` (`ricciEnd_def`, `inner_ricciEnd_left`, `trace_ricciEnd`,
  `IsMetricCompatible.ricciEnd_isSymmetric`, `IsMetricCompatible.inner_ricciEnd_right`).
* `TauCeti.Manifold.ricciEigenvalues`, `ricciEigenbasis`, `kthScalarCurvature` (`_def`, `_zero`,
  `_one_eq_leastRicci`, `_full_eq_scalarCurvature`, `_eq_sInf_sum_ricciTensor`, `_scale`,
  `kthScalarCurvature_ge_mul_of_ricciTensor_ge`, `continuous_kthScalarCurvature`,
  `scalarCurvature_eq_two_mul_kthScalarCurvature_pred_sub`,
  `ricciHilbertSchmidtNorm_le_of_ricciTensor_ge`).
* `TauCeti.Manifold.HasKthRicciLowerBoundAt`, `HasIntegralKthRicciLowerBound`, equivalences,
  sharp monotonicity/trace/endpoint relations, and Euclidean/sphere `[Nontrivial]` witnesses.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

/-! ### 1. Matrix eigenvalue–projection lower bound -/

namespace Matrix

private theorem exists_unit_vec_top_block_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin k) ℝ) : ∃ v : Fin k → ℝ, (∑ i : Fin k, (v i) ^ 2 = 1) ∧
      ∀ j : Fin n, (j : ℕ) < k - 1 → ∑ i : Fin k, A j i * v i = 0 := by
  let B : (Fin k → ℝ) →ₗ[ℝ] (Fin (k - 1) → ℝ) :=
    { toFun := fun v r ↦ ∑ i : Fin k, A ⟨r.1, by omega⟩ i * v i
      map_add' := fun _ _ ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker B) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B
    have hdom : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    have hcod := (Submodule.finrank_le (LinearMap.range B)).trans_eq (Module.finrank_fin_fun ℝ)
    omega
  obtain ⟨u, hu_ne⟩ := @exists_ne _ (Module.nontrivial_of_finrank_pos hker_pos) 0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hu_ne)
  have hsum_pos : 0 < ∑ i : Fin k, (u.1 i) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  let s := Real.sqrt (∑ i : Fin k, (u.1 i) ^ 2); refine ⟨fun i ↦ u.1 i / s, ?_, fun j hj ↦ ?_⟩
  · rw [show (∑ i : Fin k, (u.1 i / s) ^ 2) = (∑ i : Fin k, (u.1 i) ^ 2) / s ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_pow _ s 2,
      Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
  · have hrow : ∑ i : Fin k, A j i * u.1 i = 0 := by change B u ⟨j.1, hj⟩ = 0; rw [u.2]; rfl
    rw [show (∑ i : Fin k, A j i * (u.1 i / s)) = (∑ i : Fin k, A j i * u.1 i) / s by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ s).symm,
      hrow, zero_div]

private theorem abs_quad_le_of_sum_sq_le {k : ℕ} (E : Fin k → Fin k → ℝ) (v : Fin k → ℝ)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hE : ∑ a : Fin k, ∑ b : Fin k, (E a b) ^ 2 ≤ c₁ ^ 2)
    (hv : ∑ i : Fin k, (v i) ^ 2 = 1) :
    |∑ a : Fin k, ∑ b : Fin k, E a b * (v a * v b)| ≤ c₁ := by
  have hrow (a : Fin k) : (∑ b : Fin k, E a b * v b) ^ 2 ≤ ∑ b : Fin k, (E a b) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ E a b) v).trans_eq (by rw [hv, mul_one])
  have hsq : (∑ a : Fin k, ∑ b : Fin k, E a b * (v a * v b)) ^ 2 ≤ c₁ ^ 2 := by
    rw [show (∑ a : Fin k, ∑ b : Fin k, E a b * (v a * v b)) =
      ∑ a : Fin k, v a * ∑ b : Fin k, E a b * v b from Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v _).trans_eq (by rw [hv, one_mul])).trans
      ((Finset.sum_le_sum fun a _ ↦ hrow a).trans hE)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq hc₁] using Real.sqrt_le_sqrt hsq

private theorem one_sub_le_tail_sum_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin k) ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (horth : ∑ a : Fin k, ∑ b : Fin k, ((Aᵀ * A - 1 : Matrix (Fin k) (Fin k) ℝ) a b) ^ 2 ≤
      c₁ ^ 2) : 1 - c₁ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k - 1 ≤ (j : ℕ)),
      ∑ i : Fin k, (A j i) ^ 2 := by
  obtain ⟨v, hv_norm, hv_zero⟩ := exists_unit_vec_top_block_zero hk hkn A
  let Q : ℝ := ∑ a : Fin k, ∑ b : Fin k, v a * (Aᵀ * A) a b * v b
  have hQ_upper : Q ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k - 1 ≤ (j : ℕ)),
      ∑ i : Fin k, (A j i) ^ 2 := by
    have hQ_rows : Q = ∑ j : Fin n, (∑ i : Fin k, A j i * v i) ^ 2 := by
      calc Q = ∑ a : Fin k, ∑ b : Fin k, ∑ j : Fin n, (A j a * v a) * (A j b * v b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply]; ring
        _ = ∑ a : Fin k, ∑ j : Fin n, ∑ b : Fin k, (A j a * v a) * (A j b * v b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin n, (∑ i : Fin k, A j i * v i) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq, Finset.sum_mul_sum]
    rw [hQ_rows, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ (j : ℕ) < k - 1), Finset.sum_eq_zero fun j hj ↦ by
        rw [hv_zero j (Finset.mem_filter.mp hj).2, zero_pow two_ne_zero], zero_add]
    simp only [not_lt]; exact Finset.sum_le_sum fun j _ ↦
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ A j i) v).trans_eq
        (by rw [hv_norm, mul_one])
  let Efn : Fin k → Fin k → ℝ := fun a b ↦ (Aᵀ * A - 1 : Matrix (Fin k) (Fin k) ℝ) a b
  have hid : ∑ a : Fin k, ∑ b : Fin k, v a * (1 : Matrix (Fin k) (Fin k) ℝ) a b * v b = 1 := by
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hv_norm
    rw [Finset.sum_eq_single a (fun _ _ hba ↦ by simp [Matrix.one_apply_ne' hba])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp [sq]
  have hQ_split : Q = 1 + ∑ a : Fin k, ∑ b : Fin k, Efn a b * (v a * v b) := by
    calc Q = ∑ a : Fin k, ∑ b : Fin k,
          (v a * (1 : Matrix (Fin k) (Fin k) ℝ) a b * v b + Efn a b * (v a * v b)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [Efn]; rw [Matrix.sub_apply]; ring
      _ = 1 + ∑ a : Fin k, ∑ b : Fin k, Efn a b * (v a * v b) := by
        simp only [Finset.sum_add_distrib, hid]
  linarith [neg_le_of_abs_le (abs_quad_le_of_sum_sq_le Efn v hc₁ horth hv_norm)]

/-- **Quantitative matrix eigenvalue–projection lower bound.** -/
theorem exists_eigenvalue_quadratic_lower_bound (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    {c ε δ₀ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ c₁ ε' : ℝ, 0 < c₁ ∧ c₁ < δ₀ ∧ 0 < ε' ∧ ε' < δ₀ ∧ ∀ (A : Matrix (Fin n) (Fin k) ℝ),
      ∑ a : Fin k, ∑ b : Fin k, ((Aᵀ * A - 1 : Matrix (Fin k) (Fin k) ℝ) a b) ^ 2 ≤ c₁ ^ 2 →
      ∑ j : Fin n, ∑ i : Fin k, (A j i) ^ 2 ≤ c →
      ∀ lam : Fin n → ℝ, Monotone lam → -ε' ≤ lam ⟨0, by omega⟩ →
        ε / (2 * (k : ℝ)) ≤ lam ⟨k - 1, by omega⟩ →
        Real.sqrt ε' * (∑ j : Fin k, lam ⟨j.1, by omega⟩) ≤
          max 0 (∑ i : Fin k, ∑ j : Fin n, lam j * (A j i) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := min (δ₀ / 2) (1 / 2); have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let ε' : ℝ := min (min (δ₀ / 2) (1 / (16 * (k : ℝ) ^ 2))) (ε / (8 * (k : ℝ) * c))
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'_sq : ε' ≤ 1 / (16 * (k : ℝ) ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
  have hk_sqrt : (k : ℝ) * Real.sqrt ε' ≤ 1 / 4 := by
    have hle := Real.sqrt_le_sqrt hε'_sq
    rw [show (16 * (k : ℝ) ^ 2 : ℝ) = (4 * (k : ℝ)) ^ 2 by ring,
      one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity)] at hle
    exact (mul_le_mul_of_nonneg_left hle hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])
  refine ⟨c₁, ε', hc₁_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀), hε'_pos,
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₀),
    fun A horth hnorm lam hmono hlam0 hlamk ↦ ?_⟩
  by_cases hsum_nonpos : ∑ j : Fin k, lam ⟨j.1, by omega⟩ ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hsum_nonpos).trans (le_max_left _ _)
  push Not at hsum_nonpos; refine le_trans ?_ (le_max_right 0 _)
  let jk : Fin n := ⟨k - 1, by omega⟩
  have hlamk_pos : 0 < lam jk := lt_of_lt_of_le (by positivity) hlamk
  have hsum_le_klk : (∑ j : Fin k, lam ⟨j.1, by omega⟩) ≤ (k : ℝ) * lam jk :=
    (Finset.sum_le_sum fun j _ ↦ hmono (show (⟨j.1, by omega⟩ : Fin n) ≤ jk by
      change j.1 ≤ k - 1; omega)).trans_eq (by simp [Finset.sum_const])
  rw [Finset.sum_comm, show (∑ j : Fin n, ∑ i : Fin k, lam j * (A j i) ^ 2) =
      ∑ j : Fin n, lam j * ∑ i : Fin k, (A j i) ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ (j : ℕ) < k - 1)]
  have hhead_ge : -ε' * c ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k - 1),
      lam j * ∑ i : Fin k, (A j i) ^ 2 := by
    have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k - 1),
        ∑ i : Fin k, (A j i) ^ 2 ≤ c := (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg (A _ _)).trans hnorm
    refine (mul_le_mul_of_nonpos_left hsub (by linarith)).trans ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (hlam0.trans (hmono (show (⟨0, by omega⟩ : Fin n) ≤ j by change 0 ≤ j.1; omega)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htail_ge : lam jk * (1 - c₁) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(j : ℕ) < k - 1),
      lam j * ∑ i : Fin k, (A j i) ^ 2 := by
    simp only [not_lt]; refine (mul_le_mul_of_nonneg_left
      (one_sub_le_tail_sum_sq hk hkn hc₁_pos.le horth) hlamk_pos.le).trans ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (hmono (show jk ≤ j by change k - 1 ≤ j.1; exact (Finset.mem_filter.mp hj).2))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hε'_c_le : ε' * c ≤ (1 / 4) * lam jk := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right _ _ : ε' ≤ ε / (8 * (k : ℝ) * c)) hc.le
    rw [div_mul_eq_mul_div, show ε * c / (8 * (k : ℝ) * c) = (1 / 4) * (ε / (2 * (k : ℝ))) by
      field_simp [hc.ne', hk_pos.ne']; ring] at hmul
    linarith [mul_le_mul_of_nonneg_left hlamk (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hhalf : (1 / 2) * lam jk ≤ lam jk * (1 - c₁) := by
    have hc₁_half : c₁ ≤ 1 / 2 := min_le_right _ _; nlinarith
  calc Real.sqrt ε' * (∑ j : Fin k, lam ⟨j.1, by omega⟩)
      ≤ Real.sqrt ε' * ((k : ℝ) * lam jk) :=
        mul_le_mul_of_nonneg_left hsum_le_klk (Real.sqrt_nonneg _)
    _ = ((k : ℝ) * Real.sqrt ε') * lam jk := by ring
    _ ≤ (1 / 4) * lam jk := mul_le_mul_of_nonneg_right hk_sqrt hlamk_pos.le
    _ ≤ _ := by linarith

end Matrix

/-! ### 2. Self-adjoint Ricci endomorphism and `k`-th scalar curvature -/

namespace CovariantDerivative
section RicciEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **Ricci endomorphism** `Ric^♯_x` with `⟪cov.ricciEnd x u, v⟫_ℝ = cov.ricciTensor x u v`. -/
def ricciEnd (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (LinearMap.toContinuousLinearMap (cov.ricciTensor x u))
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp }

/-- Definitional unfolding lemma for `CovariantDerivative.ricciEnd`. -/
theorem ricciEnd_def (x : M) (u : TangentSpace I x) : cov.ricciEnd x u =
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (LinearMap.toContinuousLinearMap (cov.ricciTensor x u)) := by rw [ricciEnd]; rfl

/-- Left-slot inner product identity defining the Ricci endomorphism `cov.ricciEnd x`. -/
@[simp, grind =]
theorem inner_ricciEnd_left (x : M) (u v : TangentSpace I x) :
    ⟪cov.ricciEnd x u, v⟫_ℝ = cov.ricciTensor x u v := by
  rw [ricciEnd_def, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap']

/-- The trace of `cov.ricciEnd x` equals `cov.scalarCurvature x`. -/
@[simp, grind =]
theorem trace_ricciEnd (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.ricciEnd x) = cov.scalarCurvature x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b, cov.scalarCurvature_eq_sum x b]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm, inner_ricciEnd_left]

/-- For a metric-compatible torsion-free connection, `cov.ricciEnd x` is self-adjoint. -/
theorem IsMetricCompatible.ricciEnd_isSymmetric
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) : (cov.ricciEnd x).IsSymmetric := fun u v ↦ by
  rw [inner_ricciEnd_left, real_inner_comm (cov.ricciEnd x v) u, inner_ricciEnd_left,
    IsMetricCompatible.ricciTensor_comm cov hcov ht x u v]

/-- Right-slot pairing identity for `cov.ricciEnd x` under metric compatibility and zero torsion. -/
theorem IsMetricCompatible.inner_ricciEnd_right
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    ⟪u, cov.ricciEnd x v⟫_ℝ = cov.ricciTensor x u v := by
  rw [real_inner_comm, inner_ricciEnd_left, IsMetricCompatible.ricciTensor_comm cov hcov ht x v u]

end RicciEnd
end CovariantDerivative

namespace TauCeti.Manifold

private theorem orthonormal_pair {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {v u : W} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hvu : ⟪v, u⟫_ℝ = 0) : Orthonormal ℝ ![v, u] := by
  have huv : ⟪u, v⟫_ℝ = 0 := by rw [real_inner_comm, hvu]
  exact orthonormal_iff_ite.mpr fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hv, hu, hvu, huv]

private theorem orthonormal_fin_cons {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {k : ℕ} {v : W} {u : Fin k → W} (hv : ‖v‖ = 1) (hu : Orthonormal ℝ u)
    (hvu : ∀ i, ⟪v, u i⟫_ℝ = 0) : Orthonormal ℝ (Fin.cons v u) :=
  orthonormal_iff_ite.mpr <| Fin.cases
    (Fin.cases (by simp [hv]) fun j ↦ by simp [hvu j, (Fin.succ_ne_zero j).symm]) fun i ↦
    Fin.cases (by simp [real_inner_comm, hvu i, Fin.succ_ne_zero i]) fun j ↦
      by simp [(orthonormal_iff_ite.mp hu) i j, Fin.succ_inj]

section PointwiseCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Levi-Civita Ricci endomorphism at `x : M` is self-adjoint. -/
theorem isSymmetric_ricciEnd (x : M) : ((leviCivitaConnection I M).ricciEnd x).IsSymmetric := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  exact IsMetricCompatible.ricciEnd_isSymmetric (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x

/-- The real eigenvalues of `(leviCivitaConnection I M).ricciEnd x` in nondecreasing order. -/
def ricciEigenvalues (x : M) : Fin (Module.finrank ℝ E) → ℝ :=
  fun i ↦ (isSymmetric_ricciEnd I x).eigenvalues (TauCeti.finrank_tangentSpace x) i.rev

/-- Definitional unfolding lemma for `TauCeti.Manifold.ricciEigenvalues`. -/
theorem ricciEigenvalues_def (x : M) (i : Fin (Module.finrank ℝ E)) : ricciEigenvalues I x i =
    (isSymmetric_ricciEnd I x).eigenvalues (TauCeti.finrank_tangentSpace x) i.rev := by
  rw [ricciEigenvalues]

/-- `ricciEigenvalues I x` is monotone (nondecreasing). -/
theorem monotone_ricciEigenvalues (x : M) : Monotone (ricciEigenvalues I x) := fun _ _ hij ↦ by
  rw [ricciEigenvalues_def, ricciEigenvalues_def]
  exact (isSymmetric_ricciEnd I x).eigenvalues_antitone _ (Fin.rev_le_rev.mpr hij)

/-- An orthonormal eigenbasis of `TangentSpace I x` ordered with `ricciEigenvalues I x`. -/
def ricciEigenbasis (x : M) : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  ((isSymmetric_ricciEnd I x).eigenvectorBasis (TauCeti.finrank_tangentSpace x)).reindex Fin.revPerm

/-- Definitional unfolding lemma for `TauCeti.Manifold.ricciEigenbasis`. -/
theorem ricciEigenbasis_def (x : M) :
    ricciEigenbasis I x = ((isSymmetric_ricciEnd I x).eigenvectorBasis
      (TauCeti.finrank_tangentSpace x)).reindex Fin.revPerm := by rw [ricciEigenbasis]

/-- Each basis vector `ricciEigenbasis I x i` is an eigenvector of `ricciEnd x` with eigenvalue
`ricciEigenvalues I x i`. -/
@[simp, grind =]
theorem ricciEnd_ricciEigenbasis (x : M) (i : Fin (Module.finrank ℝ E)) :
    (leviCivitaConnection I M).ricciEnd x (ricciEigenbasis I x i) =
      ricciEigenvalues I x i • ricciEigenbasis I x i := by
  rw [ricciEigenbasis_def, ricciEigenvalues_def, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, (isSymmetric_ricciEnd I x).apply_eigenvectorBasis _ i.rev]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Diagonal Ricci tensor evaluation on the eigenbasis `ricciEigenbasis I x` equals
`ricciEigenvalues I x i`. -/
@[grind =]
theorem ricciTensor_ricciEigenbasis_self (x : M) (i : Fin (Module.finrank ℝ E)) :
    (leviCivitaConnection I M).ricciTensor x (ricciEigenbasis I x i) (ricciEigenbasis I x i) =
      ricciEigenvalues I x i := by
  rw [← inner_ricciEnd_left, ricciEnd_ricciEigenbasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (ricciEigenbasis I x).orthonormal.1 i, one_pow, mul_one]

/-- The **`k`-th scalar curvature** `ℛ_k(x)`: sum of the `min k (finrank ℝ E)` smallest Ricci
eigenvalues at `x`. -/
def kthScalarCurvature (x : M) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ (i : ℕ) < k), ricciEigenvalues I x i

/-- Definitional unfolding lemma for `TauCeti.Manifold.kthScalarCurvature`. -/
theorem kthScalarCurvature_def (x : M) (k : ℕ) : kthScalarCurvature I x k =
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ (i : ℕ) < k),
      ricciEigenvalues I x i := by rw [kthScalarCurvature]

/-- `Fin k`-indexed sum formula for `kthScalarCurvature` when `k ≤ finrank ℝ E`. -/
theorem kthScalarCurvature_eq_sum_fin (x : M) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    kthScalarCurvature I x k = ∑ j : Fin k, ricciEigenvalues I x (Fin.castLE hk j) := by
  rw [kthScalarCurvature_def]
  exact (Finset.sum_nbij (Fin.castLE hk) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

/-- For `k = 0`, `kthScalarCurvature I x 0` equals `0`. -/
@[simp, grind =]
theorem kthScalarCurvature_zero (x : M) : kthScalarCurvature I x 0 = 0 := by
  simp [kthScalarCurvature_def]

/-- When `finrank ℝ E ≤ k`, `kthScalarCurvature I x k` coincides with the scalar curvature. -/
theorem kthScalarCurvature_eq_scalarCurvature_of_finrank_le (x : M) {k : ℕ}
    (hk : Module.finrank ℝ E ≤ k) :
    kthScalarCurvature I x k = (leviCivitaConnection I M).scalarCurvature x := by
  rw [kthScalarCurvature_def, (leviCivitaConnection I M).scalarCurvature_eq_sum x
    (ricciEigenbasis I x), show Finset.univ.filter
      (fun i : Fin (Module.finrank ℝ E) ↦ (i : ℕ) < k) = Finset.univ by
        ext i; simp [lt_of_lt_of_le i.2 hk]]
  exact Finset.sum_congr rfl fun i _ ↦ (ricciTensor_ricciEigenbasis_self I x i).symm

/-- For `k = finrank ℝ E`, `kthScalarCurvature` equals the scalar curvature. -/
@[simp, grind =]
theorem kthScalarCurvature_full_eq_scalarCurvature (x : M) :
    kthScalarCurvature I x (Module.finrank ℝ E) = (leviCivitaConnection I M).scalarCurvature x :=
  kthScalarCurvature_eq_scalarCurvature_of_finrank_le I x le_rfl

/-- For every orthonormal `k`-tuple `e`, `kthScalarCurvature I x k ≤ ∑ i, Ric_x(e i, e i)`. -/
theorem kthScalarCurvature_le_sum_orthonormal (x : M) {k : ℕ}
    {e : Fin k → TangentSpace I x} (he : Orthonormal ℝ e) : kthScalarCurvature I x k ≤
      ∑ i : Fin k, (leviCivitaConnection I M).ricciTensor x (e i) (e i) := by
  have hk : k ≤ Module.finrank ℝ E := by
    have hcard := he.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, TauCeti.finrank_tangentSpace] at hcard
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  let d := Module.finrank ℝ E; let b := ricciEigenbasis I x; let lam := ricciEigenvalues I x
  have hmono : Monotone lam := monotone_ricciEigenvalues I x; let j₀ : Fin d := ⟨k - 1, by omega⟩
  let w : Fin d → ℝ := fun r ↦ ∑ i : Fin k, ⟪b r, e i⟫_ℝ ^ 2
  have hw_le_one (r : Fin d) : w r ≤ 1 := by
    calc w r = ∑ i : Fin k, ⟪e i, b r⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
      _ ≤ ‖b r‖ ^ 2 := by simpa only [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (b r)
      _ = 1 := by rw [b.orthonormal.1 r, one_pow]
  have hw_sum : ∑ r : Fin d, w r = (k : ℝ) := by
    calc ∑ r : Fin d, w r = ∑ i : Fin k, ∑ r : Fin d, ⟪b r, e i⟫_ℝ ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin k, ‖e i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (e i)
      _ = (k : ℝ) := by simp [he.1]
  have hRe : ∑ i : Fin k, (leviCivitaConnection I M).ricciTensor x (e i) (e i) =
      ∑ r : Fin d, lam r * w r := by
    have hsingle (i : Fin k) : (leviCivitaConnection I M).ricciTensor x (e i) (e i) =
        ∑ r : Fin d, lam r * ⟪b r, e i⟫_ℝ ^ 2 := by
      refine (congrArg (fun u ↦ (leviCivitaConnection I M).ricciTensor x u (e i))
        (b.sum_repr' (e i)).symm).trans ?_; rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← inner_ricciEnd_left]
      dsimp [b, lam]; rw [ricciEnd_ricciEigenbasis, real_inner_smul_left]; ring
    simp_rw [hsingle]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hRe, kthScalarCurvature_def]
  let S : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < k
  have hS_card : (S.card : ℝ) = (k : ℝ) := by
    have hbij : ∑ _r ∈ S, (1 : ℝ) = ∑ _j : Fin k, (1 : ℝ) :=
      (Finset.sum_nbij (Fin.castLE hk) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
        (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    simpa [Finset.sum_const] using hbij
  have hsplit_lw := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
    (fun r : Fin d ↦ (r : ℕ) < k) (fun r ↦ lam r * w r)).symm
  have hsplit_w : lam j₀ * (k : ℝ) = lam j₀ * ∑ r ∈ S, w r +
      lam j₀ * ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬(r : ℕ) < k), w r := by
    rw [← mul_add, ← hw_sum]; exact congrArg (lam j₀ * ·) (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin d)) (fun r : Fin d ↦ (r : ℕ) < k) w).symm
  have hhead : ∑ r ∈ S, (lam r - lam r * w r) ≤ lam j₀ * ((k : ℝ) - ∑ r ∈ S, w r) := by
    refine (Finset.sum_le_sum (g := fun r ↦ lam j₀ * (1 - w r)) fun r hr ↦ ?_).trans_eq ?_
    · have hle : lam r ≤ lam j₀ := hmono (by
        have hlt := (Finset.mem_filter.mp hr).2; change (r : ℕ) ≤ k - 1; omega)
      nlinarith [hw_le_one r]
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        hS_card]
  have htail : lam j₀ * ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬(r : ℕ) < k), w r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬(r : ℕ) < k), lam r * w r := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hge : k ≤ (r : ℕ) := by simpa using (Finset.mem_filter.mp hr).2
    exact hmono (by change k - 1 ≤ (r : ℕ); omega)
  rw [Finset.sum_sub_distrib, mul_sub] at hhead
  change ∑ r ∈ S, lam r ≤ ∑ r : Fin d, lam r * w r; dsimp only [S] at hhead hsplit_w ⊢; linarith

/-- **Ky Fan variational characterization of `kthScalarCurvature`.** -/
theorem kthScalarCurvature_eq_sInf_sum_ricciTensor (x : M) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    kthScalarCurvature I x k = sInf { s : ℝ | ∃ e : Fin k → TangentSpace I x, Orthonormal ℝ e ∧
      s = ∑ i : Fin k, (leviCivitaConnection I M).ricciTensor x (e i) (e i) } := by
  let e₀ : Fin k → TangentSpace I x := fun j ↦ ricciEigenbasis I x (Fin.castLE hk j)
  have he₀ := (ricciEigenbasis I x).orthonormal.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  have hlb : ∀ s ∈ { s : ℝ | ∃ e : Fin k → TangentSpace I x, Orthonormal ℝ e ∧
      s = ∑ i : Fin k, (leviCivitaConnection I M).ricciTensor x (e i) (e i) },
      kthScalarCurvature I x k ≤ s := by
    rintro _ ⟨_, he, rfl⟩; exact kthScalarCurvature_le_sum_orthonormal I x he
  refine le_antisymm (le_csInf ⟨_, e₀, he₀, rfl⟩ hlb)
    ((csInf_le ⟨_, hlb⟩ ⟨e₀, he₀, rfl⟩).trans_eq ?_)
  rw [kthScalarCurvature_eq_sum_fin I x hk]
  exact Finset.sum_congr rfl fun _ _ ↦ ricciTensor_ricciEigenbasis_self I x _

/-- `kthScalarCurvature I x 1` coincides with `leastRicci I M x` in every dimension. -/
@[simp, grind =]
theorem kthScalarCurvature_one_eq_leastRicci (x : M) :
    kthScalarCurvature I x 1 = leastRicci I M x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · have hsub : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, h0])
    have hempty : Metric.sphere (0 : TangentSpace I x) 1 = ∅ := by ext v; simp [hsub.elim v 0]
    rw [leastRicci_def, hempty, Set.image_empty, Real.sInf_empty, kthScalarCurvature_def]
    exact Finset.sum_eq_zero fun i _ ↦ absurd (i.2.trans_eq h0) (Nat.not_lt_zero _)
  · rw [kthScalarCurvature_eq_sInf_sum_ricciTensor I x hpos, leastRicci_def]; congr 1; ext s
    refine ⟨fun ⟨e, he, hs⟩ ↦ ⟨e 0, by simpa [Metric.mem_sphere] using he.1 0, by simp [hs]⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩; have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    exact ⟨fun _ ↦ v, orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j, hv1],
      by simp⟩

/-- Lower Ricci bound `c ≤ Ric_x(v, v)` on unit vectors gives `(k : ℝ) * c ≤ ℛ_k(x)`. -/
theorem kthScalarCurvature_ge_mul_of_ricciTensor_ge (x : M) {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {c : ℝ} (hRic : ∀ v : TangentSpace I x, ‖v‖ = 1 →
      c ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    (k : ℝ) * c ≤ kthScalarCurvature I x k := by
  rw [kthScalarCurvature_eq_sum_fin I x hk]
  refine (by simp [Finset.sum_const] : (k : ℝ) * c = ∑ _j : Fin k, c).trans_le
    (Finset.sum_le_sum fun _ _ ↦ ?_)
  rw [← ricciTensor_ricciEigenbasis_self I x]; exact hRic _ ((ricciEigenbasis I x).orthonormal.1 _)

/-- `x ↦ kthScalarCurvature I x k` is continuous on `M` for every `k : ℕ`. -/
theorem continuous_kthScalarCurvature (k : ℕ) :
    Continuous (fun x : M ↦ kthScalarCurvature I x k) := by
  by_cases hk_gt : Module.finrank ℝ E ≤ k
  · rw [show (fun x : M ↦ kthScalarCurvature I x k) = (leviCivitaConnection I M).scalarCurvature
      from funext fun x ↦ kthScalarCurvature_eq_scalarCurvature_of_finrank_le I x hk_gt]
    exact (leviCivitaConnection I M).contMDiff_scalarCurvature.continuous
  have hk : k ≤ Module.finrank ℝ E := Nat.le_of_not_le hk_gt
  rw [continuous_iff_continuousAt]; intro x₀; let d := Module.finrank ℝ E
  obtain ⟨U, hU, hx₀, u, hu_frame, hu_orth⟩ := TauCeti.exists_isLocalFrameOn_orthonormal
    (I := I) (F := E) (V := fun x : M ↦ TangentSpace I x) (n := ∞) x₀
  let Rmat (y : M) (i j : Fin d) : ℝ := (leviCivitaConnection I M).ricciTensor y (u i y) (u j y)
  let Φ (A : Fin d → Fin d → ℝ) (q : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ r : Fin k, ∑ i : Fin d, ∑ j : Fin d, (q r).ofLp i * (q r).ofLp j * A j i
  let Q := { q : Fin k → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ q }
  have hQ_ne : Q.Nonempty := ⟨fun r ↦ (EuclideanSpace.basisFun (Fin d) ℝ) (Fin.castLE hk r),
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp (Fin.castLE hk) (Fin.castLE_injective hk)⟩
  have hΦ_lip (A B : Fin d → Fin d → ℝ) {q : Fin k → EuclideanSpace ℝ (Fin d)} (hq : q ∈ Q) :
      Φ A q - Φ B q ≤ (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |A j i - B j i| := by
    have hprod (r : Fin k) (i j : Fin d) :
        (q r).ofLp i * (q r).ofLp j * (A j i - B j i) ≤ |A j i - B j i| := by
      have h1 (m : Fin d) : |(q r).ofLp m| ≤ 1 := by
        simpa only [Real.norm_eq_abs, hq.1 r] using PiLp.norm_apply_le (q r) m
      have hq1 : |(q r).ofLp i| * |(q r).ofLp j| ≤ 1 := by
        nlinarith [h1 i, h1 j, abs_nonneg ((q r).ofLp i), abs_nonneg ((q r).ofLp j)]
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)).trans_eq (one_mul _)
    rw [show Φ A q - Φ B q = ∑ r : Fin k, ∑ i : Fin d, ∑ j : Fin d,
        (q r).ofLp i * (q r).ofLp j * (A j i - B j i) by
      dsimp only [Φ]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]]
    refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ hprod r i j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkth_on {y : M} (hy : y ∈ U) : kthScalarCurvature I y k = sInf (Φ (Rmat y) '' Q) := by
    let by_ : OrthonormalBasis (Fin d) ℝ (TangentSpace I y) :=
      OrthonormalBasis.mk (hu_orth y hy) (hu_frame.generating hy).ge
    have hby (i : Fin d) : by_ i = u i y := congrFun (OrthonormalBasis.coe_mk _ _) i
    have hrepr (v : TangentSpace I y) : (leviCivitaConnection I M).ricciTensor y v v =
        ∑ i : Fin d, ∑ j : Fin d, (by_.repr v).ofLp i * (by_.repr v).ofLp j * Rmat y j i := by
      conv_lhs => rw [(by_.sum_repr v).symm]
      simp only [hby, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, Rmat, mul_assoc]
    rw [kthScalarCurvature_eq_sInf_sum_ricciTensor I y hk]; congr 1; ext s; refine ⟨?_, ?_⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨fun r ↦ by_.repr (e r),
        by_.repr.toLinearIsometry.orthonormal_comp_iff.mpr he,
        (Finset.sum_congr rfl fun r _ ↦ hrepr (e r)).symm⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨fun r ↦ by_.repr.symm (q r),
        by_.repr.symm.toLinearIsometry.orthonormal_comp_iff.mpr hq,
        Finset.sum_congr rfl fun _ _ ↦ by rw [hrepr, LinearIsometryEquiv.apply_symm_apply]⟩
  have hbdd (A : Fin d → Fin d → ℝ) : BddBelow (Φ A '' Q) :=
    ⟨-((k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |A j i|), by
      rintro _ ⟨q, hq, rfl⟩; have hle := hΦ_lip 0 A hq
      simp only [Φ, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, abs_neg] at hle
      linarith⟩
  have hsInf_sub (A B : Fin d → Fin d → ℝ) :
      sInf (Φ A '' Q) - (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |A j i - B j i| ≤ sInf (Φ B '' Q) :=
    le_csInf (hQ_ne.image _) <| by
      rintro _ ⟨q, hq, rfl⟩; linarith [csInf_le (hbdd A) ⟨q, hq, rfl⟩, hΦ_lip A B hq]
  have hsInf_lip {y : M} (hy : y ∈ U) : ‖kthScalarCurvature I y k - kthScalarCurvature I x₀ k‖ ≤
      (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |Rmat y j i - Rmat x₀ j i| := by
    rw [hkth_on hy, hkth_on hx₀, Real.norm_eq_abs, abs_le]
    have hsymm : (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |Rmat x₀ j i - Rmat y j i| =
        (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |Rmat y j i - Rmat x₀ j i| :=
      congrArg ((k : ℝ) * ·)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)
    exact ⟨by linarith [hsInf_sub (Rmat x₀) (Rmat y)], by linarith [hsInf_sub (Rmat y) (Rmat x₀)]⟩
  have hR_cont (i j : Fin d) : ContinuousAt (fun y ↦ Rmat y j i) x₀ :=
    ((leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
      (hu_frame.contMDiffAt hU hx₀ j) (hu_frame.contMDiffAt hU hx₀ i)).continuousAt
  have hbound_cont : ContinuousAt
      (fun y : M ↦ (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |Rmat y j i - Rmat x₀ j i|) x₀ := by fun_prop
  rw [ContinuousAt]; simpa only [sub_add_cancel, zero_add] using
    (squeeze_zero_norm' (Filter.eventually_of_mem (hU.mem_nhds hx₀) fun _ hy ↦ hsInf_lip hy)
      ((by simp : (k : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |Rmat x₀ j i - Rmat x₀ j i| = 0) ▸
        hbound_cont.tendsto)).add_const (kthScalarCurvature I x₀ k)

private theorem sum_symm_zero_diag_eq_two_mul_init_sub :
    ∀ {d : ℕ} (S : Fin d → Fin d → ℝ), (∀ i, S i i = 0) → (∀ i j, S i j = S j i) →
      (∑ i : Fin d, ∑ j : Fin d, S i j) =
        2 * (∑ h : Fin (d - 1), ∑ j : Fin d, S ⟨h.1, Nat.lt_of_lt_pred h.2⟩ j) -
          ∑ h : Fin (d - 1), ∑ j : Fin (d - 1),
            S ⟨h.1, Nat.lt_of_lt_pred h.2⟩ ⟨j.1, Nat.lt_of_lt_pred j.2⟩
  | 0, _, _, _ => by simp
  | m + 1, S, hdiag, hsymm => by
      change (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), S i j) =
        2 * (∑ h : Fin m, ∑ j : Fin (m + 1), S h.castSucc j) -
          ∑ h : Fin m, ∑ j : Fin m, S h.castSucc j.castSucc
      simp only [Fin.sum_univ_castSucc, hdiag (Fin.last m), add_zero, Finset.sum_add_distrib]
      rw [show (∑ j : Fin m, S (Fin.last m) j.castSucc) = ∑ h : Fin m, S h.castSucc (Fin.last m)
        from Finset.sum_congr rfl fun h _ ↦ hsymm (Fin.last m) h.castSucc]; ring

/-- **Codimension-one scalar curvature decomposition.** -/
theorem scalarCurvature_eq_two_mul_kthScalarCurvature_pred_sub (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      2 * kthScalarCurvature I x (Module.finrank ℝ E - 1) -
        ∑ h : Fin (Module.finrank ℝ E - 1), ∑ l ∈ Finset.univ.erase h,
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            x (ricciEigenbasis I x (Fin.castLE (Nat.sub_le _ 1) h))
            (ricciEigenbasis I x (Fin.castLE (Nat.sub_le _ 1) l)) := by
  let b := ricciEigenbasis I x
  let S (i j : Fin (Module.finrank ℝ E)) : ℝ := (leviCivitaConnection I M).sectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) x (b i) (b j)
  have hdiag (i : Fin (Module.finrank ℝ E)) : S i i = 0 := by
    simp [S, sectionalCurvature_apply, (leviCivitaConnection I M).curvatureTensor_self]
  have hsymm (i j : Fin (Module.finrank ℝ E)) : S i j = S j i :=
    (isMetricCompatible_leviCivitaConnection I).sectionalCurvature_comm x (b i) (b j)
  have hrow (i : Fin (Module.finrank ℝ E)) :
      (leviCivitaConnection I M).ricciTensor x (b i) (b i) = ∑ j, S i j := by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b (b i) (b i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ S i j) (Finset.mem_univ i),
      (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply, inner_zero_right,
      hdiag i, zero_add, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [hsymm i j]; dsimp only [S]
    rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection I) x (b j) (b i)
      (orthonormal_pair (b.orthonormal.1 j) (b.orthonormal.1 i)
        (b.orthonormal.2 (Finset.ne_of_mem_erase hj))), real_inner_comm]
  have hscal : (leviCivitaConnection I M).scalarCurvature x = ∑ i, ∑ j, S i j :=
    ((leviCivitaConnection I M).scalarCurvature_eq_sum x b).trans
      (Finset.sum_congr rfl fun i _ ↦ hrow i)
  have hkth : kthScalarCurvature I x (Module.finrank ℝ E - 1) =
      ∑ h : Fin (Module.finrank ℝ E - 1), ∑ j, S ⟨h.1, Nat.lt_of_lt_pred h.2⟩ j :=
    (kthScalarCurvature_eq_sum_fin I x (Nat.sub_le _ 1)).trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [← ricciTensor_ricciEigenbasis_self I x, hrow]; rfl)
  rw [hscal, hkth, sum_symm_zero_diag_eq_two_mul_init_sub S hdiag hsymm]
  congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun l : Fin (Module.finrank ℝ E - 1) ↦
    S ⟨h.1, Nat.lt_of_lt_pred h.2⟩ ⟨l.1, Nat.lt_of_lt_pred l.2⟩) (Finset.mem_univ h),
    hdiag _, zero_add]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- **Truncated codimension-one scalar curvature inequality.** -/
theorem min_scalarCurvature_le_two_mul_kthScalarCurvature_pred_sub (x : M) (L : ℝ) :
    min ((leviCivitaConnection I M).scalarCurvature x) L ≤
      2 * max 0 (min (kthScalarCurvature I x (Module.finrank ℝ E - 1)) L) -
        ∑ h : Fin (Module.finrank ℝ E - 1), min (∑ l ∈ Finset.univ.erase h,
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            x (ricciEigenbasis I x (Fin.castLE (Nat.sub_le _ 1) h))
            (ricciEigenbasis I x (Fin.castLE (Nat.sub_le _ 1) l))) 0 := by
  let A := kthScalarCurvature I x (Module.finrank ℝ E - 1)
  let S : Fin (Module.finrank ℝ E - 1) → ℝ := fun h ↦ ∑ l ∈ Finset.univ.erase h,
    (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
      (ricciEigenbasis I x (Fin.castLE (Nat.sub_le _ 1) h))
      (ricciEigenbasis I x (Fin.castLE (Nat.sub_le _ 1) l))
  have hR : (leviCivitaConnection I M).scalarCurvature x = 2 * A - ∑ h, S h :=
    scalarCurvature_eq_two_mul_kthScalarCurvature_pred_sub I x
  have hmin_nonpos : ∑ h, min (S h) 0 ≤ 0 := Finset.sum_nonpos fun _ _ ↦ min_le_right _ _
  have hmin_le : ∑ h, min (S h) 0 ≤ ∑ h, S h := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
  have hmax0 : 0 ≤ max 0 (min A L) := le_max_left 0 _
  rcases le_or_gt L 0 with hL_nonpos | hL_pos
  · linarith [min_le_right ((leviCivitaConnection I M).scalarCurvature x) L]
  · rcases le_or_gt A L with hAL | hLA
    · have hA_le : A ≤ max 0 (min A L) := by rw [min_eq_left hAL]; exact le_max_right 0 A
      linarith [min_le_left ((leviCivitaConnection I M).scalarCurvature x) L]
    · have hmax_eq : max 0 (min A L) = L := by rw [min_eq_right hLA.le, max_eq_right hL_pos.le]
      linarith [min_le_right ((leviCivitaConnection I M).scalarCurvature x) L]

/-- **Pointwise Hilbert–Schmidt Ricci norm bound under a lower Ricci bound.** -/
theorem ricciHilbertSchmidtNorm_le_of_ricciTensor_ge
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {K : ℝ}
    (hRic : ∀ v : TangentSpace I x, ‖v‖ = 1 →
      K ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    Real.sqrt (∑ i : ι, ∑ j : ι, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2) ≤
      |(leviCivitaConnection I M).scalarCurvature x| + 2 * (Module.finrank ℝ E : ℝ) * |K| := by
  let d := Module.finrank ℝ E; let lam := ricciEigenvalues I x
  let T := (leviCivitaConnection I M).ricciEnd x; let e := ricciEigenbasis I x
  have hhs : ∑ i : ι, ∑ j : ι, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2 =
      ∑ r : Fin d, (lam r) ^ 2 := by
    have hrow (i : ι) :
        ∑ j : ι, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2 = ‖T (b i)‖ ^ 2 := by
      refine (Finset.sum_congr rfl fun _ _ ↦ by
        rw [← inner_ricciEnd_left, real_inner_comm]).trans ?_
      simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (T (b i))
    calc ∑ i : ι, ∑ j : ι, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2
        = ∑ i : ι, ∑ r : Fin d, ⟪e r, T (b i)⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (hrow i).trans (by
            simpa only [Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right (T (b i))).symm)
      _ = ∑ r : Fin d, ∑ i : ι, ⟪b i, T (e r)⟫_ℝ ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
            by rw [← isSymmetric_ricciEnd I x (e r) (b i), real_inner_comm]
      _ = ∑ r : Fin d, (lam r) ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
          have hparse := b.sum_sq_norm_inner_right (T (e r))
          simp only [Real.norm_eq_abs, sq_abs] at hparse; rw [hparse]; dsimp only [T, e, lam]
          rw [ricciEnd_ricciEigenbasis, norm_smul, Real.norm_eq_abs,
            (ricciEigenbasis I x).orthonormal.1 r, mul_one, sq_abs]
  rw [hhs]
  have hsq_le : (∑ r : Fin d, (lam r) ^ 2) ≤ (∑ r : Fin d, |lam r|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, show (∑ r : Fin d, (lam r) ^ 2) =
      ∑ r : Fin d, ∑ s : Fin d, if s = r then |lam r| * |lam s| else 0 from
        Finset.sum_congr rfl fun _ _ ↦ by simp [sq]]
    refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
    split_ifs; exacts [le_rfl, by positivity]
  have hsqrt_le : Real.sqrt (∑ r : Fin d, (lam r) ^ 2) ≤ ∑ r : Fin d, |lam r| :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hlam_abs (r : Fin d) : |lam r| ≤ lam r + 2 * |K| := by
    have hK_le : K ≤ lam r := by
      dsimp only [lam]; rw [← ricciTensor_ricciEigenbasis_self I x r]
      exact hRic _ ((ricciEigenbasis I x).orthonormal.1 r)
    rcases le_or_gt 0 (lam r) with h0 | h0
    · rw [abs_of_nonneg h0]; linarith [abs_nonneg K]
    · rw [abs_of_neg h0]; linarith [neg_abs_le K]
  have hscal_eq : ∑ r : Fin d, lam r = (leviCivitaConnection I M).scalarCurvature x :=
    ((Finset.sum_congr rfl fun r _ ↦ (ricciTensor_ricciEigenbasis_self I x r).symm).trans
      ((leviCivitaConnection I M).scalarCurvature_eq_sum x (ricciEigenbasis I x)).symm)
  calc Real.sqrt (∑ r : Fin d, (lam r) ^ 2)
      ≤ ∑ r : Fin d, (lam r + 2 * |K|) := hsqrt_le.trans (Finset.sum_le_sum fun r _ ↦ hlam_abs r)
    _ = (leviCivitaConnection I M).scalarCurvature x + 2 * (d : ℝ) * |K| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hscal_eq]; ring
    _ ≤ _ := by linarith [le_abs_self ((leviCivitaConnection I M).scalarCurvature x)]

/-! ### 3. Pointwise and integral `k`-th Ricci curvature bounds -/

private theorem sum_bilin_orthonormalBasis_submodule_eq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {V : Submodule ℝ W}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (e₁ : OrthonormalBasis ι₁ ℝ V) (e₂ : OrthonormalBasis ι₂ ℝ V) :
    ∑ j : ι₂, B (e₂ j : W) (e₂ j : W) = ∑ i : ι₁, B (e₁ i : W) (e₁ i : W) := by
  let _ : DecidableEq ι₁ := Classical.decEq ι₁
  have hexp (j : ι₂) : (e₂ j : W) = ∑ i : ι₁, ⟪e₁ i, e₂ j⟫_ℝ • (e₁ i : W) := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (e₁.sum_repr' (e₂ j)).symm
  have h1 (j : ι₂) (w : W) : B (e₂ j : W) w = ∑ i₁ : ι₁, ⟪e₁ i₁, e₂ j⟫_ℝ * B (e₁ i₁ : W) w := by
    rw [hexp j, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 (i₁ : ι₁) (j : ι₂) :
      B (e₁ i₁ : W) (e₂ j : W) = ∑ i₂ : ι₁, ⟪e₂ j, e₁ i₂⟫_ℝ * B (e₁ i₁ : W) (e₁ i₂ : W) := by
    rw [hexp j, map_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by
      rw [map_smul, smul_eq_mul, real_inner_comm (e₁ i₂) (e₂ j)]
  have hterm (j : ι₂) : B (e₂ j : W) (e₂ j : W) =
      ∑ i₁ : ι₁, ∑ i₂ : ι₁, (⟪e₁ i₁, e₂ j⟫_ℝ * ⟪e₂ j, e₁ i₂⟫_ℝ) * B (e₁ i₁ : W) (e₁ i₂ : W) := by
    rw [h1]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum (i₂ : ι₁) :
      (∑ j : ι₂, (⟪e₁ i₁, e₂ j⟫_ℝ * ⟪e₂ j, e₁ i₂⟫_ℝ) * B (e₁ i₁ : W) (e₁ i₂ : W)) =
        if i₁ = i₂ then B (e₁ i₁ : W) (e₁ i₂ : W) else 0 := by
    rw [← Finset.sum_mul, e₂.sum_inner_mul_inner, orthonormal_iff_ite.mp e₁.orthonormal i₁ i₂]
    split_ifs <;> simp
  simp_rw [hsum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem exists_orthonormal_orth_of_subspace_onb (x : M) {k : ℕ}
    {V : Submodule ℝ (TangentSpace I x)} (hdim : Module.finrank ℝ V = k + 1)
    {v : V} (hv : ‖(v : TangentSpace I x)‖ = 1) (e : OrthonormalBasis (Fin (k + 1)) ℝ V) :
    ∃ u : Fin k → TangentSpace I x, Orthonormal ℝ u ∧ (∀ i, ⟪(v : TangentSpace I x), u i⟫_ℝ = 0) ∧
      (∑ j : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x
        (e j : TangentSpace I x) (v : TangentSpace I x) (v : TangentSpace I x),
        (e j : TangentSpace I x)⟫_ℝ) = ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x (v : TangentSpace I x) (u i) := by
  let s0 : Set (Fin (k + 1)) := {0}
  have hv_orth : Orthonormal ℝ (s0.domRestrict fun _ ↦ v) := orthonormal_iff_ite.mpr <| by
    rintro ⟨i, hi⟩ ⟨j, hj⟩; cases hi; cases hj; have hvn : ‖v‖ = 1 := hv; simp [hvn]
  obtain ⟨e₀, he₀⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hdim]); have he₀_zero : e₀ 0 = v := he₀ 0 rfl
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦
        { toFun := fun z ↦ ⟪(leviCivitaConnection I M).curvatureTensor x y
              (v : TangentSpace I x) (v : TangentSpace I x), z⟫_ℝ
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun _ _ ↦ by simp [real_inner_smul_right] }
      map_add' := fun _ _ ↦ by ext; simp [inner_add_left]
      map_smul' := fun _ _ ↦ by ext; simp [real_inner_smul_left] }
  let u : Fin k → TangentSpace I x := fun i ↦ (e₀ i.succ : TangentSpace I x)
  have hu : Orthonormal ℝ u :=
    ⟨fun i ↦ e₀.orthonormal.1 i.succ, fun {_ _} hij ↦ e₀.orthonormal.2 (Fin.succ_inj.not.mpr hij)⟩
  have hvu (i : Fin k) : ⟪(v : TangentSpace I x), u i⟫_ℝ = 0 := by
    change ⟪v, e₀ i.succ⟫_ℝ = 0; rw [← he₀_zero]; exact e₀.orthonormal.2 (Fin.succ_ne_zero i).symm
  refine ⟨u, hu, hvu, ?_⟩; change ∑ j : Fin (k + 1), B (e j) (e j) = _
  rw [sum_bilin_orthonormalBasis_submodule_eq B e₀ e, Fin.sum_univ_succ, show B (e₀ 0) (e₀ 0) = 0 by
    rw [he₀_zero]; simp [B, (leviCivitaConnection I M).curvatureTensor_self], zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection I) x (v : TangentSpace I x) (u i)
      (orthonormal_pair hv (hu.1 i) (hvu i)),
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
      (torsion_leviCivitaConnection_eq_zero I) x (u i) (v : TangentSpace I x)
      (v : TangentSpace I x) (u i)]

private theorem exists_subspace_onb_of_orthonormal_orth (x : M) {k : ℕ}
    {v : TangentSpace I x} (hv : ‖v‖ = 1) {u : Fin k → TangentSpace I x}
    (hu : Orthonormal ℝ u) (hvu : ∀ i, ⟪v, u i⟫_ℝ = 0) :
    ∃ (V : Submodule ℝ (TangentSpace I x)) (_ : Module.finrank ℝ V = k + 1)
      (v₀ : V) (_ : ‖(v₀ : TangentSpace I x)‖ = 1) (e : OrthonormalBasis (Fin (k + 1)) ℝ V),
      (∑ j : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x
        (e j : TangentSpace I x) (v₀ : TangentSpace I x) (v₀ : TangentSpace I x),
        (e j : TangentSpace I x)⟫_ℝ) = ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x v (u i) := by
  let f : Fin (k + 1) → TangentSpace I x := Fin.cons v u
  have hf : Orthonormal ℝ f := orthonormal_fin_cons hv hu hvu
  let V : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ (Set.range f)
  have hdim : Module.finrank ℝ V = k + 1 := by
    rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  let fSub (j : Fin (k + 1)) : V := ⟨f j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hfSub : Orthonormal ℝ fSub := orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp hf i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fSub) := by
    rintro ⟨w, hw⟩ -; rw [Submodule.mem_span_range_iff_exists_fun] at hw ⊢
    obtain ⟨c, rfl⟩ := hw; exact ⟨c, Subtype.ext (by simp [fSub])⟩
  let e : OrthonormalBasis (Fin (k + 1)) ℝ V := OrthonormalBasis.mk hfSub hspan
  have he_val (j : Fin (k + 1)) : (e j : TangentSpace I x) = f j :=
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk hfSub hspan) j)
  refine ⟨V, hdim, fSub 0, by simpa [fSub, f] using hv, e, ?_⟩; simp_rw [he_val]
  change ∑ j : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x (f j) v v, f j⟫_ℝ = _
  rw [Fin.sum_univ_succ, show ⟪(leviCivitaConnection I M).curvatureTensor x (f 0) v v, f 0⟫_ℝ = 0 by
    simp [f, (leviCivitaConnection I M).curvatureTensor_self], zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [f, Fin.cons_succ]
  rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection I) x v (u i) (orthonormal_pair hv (hu.1 i) (hvu i)),
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
      (torsion_leviCivitaConnection_eq_zero I) x (u i) v v (u i)]

/-- **Pointwise `k`-th Ricci curvature lower bound** `Ric_{M, k}(x) ≥ c` on unit vectors. -/
@[expose] def HasKthRicciLowerBoundAt (x : M) (k : ℕ) (c : ℝ) : Prop :=
  ∀ (v : TangentSpace I x) (u : Fin k → TangentSpace I x), ‖v‖ = 1 → Orthonormal ℝ u →
    (∀ i, ⟪v, u i⟫_ℝ = 0) → c ≤ ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x v (u i)

/-- Definitional unfolding lemma for `TauCeti.Manifold.HasKthRicciLowerBoundAt`. -/
theorem hasKthRicciLowerBoundAt_def (x : M) (k : ℕ) (c : ℝ) : HasKthRicciLowerBoundAt I x k c =
    (∀ (v : TangentSpace I x) (u : Fin k → TangentSpace I x), ‖v‖ = 1 → Orthonormal ℝ u →
      (∀ i, ⟪v, u i⟫_ℝ = 0) → c ≤ ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v (u i)) := by rw [HasKthRicciLowerBoundAt]

/-- Characterization of `TauCeti.Manifold.HasKthRicciLowerBoundAt`. -/
@[simp, grind =]
theorem hasKthRicciLowerBoundAt_iff (x : M) (k : ℕ) (c : ℝ) : HasKthRicciLowerBoundAt I x k c ↔
    ∀ (v : TangentSpace I x) (u : Fin k → TangentSpace I x), ‖v‖ = 1 → Orthonormal ℝ u →
      (∀ i, ⟪v, u i⟫_ℝ = 0) → c ≤ ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v (u i) := by rw [hasKthRicciLowerBoundAt_def]

/-- Equivalence between `HasKthRicciLowerBoundAt I x k 0` and
`(leviCivitaConnection I M).HasNonnegIntermediateRicciAt` (`Ric_k ≥ 0`). -/
theorem hasKthRicciLowerBoundAt_zero_iff_hasNonnegIntermediateRicciAt (x : M) (k : ℕ) :
    HasKthRicciLowerBoundAt I x k 0 ↔
      let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
      (leviCivitaConnection I M).HasNonnegIntermediateRicciAt
        (isMetricCompatible_leviCivitaConnection I) x k := by
  dsimp only
  rw [hasKthRicciLowerBoundAt_iff, CovariantDerivative.hasNonnegIntermediateRicciAt_iff]

/-- Equivalence with `(k + 1)`-orthonormal frames in `TangentSpace I x`. -/
theorem hasKthRicciLowerBoundAt_iff_orthonormal_succ (x : M) (k : ℕ) (c : ℝ) :
    HasKthRicciLowerBoundAt I x k c ↔ ∀ f : Fin (k + 1) → TangentSpace I x, Orthonormal ℝ f →
      c ≤ ∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x (f 0) (f i.succ) := by
  rw [hasKthRicciLowerBoundAt_iff]
  refine ⟨fun h f hf ↦ h (f 0) (fun i ↦ f i.succ) (hf.1 0)
    (hf.comp Fin.succ (Fin.succ_injective _)) (fun i ↦ hf.2 (Fin.succ_ne_zero i).symm),
    fun h v u hv hu horth ↦ by simpa using h (Fin.cons v u) (orthonormal_fin_cons hv hu horth)⟩

/-- **Subspace–ONB characterization of `HasKthRicciLowerBoundAt`.** -/
theorem hasKthRicciLowerBoundAt_iff_subspace (x : M) (k : ℕ) (c : ℝ) :
    HasKthRicciLowerBoundAt I x k c ↔ ∀ (V : Submodule ℝ (TangentSpace I x)),
      Module.finrank ℝ V = k + 1 → ∀ (v : V), ‖(v : TangentSpace I x)‖ = 1 →
        ∀ (e : OrthonormalBasis (Fin (k + 1)) ℝ V),
          c ≤ ∑ i : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x
            (e i : TangentSpace I x) (v : TangentSpace I x) (v : TangentSpace I x),
            (e i : TangentSpace I x)⟫_ℝ := by
  rw [hasKthRicciLowerBoundAt_iff]; refine ⟨fun h V hdim v hv e ↦ ?_, fun h v u hv hu hvu ↦ ?_⟩
  · obtain ⟨u, hu, hvu, hsum⟩ := exists_orthonormal_orth_of_subspace_onb I x hdim hv e
    exact hsum.symm ▸ h (v : TangentSpace I x) u hv hu hvu
  · obtain ⟨V, hdim, v₀, hv₀, e, hsum⟩ := exists_subspace_onb_of_orthonormal_orth I x hv hu hvu
    exact hsum ▸ h V hdim v₀ hv₀ e

/-- **Sharp step monotonicity of `k`-th Ricci curvature.** -/
theorem hasKthRicciLowerBoundAt_succ_of_le {x : M} {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (h : HasKthRicciLowerBoundAt I x k c) :
    HasKthRicciLowerBoundAt I x (k + 1) (((k + 1 : ℝ) / k) * c) := by
  rw [hasKthRicciLowerBoundAt_iff] at h ⊢; intro v u hv hu hvu
  let κ (j : Fin (k + 1)) : ℝ := (leviCivitaConnection I M).sectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) x v (u j)
  have hrow (r : Fin (k + 1)) : c + κ r ≤ ∑ j : Fin (k + 1), κ j := by
    have hsub := h v (fun i ↦ u (r.succAbove i)) hv
      (hu.comp _ Fin.succAbove_right_injective) (fun i ↦ hvu (r.succAbove i))
    have hsplit := Fin.sum_univ_succAbove κ r; dsimp only [κ] at hsplit ⊢; linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hrow r
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hk)]; dsimp only [κ] at hsum; linarith

/-- **Iterated sharp monotonicity of `k`-th Ricci curvature.** -/
theorem hasKthRicciLowerBoundAt_mono_div {x : M} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    {c : ℝ} (h : HasKthRicciLowerBoundAt I x k₁ c) :
    HasKthRicciLowerBoundAt I x k₂ (((k₂ : ℝ) / k₁) * c) := by
  have hk₁_ne : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k₂, hk using Nat.le_induction with
  | base => simpa [div_self hk₁_ne] using h
  | succ m hm ih =>
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hstep := hasKthRicciLowerBoundAt_succ_of_le I (hk₁.trans hm) ih
      rwa [show (((m : ℝ) + 1) / m) * (((m : ℝ) / k₁) * c) = (((m + 1 : ℕ) : ℝ) / k₁) * c by
        push_cast; field_simp [hm_ne, hk₁_ne]] at hstep

/-- **Top-index equivalence `Ric_{M, n - 1} ≥ c ↔ Ric_M ≥ c`.** -/
theorem hasKthRicciLowerBoundAt_pred_iff_ricciTensor_ge (x : M) (c : ℝ) :
    HasKthRicciLowerBoundAt I x (Module.finrank ℝ E - 1) c ↔
      ∀ v : TangentSpace I x, ‖v‖ = 1 → c ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rw [hasKthRicciLowerBoundAt_iff]; rcases hd : Module.finrank ℝ E with _ | m
  · have hsub : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hd])
    refine ⟨fun _ v hv ↦ ?_, fun _ v _ hv _ _ ↦ ?_⟩ <;>
      · rw [hsub.elim v 0, norm_zero] at hv; exact absurd hv zero_ne_one
  · have hfin : Module.finrank ℝ (TangentSpace I x) = m + 1 := by
      rw [TauCeti.finrank_tangentSpace, hd]
    have htrace_eq (v : TangentSpace I x) (hv : ‖v‖ = 1) (u : Fin m → TangentSpace I x)
        (hu : Orthonormal ℝ u) (hvu : ∀ i, ⟪v, u i⟫_ℝ = 0) :
        (∑ i : Fin m, (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x v (u i)) =
        (leviCivitaConnection I M).ricciTensor x v v := by
      let f : Fin (m + 1) → TangentSpace I x := Fin.cons v u
      have hf : Orthonormal ℝ f := orthonormal_fin_cons hv hu hvu
      have hspan := (hf.linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin, hfin])).ge
      let b : OrthonormalBasis (Fin (m + 1)) ℝ (TangentSpace I x) := OrthonormalBasis.mk hf hspan
      have hb (j : Fin (m + 1)) : b j = f j := congrFun (OrthonormalBasis.coe_mk hf hspan) j
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b v v, Fin.sum_univ_succ,
        hb 0, show ⟪f 0, (leviCivitaConnection I M).curvatureTensor x (f 0) v v⟫_ℝ = 0 by
          simp [f, (leviCivitaConnection I M).curvatureTensor_self], zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hb i.succ, show f i.succ = u i from rfl,
        (leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
          (isMetricCompatible_leviCivitaConnection I) x v (u i)
          (orthonormal_pair hv (hu.1 i) (hvu i)), real_inner_comm _ (u i),
        (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
          (torsion_leviCivitaConnection_eq_zero I) x (u i) v v (u i)]
    refine ⟨fun h v hv ↦ ?_, fun h v u hv hu hvu ↦ (htrace_eq v hv u hu hvu).trans_ge (h v hv)⟩
    let s0 : Set (Fin (m + 1)) := {0}
    have hv_orth : Orthonormal ℝ (s0.domRestrict fun _ ↦ v) := orthonormal_iff_ite.mpr <| by
      rintro ⟨i, hi⟩ ⟨j, hj⟩; cases hi; cases hj; simp [hv]
    obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
      (by rw [Fintype.card_fin, hfin])
    exact (htrace_eq v hv (fun i ↦ b i.succ) (b.orthonormal.comp Fin.succ (Fin.succ_injective _))
      fun i ↦ by rw [← hb 0 rfl]; exact b.orthonormal.2 (Fin.succ_ne_zero i).symm) ▸
      h v _ hv (b.orthonormal.comp Fin.succ (Fin.succ_injective _))
        fun i ↦ by rw [← hb 0 rfl]; exact b.orthonormal.2 (Fin.succ_ne_zero i).symm

/-- **Sharp `k`-th scalar curvature lower bound from `k`-th Ricci curvature.** -/
theorem kthScalarCurvature_ge_of_hasKthRicciLowerBoundAt {x : M} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1) {c : ℝ}
    (h : HasKthRicciLowerBoundAt I x k c) :
    ((Module.finrank ℝ E : ℝ) - 1) * c ≤ kthScalarCurvature I x k := by
  have htop := (hasKthRicciLowerBoundAt_pred_iff_ricciTensor_ge I x _).mp
    (hasKthRicciLowerBoundAt_mono_div I hk hkn h)
  have hkth := kthScalarCurvature_ge_mul_of_ricciTensor_ge I x (k := k) (by omega) htop
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (?_ : ((Module.finrank ℝ E : ℝ) - 1) * c = _).trans_le hkth
  rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]; field_simp [hk_ne]

/-- When `1 ≤ k ≤ finrank ℝ E - 1` and `0 ≤ c`, `Ric_{M, k}(x) ≥ c` implies `c ≤ ℛ_k(x)`. -/
theorem le_kthScalarCurvature_of_hasKthRicciLowerBoundAt {x : M} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Module.finrank ℝ E - 1) {c : ℝ} (hc : 0 ≤ c)
    (h : HasKthRicciLowerBoundAt I x k c) : c ≤ kthScalarCurvature I x k := by
  have hd_ge : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
  exact (by nlinarith : c ≤ ((Module.finrank ℝ E : ℝ) - 1) * c).trans
    (kthScalarCurvature_ge_of_hasKthRicciLowerBoundAt I hk hkn h)

/-- **Bottom-index equivalence `Ric_{M, 1} ≥ c ↔ Sec_M ≥ c`.** -/
theorem hasKthRicciLowerBoundAt_one_iff_sectionalCurvature_ge (x : M) (c : ℝ) :
    HasKthRicciLowerBoundAt I x 1 c ↔ ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      c ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w := by
  rw [hasKthRicciLowerBoundAt_iff]
  refine ⟨fun h u w hli ↦ ?_, fun h v u hv hu hvu ↦
    by simpa using h v (u 0) (orthonormal_pair hv (hu.1 0) (hvu 0)).linearIndependent⟩
  have hu_ne : u ≠ 0 := fun hu0 ↦ by simpa [hu0] using hli.ne_zero (0 : Fin 2)
  have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  let w' : TangentSpace I x := w - (⟪u, w⟫_ℝ / ‖u‖ ^ 2) • u
  have hw'_ne : w' ≠ 0 := fun hw0 ↦
    ((LinearIndependent.pair_iff' hu_ne).mp hli (⟪u, w⟫_ℝ / ‖u‖ ^ 2)) (sub_eq_zero.mp hw0).symm
  let v₀ : TangentSpace I x := ‖u‖⁻¹ • u; let z₀ : TangentSpace I x := ‖w'‖⁻¹ • w'
  have hz₀ : ‖z₀‖ = 1 := norm_smul_inv_norm hw'_ne
  have hvz : ⟪v₀, z₀⟫_ℝ = 0 := by
    have huw' : ⟪u, w'⟫_ℝ = 0 := by
      dsimp only [w']; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hu_sq, sub_self]
    simp [v₀, z₀, real_inner_smul_left, real_inner_smul_right, huw']
  have hsec1 : (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u w =
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u w' := by
    simpa [w', sub_eq_add_neg, neg_smul] using
      ((leviCivitaConnection I M).sectionalCurvature_add_smul_right
        (isMetricCompatible_leviCivitaConnection I) x u w (-(⟪u, w⟫_ℝ / ‖u‖ ^ 2))).symm
  rw [hsec1, ← (leviCivitaConnection I M).sectionalCurvature_smul_smul
    (isMetricCompatible_leviCivitaConnection I) x u w' ‖u‖⁻¹ ‖w'‖⁻¹
    (inv_ne_zero (norm_ne_zero_iff.mpr hu_ne)) (inv_ne_zero (norm_ne_zero_iff.mpr hw'_ne))]
  exact (h v₀ (fun _ ↦ z₀) (norm_smul_inv_norm hu_ne)
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j, hz₀])
    (fun _ ↦ hvz)).trans_eq (Fin.sum_univ_one _)

end PointwiseCurvature

section KthScalarCurvatureScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private def kthScalarOfMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) (k : ℕ) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  kthScalarCurvature I x k

private theorem kthScalarCurvature_scale_le
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    kthScalarOfMetric I (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x k ≤
      c⁻¹ * kthScalarOfMetric I g x k := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let f₀ : Fin k → TangentSpace I x :=
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    fun j ↦ ricciEigenbasis I x (Fin.castLE hk j)
  have hf₀ (i j : Fin k) : g.inner x (f₀ i) (f₀ j) = if i = j then 1 else 0 := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    have h := orthonormal_iff_ite.mp
      ((ricciEigenbasis I x).orthonormal.comp (Fin.castLE hk) (Fin.castLE_injective hk)) i j
    rwa [g.inner_riemannianBundle] at h
  let e₀ : Fin k → TangentSpace I x := fun j ↦ (Real.sqrt c)⁻¹ • f₀ j
  have hle : kthScalarOfMetric I g' x k ≤
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩;
      ∑ j : Fin k, (leviCivitaConnection I M).ricciTensor x (e₀ j) (e₀ j)) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    refine kthScalarCurvature_le_sum_orthonormal I x (orthonormal_iff_ite.mpr fun i j ↦ ?_)
    rw [g'.inner_riemannianBundle, g.rescale_inner]
    simp only [e₀, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc (Real.sqrt c)⁻¹, ← mul_inv, Real.mul_self_sqrt hc.le,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, hf₀ i j]
  refine hle.trans_eq ?_; dsimp only [kthScalarOfMetric]
  rw [g.ricciTensor_leviCivitaConnection_rescale_const hc x]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [kthScalarCurvature_eq_sum_fin I x hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [e₀, f₀, map_smul, LinearMap.smul_apply, smul_eq_mul, ricciTensor_ricciEigenbasis_self]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]

/-- **Constant rescaling law for `kthScalarCurvature`.** -/
theorem kthScalarCurvature_scale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) (k : ℕ) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      kthScalarCurvature I x k) =
    c⁻¹ * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      kthScalarCurvature I x k) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  change kthScalarOfMetric I g' x k = c⁻¹ * kthScalarOfMetric I g x k
  by_cases hk_gt : Module.finrank ℝ E ≤ k
  · have hscal (m : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
        kthScalarOfMetric I m x k = m.scalarCurvature x := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨m.toRiemannianMetric⟩
      exact (kthScalarCurvature_eq_scalarCurvature_of_finrank_le I x hk_gt).trans
        (m.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x).symm
    rw [hscal g', hscal g, g.scalarCurvature_rescale_const hc x]
  have hk : k ≤ Module.finrank ℝ E := Nat.le_of_not_le hk_gt
  refine le_antisymm (kthScalarCurvature_scale_le I g hc x hk) ((inv_mul_le_iff₀ hc).mpr ?_)
  have hrev := kthScalarCurvature_scale_le I g' (inv_pos.mpr hc) x hk
  rwa [g.rescale_inv_rescale, inv_inv] at hrev
end KthScalarCurvatureScale

section IntegralKthRicci
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Integral `k`-th Ricci curvature lower bound** `∫_A F(Ric_{M, k}) dVol_g ≥ c` with unit-vector
(`‖v‖ = 1`) and `IntegrableOn` guards. -/
def HasIntegralKthRicciLowerBound (A : Set M) (k : ℕ) (F : ℝ → ℝ) (c : ℝ) : Prop :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  ∃ f : M → ℝ, Measurable f ∧ IntegrableOn f A (TauCeti.riemannianVolume I M) ∧
    c ≤ ∫ x in A, f x ∂(TauCeti.riemannianVolume I M) ∧
    ∀ x ∈ A, ∀ (V : Submodule ℝ (TangentSpace I x)), Module.finrank ℝ V = k + 1 →
      ∀ (v : V), ‖(v : TangentSpace I x)‖ = 1 → ∀ (e : OrthonormalBasis (Fin (k + 1)) ℝ V),
        f x ≤ F (∑ i : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x
          (e i : TangentSpace I x) (v : TangentSpace I x) (v : TangentSpace I x),
          (e i : TangentSpace I x)⟫_ℝ)

/-- Definitional unfolding lemma for `TauCeti.Manifold.HasIntegralKthRicciLowerBound`. -/
theorem hasIntegralKthRicciLowerBound_def (A : Set M) (k : ℕ) (F : ℝ → ℝ) (c : ℝ) :
    HasIntegralKthRicciLowerBound I A k F c =
      (let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∃ f : M → ℝ, Measurable f ∧ IntegrableOn f A (TauCeti.riemannianVolume I M) ∧
        c ≤ ∫ x in A, f x ∂(TauCeti.riemannianVolume I M) ∧
        ∀ x ∈ A, ∀ (V : Submodule ℝ (TangentSpace I x)), Module.finrank ℝ V = k + 1 →
          ∀ (v : V), ‖(v : TangentSpace I x)‖ = 1 → ∀ (e : OrthonormalBasis (Fin (k + 1)) ℝ V),
            f x ≤ F (∑ i : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x
              (e i : TangentSpace I x) (v : TangentSpace I x) (v : TangentSpace I x),
              (e i : TangentSpace I x)⟫_ℝ)) := by rw [HasIntegralKthRicciLowerBound]

/-- Characterization of `TauCeti.Manifold.HasIntegralKthRicciLowerBound`. -/
@[simp, grind =]
theorem hasIntegralKthRicciLowerBound_iff (A : Set M) (k : ℕ) (F : ℝ → ℝ) (c : ℝ) :
    HasIntegralKthRicciLowerBound I A k F c ↔
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∃ f : M → ℝ, Measurable f ∧ IntegrableOn f A (TauCeti.riemannianVolume I M) ∧
        c ≤ ∫ x in A, f x ∂(TauCeti.riemannianVolume I M) ∧
        ∀ x ∈ A, ∀ (V : Submodule ℝ (TangentSpace I x)), Module.finrank ℝ V = k + 1 →
          ∀ (v : V), ‖(v : TangentSpace I x)‖ = 1 → ∀ (e : OrthonormalBasis (Fin (k + 1)) ℝ V),
            f x ≤ F (∑ i : Fin (k + 1), ⟪(leviCivitaConnection I M).curvatureTensor x
              (e i : TangentSpace I x) (v : TangentSpace I x) (v : TangentSpace I x),
              (e i : TangentSpace I x)⟫_ℝ) := by rw [hasIntegralKthRicciLowerBound_def]

/-- **Orthonormal `k`-tuple characterization of `HasIntegralKthRicciLowerBound`.** -/
theorem hasIntegralKthRicciLowerBound_iff_orthonormal_orth
    (A : Set M) (k : ℕ) (F : ℝ → ℝ) (c : ℝ) : HasIntegralKthRicciLowerBound I A k F c ↔
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∃ f : M → ℝ, Measurable f ∧ IntegrableOn f A (TauCeti.riemannianVolume I M) ∧
        c ≤ ∫ x in A, f x ∂(TauCeti.riemannianVolume I M) ∧
        ∀ x ∈ A, ∀ (v : TangentSpace I x) (u : Fin k → TangentSpace I x),
          ‖v‖ = 1 → Orthonormal ℝ u → (∀ i, ⟪v, u i⟫_ℝ = 0) →
            f x ≤ F (∑ i : Fin k, (leviCivitaConnection I M).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection I) x v (u i)) := by
  rw [hasIntegralKthRicciLowerBound_iff]; dsimp only
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun h v u hv hu hvu ↦ ?_,
      fun h V hdim v hv e ↦ ?_⟩
  · obtain ⟨V, hdim, v₀, hv₀, e, hsum⟩ := exists_subspace_onb_of_orthonormal_orth I x hv hu hvu
    exact hsum ▸ h V hdim v₀ hv₀ e
  · obtain ⟨u, hu, hvu, hsum⟩ := exists_orthonormal_orth_of_subspace_onb I x hdim hv e
    exact hsum.symm ▸ h (v : TangentSpace I x) u hv hu hvu
end IntegralKthRicci

/-! ### 4. Model-space `[Nontrivial]` witnesses and sharpness -/
section Witnesses

/-- On flat `EuclideanSpace ℝ (Fin n)`, `kthScalarCurvature` vanishes for all `x` and `k`. -/
@[simp, grind =]
theorem kthScalarCurvature_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    kthScalarCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x k = 0 := by
  by_cases hk_gt : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ k
  · rw [kthScalarCurvature_eq_scalarCurvature_of_finrank_le _ x hk_gt,
      scalarCurvature_leviCivitaConnection_model_space]
  have hk : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Nat.le_of_not_le hk_gt
  refine le_antisymm ?_ ?_
  · let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
    have hdim : k ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := by
      rwa [TauCeti.finrank_tangentSpace]
    exact (kthScalarCurvature_le_sum_orthonormal _ x
      (b.orthonormal.comp (Fin.castLE hdim) (Fin.castLE_injective hdim))).trans_eq (by simp)
  · simpa using kthScalarCurvature_ge_mul_of_ricciTensor_ge
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x hk (c := 0) fun _ _ ↦ by simp

/-- Flat `EuclideanSpace ℝ (Fin n)` satisfies `HasKthRicciLowerBoundAt ... k 0` for all `k`. -/
theorem hasKthRicciLowerBoundAt_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    HasKthRicciLowerBoundAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x k 0 := by
  rw [hasKthRicciLowerBoundAt_iff]; intro _ _ _ _ _
  simp [sectionalCurvature_apply, curvatureTensor_leviCivitaConnection_model_space]

/-- Negative witness on flat Euclidean space (`k + 1 ≤ n`): `Ric_{ℝ^n, k} ≥ 1` fails. -/
theorem not_hasKthRicciLowerBoundAt_euclideanSpace_one {n k : ℕ} (hkn : k + 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ¬HasKthRicciLowerBoundAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x k 1 := by
  rw [hasKthRicciLowerBoundAt_iff_orthonormal_succ]; intro h
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
  have hdim : k + 1 ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; exact hkn
  have h1 := h _ (b.orthonormal.comp (Fin.castLE hdim) (Fin.castLE_injective hdim))
  simp only [sectionalCurvature_apply, curvatureTensor_leviCivitaConnection_model_space,
    LinearMap.zero_apply, inner_zero_left, zero_div, Finset.sum_const_zero] at h1; linarith

/-- On the round unit `n`-sphere, `kthScalarCurvature (𝓡 n) p k = k * (n - 1)` for `k ≤ n`. -/
@[simp]
theorem kthScalarCurvature_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (p : sphere (0 : E) 1) {k : ℕ} (hk : k ≤ n) :
    kthScalarCurvature (𝓡 n) p k = (k : ℝ) * ((n : ℝ) - 1) := by
  have hk' : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  refine le_antisymm ?_ (kthScalarCurvature_ge_mul_of_ricciTensor_ge (𝓡 n) p hk' fun v hv ↦ by
    rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq, hv, one_pow, mul_one])
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  have hdim : k ≤ Module.finrank ℝ (TangentSpace (𝓡 n) p) := by rwa [TauCeti.finrank_tangentSpace]
  let e : Fin k → TangentSpace (𝓡 n) p := fun j ↦ b (Fin.castLE hdim j)
  have he : Orthonormal ℝ e := b.orthonormal.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)
  refine (kthScalarCurvature_le_sum_orthonormal (𝓡 n) p he).trans_eq ?_
  have hterm (j : Fin k) :
      (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).ricciTensor p (e j) (e j) = (n : ℝ) - 1 := by
    rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq, he.1 j, one_pow, mul_one]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- On the round unit `n`-sphere, `HasKthRicciLowerBoundAt (𝓡 n) p k k` holds for all `k`. -/
theorem hasKthRicciLowerBoundAt_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (p : sphere (0 : E) 1) (k : ℕ) :
    HasKthRicciLowerBoundAt (𝓡 n) p k (k : ℝ) := by
  rw [hasKthRicciLowerBoundAt_iff]; intro v u hv hu hvu
  have hsec (i : Fin k) : (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) p v (u i) = 1 :=
    (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p).sectionalCurvature_eq
      v (u i) (orthonormal_pair hv (hu.1 i) (hvu i)).linearIndependent
  simp_rw [hsec]; simp

/-- Sharpness witness on the round unit `n`-sphere (`k + 1 ≤ n`): `Ric_{S^n, k} ≥ k + 1` fails. -/
theorem not_hasKthRicciLowerBoundAt_sphere_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {k : ℕ} (hkn : k + 1 ≤ n) (p : sphere (0 : E) 1) :
    ¬HasKthRicciLowerBoundAt (𝓡 n) p k ((k : ℝ) + 1) := by
  rw [hasKthRicciLowerBoundAt_iff_orthonormal_succ]; intro h
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  have hdim : k + 1 ≤ Module.finrank ℝ (TangentSpace (𝓡 n) p) := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; exact hkn
  let f : Fin (k + 1) → TangentSpace (𝓡 n) p := fun j ↦ b (Fin.castLE hdim j)
  have hf : Orthonormal ℝ f := b.orthonormal.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)
  have hval := h f hf
  have hsec (i : Fin k) : (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) p (f 0) (f i.succ) = 1 :=
    (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p).sectionalCurvature_eq
      (f 0) (f i.succ)
      (orthonormal_pair (hf.1 0) (hf.1 i.succ) (hf.2 (Fin.succ_ne_zero i).symm)).linearIndependent
  simp_rw [hsec] at hval
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hval
  linarith

/-- Positive `[Nontrivial]` witness for `HasIntegralKthRicciLowerBound` on the round `2`-sphere. -/
theorem hasIntegralKthRicciLowerBound_sphere_two :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    HasIntegralKthRicciLowerBound (𝓡 2)
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 id 0 := by
  intro _; rw [hasIntegralKthRicciLowerBound_iff_orthonormal_orth]
  refine ⟨fun _ ↦ 1, measurable_const, integrableOn_const (hs := measure_ne_top _ _),
    integral_nonneg fun _ ↦ zero_le_one, fun p _ v u hv hu hvu ↦ ?_⟩
  simpa using hasKthRicciLowerBoundAt_sphere p 1 v u hv hu hvu

/-- Negative `[Nontrivial]` witness for `HasIntegralKthRicciLowerBound` on the round `2`-sphere. -/
theorem not_hasIntegralKthRicciLowerBound_sphere_two_succ :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ¬HasIntegralKthRicciLowerBound (𝓡 2)
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 (fun s ↦ s - 1) 1 := by
  intro _; let M₂ := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  rw [hasIntegralKthRicciLowerBound_iff_orthonormal_orth]; rintro ⟨f, _, hint, hge, hpt⟩
  have hf_le (p : M₂) : f p ≤ 0 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)
    have hdim : 2 ≤ Module.finrank ℝ (TangentSpace (𝓡 2) p) := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    let v := b ⟨0, by omega⟩; let w := b ⟨1, by omega⟩
    have hvw : ⟪v, w⟫_ℝ = 0 := b.orthonormal.2 (fun h ↦ by injection h with h'; omega)
    have hsec : (leviCivitaConnection (𝓡 2) M₂).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) p v w = 1 :=
      (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p).sectionalCurvature_eq
        v w (orthonormal_pair (b.orthonormal.1 _) (b.orthonormal.1 _) hvw).linearIndependent
    have h1 := hpt p trivial v (fun _ ↦ w) (b.orthonormal.1 _)
      (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j, w, b.orthonormal.1])
      (fun _ ↦ hvw)
    rw [Fin.sum_univ_one, hsec, sub_self] at h1; exact h1
  have hint_le := setIntegral_mono_on hint (integrableOn_const (hs := measure_ne_top _ _))
    MeasurableSet.univ fun p _ ↦ hf_le p
  simp only [setIntegral_const, smul_zero] at hint_le; linarith

end Witnesses
end TauCeti.Manifold
end
