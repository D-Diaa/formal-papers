module

public import PaperLib.Analysis.Matrix.InducedColumnNorm
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Coordinate Subsampling and Hollow-Matrix Decoupling

Defines coordinate selector matrices `Matrix.coordSelector` and the uniform coordinate sampling
probability measure `ProbabilityTheory.uniformCoordSampleMeasure` on `Fin m → Fin N`, and proves
Tropp's hollow-matrix uniform subsampling decoupling inequality (Theorem 9 of Tropp, *On the
conditioning of random subdictionaries*, Appl. Comput. Harmon. Anal. 25 (2008), 1–24).

## Main declarations

- `Matrix.coordSelector`: coordinate selector matrix `S(ω) ∈ ℝ^{m × N}` with `(i, j)` entry `1` if
  `ω i = j` and `0` otherwise.
- `ProbabilityTheory.uniformCoordSampleMeasure`: uniform probability measure on `Fin m → Fin N`.
- `ProbabilityTheory.integral_uniformCoordSampleMeasure`: finite-sum formula for expectations under
  `uniformCoordSampleMeasure`.
- `Matrix.opNorm_fromBlocks_antiDiag`: Euclidean operator norm of a block anti-diagonal matrix
  `fromBlocks 0 B Bᵀ 0` equals `‖B‖₂`.
- `Matrix.exists_submatrix_hollow_subsampling_moment_le`: existence of an `(N / 2) × (N / 2)`
  submatrix `M.submatrix f g` decoupling the `p`-th spectral moment of `S(ω) M S(ω)ᵀ` with
  constant `2`.
- `Matrix.hollowMatrixDecoupling_fin_two_witness`: explicit `N = 2, m = 2` non-vacuity witness.
-/

public section

open scoped InnerProductSpace Matrix ENNReal
open MeasureTheory

namespace Matrix

section CoordSelector

/-- The coordinate selector matrix `S(ω) : Matrix (Fin m) (Fin N) ℝ` whose `i`-th row is the
standard basis vector `e_{ω i}`. -/
def coordSelector {m N : ℕ} (ω : Fin m → Fin N) : Matrix (Fin m) (Fin N) ℝ :=
  fun i j ↦ if ω i = j then 1 else 0

@[simp, grind =]
theorem coordSelector_apply {m N : ℕ} (ω : Fin m → Fin N) (i : Fin m) (j : Fin N) :
    coordSelector ω i j = if ω i = j then 1 else 0 := by
  unfold coordSelector
  rfl

@[simp, grind =]
theorem coordSelector_mul_apply {m N d : ℕ} (ω : Fin m → Fin N) (B : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin m) (k : Fin d) :
    (coordSelector ω * B) i k = B (ω i) k := by
  simp [Matrix.mul_apply, coordSelector_apply]

@[simp, grind =]
theorem mul_coordSelector_transpose_apply {d m N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (ω : Fin m → Fin N) (i : Fin d) (j : Fin m) :
    (A * (coordSelector ω)ᵀ) i j = A i (ω j) := by
  simp [Matrix.mul_apply, coordSelector_apply, eq_comm]

theorem coordSelector_mul_mul_transpose_apply {m N : ℕ} (ω : Fin m → Fin N)
    (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin m) :
    (coordSelector ω * M * (coordSelector ω)ᵀ) i j = M (ω i) (ω j) := by
  rw [Matrix.mul_assoc, coordSelector_mul_apply, mul_coordSelector_transpose_apply]

end CoordSelector

end Matrix

namespace ProbabilityTheory

/-- The uniform probability measure on coordinate sample tuples `ω : Fin m → Fin N`. -/
noncomputable def uniformCoordSampleMeasure (m N : ℕ) : Measure (Fin m → Fin N) :=
  ((N ^ m : ℝ≥0∞))⁻¹ • Measure.count

instance instIsProbabilityMeasureUniformCoordSampleMeasure (m N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformCoordSampleMeasure m N) := by
  refine ⟨?_⟩
  rw [uniformCoordSampleMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top N))

theorem integral_uniformCoordSampleMeasure {m N : ℕ} (f : (Fin m → Fin N) → ℝ) :
    ∫ ω, f ω ∂uniformCoordSampleMeasure m N =
      ((N ^ m : ℝ))⁻¹ * ∑ ω : Fin m → Fin N, f ω := by
  rw [uniformCoordSampleMeasure, integral_smul_measure, MeasureTheory.integral_count f,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

end ProbabilityTheory

namespace Matrix

section AntiDiagNorm

private lemma opNorm_transpose_le {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (B : Matrix m₁ m₂ ℝ) :
    ‖Bᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  by_cases hx0 : ‖(Bᵀ.toEuclideanLin.toContinuousLinearMap) x‖ = 0
  · rw [hx0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hadj : ⟪Bᵀ.toEuclideanLin x, Bᵀ.toEuclideanLin x⟫_ℝ =
        ⟪x, B.toEuclideanLin (Bᵀ.toEuclideanLin x)⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply,
        dotProduct, transpose_apply, mulVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun x_1 _ ↦ ?_
      ring
    have hcs := real_inner_le_norm x (B.toEuclideanLin (Bᵀ.toEuclideanLin x))
    rw [← hadj, real_inner_self_eq_norm_sq, sq] at hcs
    have hstep := hcs.trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm B.toEuclideanLin.toContinuousLinearMap (Bᵀ.toEuclideanLin x))
      (norm_nonneg x))
    have hstep' : ‖Bᵀ.toEuclideanLin x‖ * ‖Bᵀ.toEuclideanLin x‖ ≤
        (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) * ‖Bᵀ.toEuclideanLin x‖ := by
      linarith
    exact le_of_mul_le_mul_right hstep' (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))

/-- The Euclidean operator norm of a block anti-diagonal matrix `fromBlocks 0 B Bᵀ 0` equals the
Euclidean operator norm of `B`. -/
theorem opNorm_fromBlocks_antiDiag {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (B : Matrix m₁ m₂ ℝ) :
    ‖(Matrix.fromBlocks (0 : Matrix m₁ m₁ ℝ) B Bᵀ
      (0 : Matrix m₂ m₂ ℝ)).toEuclideanLin.toContinuousLinearMap‖ =
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  set M := Matrix.fromBlocks (0 : Matrix m₁ m₁ ℝ) B Bᵀ (0 : Matrix m₂ m₂ ℝ)
  have hB_adj : ‖Bᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := opNorm_transpose_le B
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    set x : EuclideanSpace ℝ m₁ := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
    set y : EuclideanSpace ℝ m₂ := WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
    have hMz_sq :
        ‖M.toEuclideanLin z‖ ^ 2 = ‖B.toEuclideanLin y‖ ^ 2 + ‖Bᵀ.toEuclideanLin x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, toLpLin_apply, Matrix.fromBlocks_mulVec, y]
        rfl
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [M, toLpLin_apply, Matrix.fromBlocks_mulVec, x]
        rfl
    have h1 :
        ‖B.toEuclideanLin y‖ ^ 2 ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (ContinuousLinearMap.le_opNorm B.toEuclideanLin.toContinuousLinearMap y) 2
    have h2 :
        ‖Bᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((ContinuousLinearMap.le_opNorm Bᵀ.toEuclideanLin.toContinuousLinearMap x).trans
          (mul_le_mul_of_nonneg_right hB_adj (norm_nonneg x))) 2
    have hsq : ‖M.toEuclideanLin z‖ ^ 2 ≤ (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖) ^ 2 := by
      rw [hMz_sq, mul_pow, hz_sq]
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    set z : EuclideanSpace ℝ (m₁ ⊕ m₂) :=
      WithLp.toLp 2 (Sum.elim (0 : m₁ → ℝ) y.ofLp)
    have hz_norm : ‖z‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [z]
    have hBy_le : ‖B.toEuclideanLin y‖ ≤ ‖M.toEuclideanLin z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hleft : (∑ i : m₁, ‖(M.toEuclideanLin z) (Sum.inl i)‖ ^ 2) =
          ∑ i : m₁, ‖(B.toEuclideanLin y) i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, z, toLpLin_apply, Matrix.fromBlocks_mulVec]
      rw [hleft]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ‖B.toEuclideanLin y‖
        ≤ ‖M.toEuclideanLin z‖ := hBy_le
      _ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm M.toEuclideanLin.toContinuousLinearMap z
      _ = ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ := by rw [hz_norm]

end AntiDiagNorm

section DecouplingHelpers

/-- Minkowski `L^p` triangle inequality for a finite sum of nonnegative functions on a finite
probability space. -/
private lemma rpow_integral_sum_le {ι α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (s : Finset ι)
    (μ : Measure α) [IsProbabilityMeasure μ] (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, (∑ i ∈ s, f i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫ ω, f i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have := Fintype.ofFinite α
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp_pos.ne', integral_zero,
      Real.zero_rpow (one_div_ne_zero hp_pos.ne'), le_refl]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_nn : ∀ ω, 0 ≤ f a ω := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ ω, 0 ≤ ∑ i ∈ s, f i ω := fun ω ↦
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) ω
    have hconv : ∀ g : α → ℝ, (∀ ω, 0 ≤ g ω) →
        (∫ ω, g ω ^ p ∂μ) ^ (1 / p) =
          (∑ ω : α, |μ.real {ω} ^ (1 / p) * g ω| ^ p) ^ (1 / p) := by
      intro g hg
      congr 1
      rw [integral_fintype]
      · refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have hw : 0 ≤ μ.real {ω} := measureReal_nonneg
        rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (hg ω)),
          Real.mul_rpow (Real.rpow_nonneg hw _) (hg ω),
          ← Real.rpow_mul hw, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      · exact .of_finite
    have hlp := Real.Lp_add_le Finset.univ
      (fun ω ↦ μ.real {ω} ^ (1 / p) * f a ω)
      (fun ω ↦ μ.real {ω} ^ (1 / p) * ∑ i ∈ s, f i ω) hp
    simp_rw [← mul_add] at hlp
    rw [← hconv (fun ω ↦ ∑ i ∈ s, f i ω) hs_nn] at hlp
    rw [hconv (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) (fun ω ↦ add_nonneg (ha_nn ω) (hs_nn ω)),
      hconv (f a) ha_nn]
    exact hlp.trans (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Orthogonal permutation congruence preserves the Euclidean operator norm of a real matrix. -/
private lemma opNorm_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (e : m ≃ n) :
    ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap‖ =
      ‖(toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ := by
  let U : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm j))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y.ofLp (e i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      map_add' := fun x y ↦ by ext j; rfl
      map_smul' := fun c x ↦ by ext j; rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        change (∑ j : n, ‖x.ofLp (e.symm j)‖ ^ 2) = ∑ i : m, ‖x.ofLp i‖ ^ 2
        exact Equiv.sum_comp e.symm fun i ↦ ‖x.ofLp i‖ ^ 2 }
  have hconj : ∀ y : EuclideanSpace ℝ n,
      (toEuclideanLin (𝕜 := ℝ) (A.reindex e e)) y = U ((toEuclideanLin (𝕜 := ℝ) A) (U.symm y)) :=
    fun y ↦ by
      ext j
      simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        toLpLin_apply, Matrix.reindex_apply, Matrix.submatrix_apply, mulVec, dotProduct]
      change (∑ i : n, A (e.symm j) (e.symm i) * y.ofLp i) = ∑ i : m, A (e.symm j) i * y.ofLp (e i)
      simpa only [Equiv.apply_symm_apply] using
        Equiv.sum_comp e.symm fun i ↦ A (e.symm j) i * y.ofLp (e i)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap', hconj y, U.norm_map]
    calc ‖(toEuclideanLin (𝕜 := ℝ) A) (U.symm y)‖
        ≤ ‖(toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ * ‖U.symm y‖ :=
          ContinuousLinearMap.le_opNorm (toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap (U.symm y)
      _ = ‖(toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖ * ‖y‖ := by rw [U.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : (toEuclideanLin (𝕜 := ℝ) A) x =
        U.symm ((toEuclideanLin (𝕜 := ℝ) (A.reindex e e)) (U x)) := by
      rw [hconj (U x), U.symm_apply_apply, U.symm_apply_apply]
    rw [LinearMap.coe_toContinuousLinearMap', hx, U.symm.norm_map]
    calc ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)) (U x)‖
        ≤ ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap‖ * ‖U x‖ :=
          ContinuousLinearMap.le_opNorm
            (toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap (U x)
      _ = ‖(toEuclideanLin (𝕜 := ℝ) (A.reindex e e)).toContinuousLinearMap‖ * ‖x‖ := by
          rw [U.norm_map]

/-- Binomial counting identity for balanced bipartitions of `Fin (2 * k)`. -/
private lemma choose_two_mul_mul_sq (k : ℕ) (hk : 1 ≤ k) :
    Nat.choose (2 * k) k * (k * k) =
      Nat.choose (2 * k - 2) (k - 1) * (2 * k * (2 * k - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : Nat.choose (2 * r + 2) (r + 1) * (r + 1) =
      Nat.choose (2 * r + 1) r * (2 * r + 2) := by
    have hpas := Nat.choose_succ_succ (2 * r + 1) r
    have hsr := Nat.choose_succ_right_eq (2 * r + 1) r
    have hsub : 2 * r + 1 - r = r + 1 := by omega
    rw [hsub] at hsr
    calc Nat.choose (2 * r + 2) (r + 1) * (r + 1)
        = (Nat.choose (2 * r + 1) r + Nat.choose (2 * r + 1) (r + 1)) * (r + 1) := by rw [hpas]
      _ = Nat.choose (2 * r + 1) r * (r + 1) + Nat.choose (2 * r + 1) (r + 1) * (r + 1) := by ring
      _ = Nat.choose (2 * r + 1) r * (2 * r + 2) := by rw [hsr]; ring
  have h2 : Nat.choose (2 * r + 1) r * (r + 1) =
      Nat.choose (2 * r) r * (2 * r + 1) := by
    have hpas := Nat.choose_succ_succ (2 * r) r
    have hsr := Nat.choose_succ_right_eq (2 * r) r
    have hsub : 2 * r - r = r := by omega
    rw [hsub] at hsr
    calc Nat.choose (2 * r + 1) r * (r + 1)
        = Nat.choose (2 * r + 1) (r + 1) * (r + 1) := by
            rw [Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = r + (r + 1))]
      _ = (Nat.choose (2 * r) r + Nat.choose (2 * r) (r + 1)) * (r + 1) := by rw [hpas]
      _ = Nat.choose (2 * r) r * (r + 1) + Nat.choose (2 * r) (r + 1) * (r + 1) := by ring
      _ = Nat.choose (2 * r) r * (2 * r + 1) := by rw [hsr]; ring
  simp only [Nat.succ_sub_one, show 2 * r.succ = 2 * r + 2 by omega, Nat.add_sub_cancel]
  calc Nat.choose (2 * r + 2) (r + 1) * ((r + 1) * (r + 1))
      = (Nat.choose (2 * r + 2) (r + 1) * (r + 1)) * (r + 1) := by ring
    _ = (Nat.choose (2 * r + 1) r * (r + 1)) * (2 * r + 2) := by rw [h1]; ring
    _ = Nat.choose (2 * r) r * ((2 * r + 2) * (2 * r + 1)) := by rw [h2]; ring

/-- Number of `k`-subsets of `Fin N` containing `i` and avoiding `j` (for `i ≠ j`). -/
private lemma card_powersetCard_mem_notMem {N k : ℕ} (hk : 1 ≤ k) {i j : Fin N} (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin N)).powersetCard k).filter fun T ↦ i ∈ T ∧ j ∉ T).card =
      Nat.choose (N - 2) (k - 1) := by
  classical
  set U := ((Finset.univ : Finset (Fin N)).erase i).erase j
  have hU_card : U.card = N - 2 := by
    have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ ↦ T.erase i) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hT.2.1, hT.1.2]⟩
    rcases Finset.mem_erase.mp hx with ⟨hxi, hxT⟩
    exact Finset.mem_erase.mpr ⟨fun hxj ↦ hT.2.2 (hxj ▸ hxT),
      Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter] at hT₁ hT₂
    rw [← Finset.insert_erase hT₁.2.1, ← Finset.insert_erase hT₂.2.1, heq]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨insert i S, ?_, ?_⟩
    · have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS.1 hi)).2).1 rfl
      have hjS : j ∉ S := fun hj ↦ (Finset.mem_erase.mp (hS.1 hj)).1 rfl
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i S, ?_⟩
      · rw [Finset.card_insert_of_notMem hiS, hS.2]; omega
      · simp [hij.symm, hjS]
    · have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS.1 hi)).2).1 rfl
      exact Finset.erase_insert hiS

/-- Cut matrix keeping entries `(i, j)` of `M` where `T` separates `i` and `j`. -/
private def cutMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (T : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T) then M i j else 0

/-- Moment bound for subsampling a single balanced bipartite cut matrix `cutMatrix M T`. -/
private lemma cutMatrix_subsampling_moment_le
    {N m : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N) (hm2 : 2 ≤ m)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    {T : Finset (Fin N)} (hT_card : T.card = N / 2) {p : ℝ} (hp : 1 ≤ p) :
    let hTc_card : (Finset.univ \ T).card = N / 2 := by
      have hk : N = 2 * (N / 2) := by obtain ⟨k, rfl⟩ := hNeven; omega
      simp [Finset.card_sdiff, hT_card]; omega
    let f : Fin (N / 2) ↪ Fin N :=
      (T.orderIsoOfFin hT_card).toEmbedding.trans (Function.Embedding.subtype _)
    let g : Fin (N / 2) ↪ Fin N :=
      ((Finset.univ \ T).orderIsoOfFin hTc_card).toEmbedding.trans (Function.Embedding.subtype _)
    (∫ ω, ‖(coordSelector ω * cutMatrix M T *
        (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
      (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun idx : Fin (m - 1) ↦
        let m₁ := idx.1 + 1
        let m₂ := m - m₁
        (∫ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
          ‖(coordSelector pω.1 * (M.submatrix f g) *
            (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ (N / 2)).prod
            (ProbabilityTheory.uniformCoordSampleMeasure m₂ (N / 2)))) ^ (1 / p)) := by
  classical
  intro hTc_card f g
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hne_m1 : (Finset.univ : Finset (Fin (m - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨k, hkN⟩ := hNeven
  let eT : Fin (N / 2) ≃o T := T.orderIsoOfFin hT_card
  let eTc : Fin (N / 2) ≃o (Finset.univ \ T : Finset (Fin N)) :=
    (Finset.univ \ T).orderIsoOfFin hTc_card
  set S_sup := Finset.univ.sup' hne_m1 fun idx : Fin (m - 1) ↦
    let m₁ := idx.1 + 1
    let m₂ := m - m₁
    (∫ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
      ‖(coordSelector pω.1 * (M.submatrix f g) *
        (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ (N / 2)).prod
        (ProbabilityTheory.uniformCoordSampleMeasure m₂ (N / 2)))) ^ (1 / p)
  have hS_sup_nn : 0 ≤ S_sup := by
    have hi0 : (⟨0, by omega⟩ : Fin (m - 1)) ∈ Finset.univ := Finset.mem_univ _
    exact le_trans (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p) _)
      (Finset.le_sup' (f := fun idx : Fin (m - 1) ↦
        let m₁ := idx.1 + 1
        let m₂ := m - m₁
        (∫ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
          ‖(coordSelector pω.1 * (M.submatrix f g) *
            (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ (N / 2)).prod
            (ProbabilityTheory.uniformCoordSampleMeasure m₂ (N / 2)))) ^ (1 / p)) hi0)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) p) _) hS_sup_nn hp_pos,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    ProbabilityTheory.integral_uniformCoordSampleMeasure]
  let mask : (Fin m → Fin N) → Finset (Fin m) := fun ω ↦ Finset.univ.filter fun s ↦ ω s ∈ T
  have hfib : (∑ ω : Fin m → Fin N,
      ‖(coordSelector ω * cutMatrix M T *
        (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) =
      ∑ J : Finset (Fin m), ∑ ω ∈ Finset.univ.filter (fun ω ↦ mask ω = J),
        ‖(coordSelector ω * cutMatrix M T *
          (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfib]
  have hJ_bound : ∀ J : Finset (Fin m),
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ mask ω = J),
        ‖(coordSelector ω * cutMatrix M T *
          (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p) ≤
        ((N / 2 : ℝ) ^ m) * S_sup ^ p := by
    intro J
    by_cases hJ0 : J.card = 0
    · have hzero : ∀ ω ∈ Finset.univ.filter (fun ω ↦ mask ω = J),
          ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p = 0 := by
        intro ω hω
        have hmω : mask ω = J := (Finset.mem_filter.mp hω).2
        have hmat0 : coordSelector ω * cutMatrix M T * (coordSelector ω)ᵀ = 0 := by
          ext s₁ s₂
          have hs₁ : ω s₁ ∉ T := by
            intro hmem
            have : s₁ ∈ mask ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hmω] at this
            exact absurd (Finset.card_pos.mpr ⟨s₁, this⟩) (by omega)
          have hs₂ : ω s₂ ∉ T := by
            intro hmem
            have : s₂ ∈ mask ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hmω] at this
            exact absurd (Finset.card_pos.mpr ⟨s₂, this⟩) (by omega)
          rw [coordSelector_mul_mul_transpose_apply]
          simp [cutMatrix, hs₁, hs₂]
        simp [hmat0, Real.zero_rpow hp_pos.ne']
      rw [Finset.sum_eq_zero hzero]
      exact mul_nonneg (pow_nonneg (by positivity) m) (Real.rpow_nonneg hS_sup_nn p)
    by_cases hJm : J.card = m
    · have hzero : ∀ ω ∈ Finset.univ.filter (fun ω ↦ mask ω = J),
          ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p = 0 := by
        intro ω hω
        have hmω : mask ω = J := (Finset.mem_filter.mp hω).2
        have hJ_univ : J = Finset.univ :=
          Finset.eq_univ_of_card J (by rw [Fintype.card_fin]; exact hJm)
        have hs₁ : ∀ s : Fin m, ω s ∈ T := by
          intro s
          have : s ∈ mask ω := by rw [hmω, hJ_univ]; exact Finset.mem_univ s
          exact (Finset.mem_filter.mp this).2
        have hmat0 : coordSelector ω * cutMatrix M T * (coordSelector ω)ᵀ = 0 := by
          ext s₁ s₂
          rw [coordSelector_mul_mul_transpose_apply]
          simp [cutMatrix, hs₁ s₁, hs₁ s₂]
        simp [hmat0, Real.zero_rpow hp_pos.ne']
      rw [Finset.sum_eq_zero hzero]
      exact mul_nonneg (pow_nonneg (by positivity) m) (Real.rpow_nonneg hS_sup_nn p)
    have hJ_lt : J.card < m := lt_of_le_of_ne (le_trans (Finset.card_le_univ J) (by simp)) hJm
    set m₁ : ℕ := J.card
    set m₂ : ℕ := m - m₁
    have hm₁_pos : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hJ0
    have hm₂_pos : 1 ≤ m₂ := by omega
    have hJc_card : (Finset.univ \ J).card = m₂ := by
      simp [Finset.card_sdiff, m₁, m₂]
    let eCompl : ↥(Finset.univ \ J) ≃ ↥((J : Set (Fin m))ᶜ) :=
      Equiv.subtypeEquivRight fun x ↦ by simp [Finset.mem_sdiff]
    let eJ : Fin m₁ ⊕ Fin m₂ ≃ Fin m :=
      ((J.orderIsoOfFin rfl).toEquiv.sumCongr
        (((Finset.univ \ J).orderIsoOfFin hJc_card).toEquiv.trans eCompl)).trans
        (Equiv.Set.sumCompl (J : Set (Fin m)))
    have heJ_inl : ∀ a : Fin m₁, eJ (Sum.inl a) = ((J.orderIsoOfFin rfl) a : Fin m) := fun _ ↦ rfl
    have heJ_inr : ∀ b : Fin m₂,
        eJ (Sum.inr b) = (((Finset.univ \ J).orderIsoOfFin hJc_card) b : Fin m) := fun _ ↦ rfl
    let φ : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)) → (Fin m → Fin N) :=
      fun pω s ↦ match eJ.symm s with
        | Sum.inl a => f (pω.1 a)
        | Sum.inr b => g (pω.2 b)
    have hφ_mem : ∀ pω, φ pω ∈ Finset.univ.filter (fun ω ↦ mask ω = J) := by
      intro pω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext s
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      cases h : eJ.symm s with
      | inl a =>
        have hs : s ∈ J := by
          have := eJ.apply_symm_apply s
          rw [h, heJ_inl] at this
          rw [← this]
          exact ((J.orderIsoOfFin rfl) a).2
        refine ⟨fun _ ↦ hs, fun _ ↦ (eT (pω.1 a)).2⟩
      | inr b =>
        have hs : s ∉ J := by
          have := eJ.apply_symm_apply s
          rw [h, heJ_inr] at this
          rw [← this]
          exact (Finset.mem_sdiff.mp (((Finset.univ \ J).orderIsoOfFin hJc_card) b).2).2
        have hnotT : g (pω.2 b) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2 b)).2).2
        exact ⟨fun hT' ↦ absurd hT' hnotT, fun hJ' ↦ absurd hJ' hs⟩
    have hφ_inj : Set.InjOn φ Set.univ := by
      intro pω₁ _ pω₂ _ heq
      refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ ?_)
      · have h1 := congrFun heq (eJ (Sum.inl a))
        simp only [φ, Equiv.symm_apply_apply] at h1
        exact f.injective h1
      · have h2 := congrFun heq (eJ (Sum.inr a))
        simp only [φ, Equiv.symm_apply_apply] at h2
        exact g.injective h2
    have hφ_surj : ∀ ω ∈ Finset.univ.filter (fun ω ↦ mask ω = J),
        ∃ pω ∈ Finset.univ, φ pω = ω := by
      intro ω hω
      have hmω : mask ω = J := (Finset.mem_filter.mp hω).2
      have hmemT : ∀ a : Fin m₁, ω (eJ (Sum.inl a)) ∈ T := by
        intro a
        have hs : eJ (Sum.inl a) ∈ J := by
          rw [heJ_inl]
          exact ((J.orderIsoOfFin rfl) a).2
        rw [← hmω] at hs
        exact (Finset.mem_filter.mp hs).2
      have hmemTc : ∀ b : Fin m₂, ω (eJ (Sum.inr b)) ∈ Finset.univ \ T := by
        intro b
        have hs : eJ (Sum.inr b) ∈ Finset.univ \ J := by
          rw [heJ_inr]
          exact ((Finset.univ \ J).orderIsoOfFin hJc_card b).2
        rw [← hmω] at hs
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT' ↦ ?_⟩
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)
      let ω₁ : Fin m₁ → Fin (N / 2) := fun a ↦ eT.symm ⟨ω (eJ (Sum.inl a)), hmemT a⟩
      let ω₂ : Fin m₂ → Fin (N / 2) := fun b ↦ eTc.symm ⟨ω (eJ (Sum.inr b)), hmemTc b⟩
      refine ⟨(ω₁, ω₂), Finset.mem_univ _, ?_⟩
      ext s
      cases h : eJ.symm s with
      | inl a =>
        simp only [φ, h]
        have hs : eJ (Sum.inl a) = s := by rw [← h, eJ.apply_symm_apply]
        rw [← hs]
        simp [f, ω₁, eT]
      | inr b =>
        simp only [φ, h]
        have hs : eJ (Sum.inr b) = s := by rw [← h, eJ.apply_symm_apply]
        rw [← hs]
        simp [g, ω₂, eTc]
    rw [← Finset.sum_bij (fun pω _ ↦ φ pω) (fun pω _ ↦ hφ_mem pω)
      (fun pω₁ _ pω₂ _ h ↦ hφ_inj trivial trivial h)
      (fun ω hω ↦ let ⟨pω, hpω, h⟩ := hφ_surj ω hω; ⟨pω, hpω, h⟩)
      (fun _ _ ↦ rfl)]
    have hnorm_eq : ∀ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
        ‖(coordSelector (φ pω) * cutMatrix M T *
          (coordSelector (φ pω))ᵀ).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(coordSelector pω.1 * (M.submatrix f g) *
          (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ := by
      intro pω
      set B := coordSelector pω.1 * (M.submatrix f g) * (coordSelector pω.2)ᵀ
      have hreidx : (coordSelector (φ pω) * cutMatrix M T * (coordSelector (φ pω))ᵀ).reindex
          eJ.symm eJ.symm =
          Matrix.fromBlocks (0 : Matrix (Fin m₁) (Fin m₁) ℝ) B Bᵀ
            (0 : Matrix (Fin m₂) (Fin m₂) ℝ) := by
        ext u v
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, coordSelector_mul_mul_transpose_apply]
        cases u with
        | inl a₁ =>
          cases v with
          | inl a₂ =>
            have ha₁ : f (pω.1 a₁) ∈ T := (eT (pω.1 a₁)).2
            have ha₂ : f (pω.1 a₂) ∈ T := (eT (pω.1 a₂)).2
            simp [φ, cutMatrix, ha₁, ha₂]
          | inr b₂ =>
            have ha₁ : f (pω.1 a₁) ∈ T := (eT (pω.1 a₁)).2
            have hb₂ : g (pω.2 b₂) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2 b₂)).2).2
            simp [φ, cutMatrix, B, ha₁, hb₂]
        | inr b₁ =>
          cases v with
          | inl a₂ =>
            have hb₁ : g (pω.2 b₁) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2 b₁)).2).2
            have ha₂ : f (pω.1 a₂) ∈ T := (eT (pω.1 a₂)).2
            have hsym : M (g (pω.2 b₁)) (f (pω.1 a₂)) = M (f (pω.1 a₂)) (g (pω.2 b₁)) := by
              have := congrFun (congrFun hM (f (pω.1 a₂))) (g (pω.2 b₁))
              simpa only [Matrix.conjTranspose_apply, RCLike.star_def, star_trivial] using this
            simp [φ, cutMatrix, B, hb₁, ha₂, hsym]
          | inr b₂ =>
            have hb₁ : g (pω.2 b₁) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2 b₁)).2).2
            have hb₂ : g (pω.2 b₂) ∉ T := (Finset.mem_sdiff.mp (eTc (pω.2 b₂)).2).2
            simp [φ, cutMatrix, hb₁, hb₂]
      change ‖(toEuclideanLin (𝕜 := ℝ)
        (coordSelector (φ pω) * cutMatrix M T * (coordSelector (φ pω))ᵀ)).toContinuousLinearMap‖ =
        ‖(toEuclideanLin (𝕜 := ℝ) B).toContinuousLinearMap‖
      rw [← opNorm_reindex _ eJ.symm, hreidx]
      exact opNorm_fromBlocks_antiDiag B
    simp_rw [hnorm_eq]
    let idx : Fin (m - 1) := ⟨m₁ - 1, by omega⟩
    have hm₁_idx : idx.1 + 1 = m₁ := by dsimp [idx]; omega
    have hidx_le :
        (∫ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
          ‖(coordSelector pω.1 * (M.submatrix f g) *
            (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ (N / 2)).prod
            (ProbabilityTheory.uniformCoordSampleMeasure m₂ (N / 2)))) ≤ S_sup ^ p := by
      have hle := Finset.le_sup' (f := fun idx' : Fin (m - 1) ↦
        let m₁' := idx'.1 + 1
        let m₂' := m - m₁'
        (∫ pω : (Fin m₁' → Fin (N / 2)) × (Fin m₂' → Fin (N / 2)),
          ‖(coordSelector pω.1 * (M.submatrix f g) *
            (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁' (N / 2)).prod
            (ProbabilityTheory.uniformCoordSampleMeasure m₂' (N / 2)))) ^ (1 / p))
        (Finset.mem_univ idx)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) p) _) hle hp_pos.le
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
      have hm₁_eq : idx.1 + 1 = m₁ := hm₁_idx
      generalize idx.1 + 1 = r at hpow hm₁_eq
      subst hm₁_eq
      exact hpow
    have hprod_int :
        (∫ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
          ‖(coordSelector pω.1 * (M.submatrix f g) *
            (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ (N / 2)).prod
            (ProbabilityTheory.uniformCoordSampleMeasure m₂ (N / 2)))) =
        (((N / 2 : ℝ) ^ m))⁻¹ *
          ∑ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
            ‖(coordSelector pω.1 * (M.submatrix f g) *
              (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
      have : NeZero (N / 2) := ⟨by omega⟩
      rw [integral_prod _ (.of_finite)]
      simp_rw [ProbabilityTheory.integral_uniformCoordSampleMeasure, ← Finset.mul_sum]
      have hpow_m :
          (((N / 2 : ℕ) : ℝ) ^ m₁)⁻¹ * (((N / 2 : ℕ) : ℝ) ^ m₂)⁻¹ =
            ((N / 2 : ℝ) ^ m)⁻¹ := by
        have hhalf : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
          rw [Nat.cast_div (even_iff_two_dvd.mp ⟨k, hkN⟩) (by norm_num)]
          norm_num
        rw [hhalf, ← mul_inv, ← pow_add, show m₁ + m₂ = m by omega]
      rw [← mul_assoc, hpow_m, Fintype.sum_prod_type]
    rw [hprod_int] at hidx_le
    have hpow_pos : (0 : ℝ) < (N / 2 : ℝ) ^ m := by positivity
    rwa [inv_mul_le_iff₀ hpow_pos] at hidx_le
  calc ((N ^ m : ℝ))⁻¹ * ∑ J : Finset (Fin m),
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ mask ω = J),
            ‖(coordSelector ω * cutMatrix M T *
              (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ≤ ((N ^ m : ℝ))⁻¹ * ∑ _J : Finset (Fin m), (((N / 2 : ℝ) ^ m) * S_sup ^ p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ ↦ hJ_bound J)
          (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) m))
    _ = ((N ^ m : ℝ))⁻¹ * ((2 ^ m : ℝ) * ((N / 2 : ℝ) ^ m) * S_sup ^ p) := by
        simp [Finset.card_univ, Fintype.card_fin, mul_assoc]
    _ = S_sup ^ p := by
        have h2N : (2 : ℝ) ^ m * ((N / 2 : ℝ) ^ m) = (N : ℝ) ^ m := by
          rw [← mul_pow]
          congr 1
          ring
        have hNm_ne : (N : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
        rw [h2N, inv_mul_cancel_left₀ hNm_ne]

end DecouplingHelpers

section MainDecoupling

/-- **Hollow-matrix uniform subsampling decoupling** (Tropp 2008, Theorem 9): for an even integer
`N ≥ 2`, a hollow symmetric matrix `M ∈ ℝ^{N × N}` (`M_{i,i} = 0`), a sample size `m ≥ 2`, and
`p ≥ 1`, there exist injective embeddings `f, g : Fin (N / 2) ↪ Fin N` defining an
`(N / 2) × (N / 2)` submatrix `M.submatrix f g` such that
`(𝔼 ‖S M Sᵀ‖₂^p)^{1/p} ≤ 2 max_{m₁+m₂=m, m₁,m₂≥1} (𝔼 ‖S₁ (M.submatrix f g) S₂ᵀ‖₂^p)^{1/p}`. -/
theorem exists_submatrix_hollow_subsampling_moment_le
    {N m : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N) (hm2 : 2 ≤ m)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ (f g : Fin (N / 2) ↪ Fin N),
      (∫ ω, ‖(coordSelector ω * M * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
        2 * (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun idx : Fin (m - 1) ↦
          let m₁ := idx.1 + 1
          let m₂ := m - m₁
          (∫ pω : (Fin m₁ → Fin (N / 2)) × (Fin m₂ → Fin (N / 2)),
            ‖(coordSelector pω.1 * (M.submatrix f g) *
              (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ (N / 2)).prod
              (ProbabilityTheory.uniformCoordSampleMeasure m₂ (N / 2)))) ^ (1 / p)) := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  obtain ⟨k, hkN⟩ := hNeven
  have hN_eq : N = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_eq : N / 2 = k := by omega
  have hk_pos : 0 < k := by omega
  set P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hP_card : P.card = Nat.choose (2 * k) k := by simp [P, hN_eq]
  have hP_ne : P.Nonempty := by
    rw [← Finset.card_pos, hP_card]
    exact Nat.choose_pos (by omega)
  set c_num : ℕ := 2 * Nat.choose (2 * k - 2) (k - 1)
  have hc_num_pos : 0 < c_num := by
    have : 0 < Nat.choose (2 * k - 2) (k - 1) := Nat.choose_pos (by omega)
    omega
  have hsum_Msplit : ∀ i j : Fin N, ∑ T ∈ P, cutMatrix M T i j = (c_num : ℝ) * M i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [cutMatrix, hdiag i]
    · have hfilter : ∑ T ∈ P, cutMatrix M T i j =
          ((P.filter fun T ↦ (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T)).card : ℝ) * M i j := by
        simp only [cutMatrix]
        rw [← Finset.sum_filter]
        simp
      rw [hfilter]; congr 2
      have hdisj : Disjoint (P.filter fun T ↦ i ∈ T ∧ j ∉ T)
          (P.filter fun T ↦ j ∈ T ∧ i ∉ T) := by
        rw [Finset.disjoint_filter]; intro T _ h1 h2; exact h1.2 h2.1
      have hunion : (P.filter fun T ↦ (i ∈ T ∧ j ∉ T) ∨ (i ∉ T ∧ j ∈ T)) =
          (P.filter fun T ↦ i ∈ T ∧ j ∉ T) ∪ (P.filter fun T ↦ j ∈ T ∧ i ∉ T) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        card_powersetCard_mem_notMem hk1 hij, card_powersetCard_mem_notMem hk1 (Ne.symm hij),
        hN_eq]
      omega
  set scale : ℝ := (P.card : ℝ) / (c_num : ℝ)
  have hscale_nonneg : 0 ≤ scale := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hscale_le_two : scale ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hc_num_pos)]
    have hbin := choose_two_mul_mul_sq k hk1
    have h4k : (2 * k) * (2 * k - 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul_left _ (by omega)
    have hmul_le : Nat.choose (2 * k) k * (k * k) ≤ (2 * c_num) * (k * k) := by
      dsimp [c_num]; nlinarith
    have hnat : P.card ≤ 2 * c_num := by
      rw [hP_card]; exact Nat.le_of_mul_le_mul_right hmul_le (Nat.mul_pos hk_pos hk_pos)
    exact_mod_cast hnat
  have hM_decomp : ∀ ω : Fin m → Fin N,
      coordSelector ω * M * (coordSelector ω)ᵀ =
        (scale / (P.card : ℝ)) • ∑ T ∈ P,
          coordSelector ω * cutMatrix M T * (coordSelector ω)ᵀ := by
    intro ω; ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, coordSelector_mul_mul_transpose_apply,
      smul_eq_mul, hsum_Msplit]
    have hP0 : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hP_ne)
    have hc0 : (c_num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_num_pos.ne'
    dsimp [scale]; field_simp
  have havg_bound :
      (∫ ω, ‖(coordSelector ω * M * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
        2 * ((P.card : ℝ)⁻¹ * ∑ T ∈ P,
          (∫ ω, ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p)) := by
    have hP_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne)
    have hpt : ∀ ω : Fin m → Fin N,
        ‖(coordSelector ω * M * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤
          ∑ T ∈ P, (scale / (P.card : ℝ)) *
            ‖(coordSelector ω * cutMatrix M T *
              (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ := by
      intro ω
      have hlin :
          ((scale / (P.card : ℝ)) • ∑ T ∈ P,
            coordSelector ω * cutMatrix M T *
              (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap =
          (scale / (P.card : ℝ)) • ∑ T ∈ P,
            (coordSelector ω * cutMatrix M T *
              (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap := by
        ext x; simp
      rw [hM_decomp ω, hlin, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hscale_nonneg hP_pos.le), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (div_nonneg hscale_nonneg hP_pos.le)
    have hmono :
        (∫ ω, ‖(coordSelector ω * M * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
          (∫ ω, (∑ T ∈ P, (scale / (P.card : ℝ)) *
            ‖(coordSelector ω * cutMatrix M T *
              (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖) ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) := by
      refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (.of_finite) (ae_of_all _ fun ω ↦
            Real.rpow_le_rpow (norm_nonneg _) (hpt ω) hp_pos.le))
        (one_div_nonneg.mpr hp_pos.le)
    have hmink := rpow_integral_sum_le P (ProbabilityTheory.uniformCoordSampleMeasure m N)
      (fun T ω ↦ (scale / (P.card : ℝ)) *
        ‖(coordSelector ω * cutMatrix M T *
          (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖)
      (fun _ _ _ ↦ mul_nonneg (div_nonneg hscale_nonneg hP_pos.le) (norm_nonneg _)) hp
    have hterm : ∑ T ∈ P,
        (∫ ω, ((scale / (P.card : ℝ)) *
          ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖) ^ p
          ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) =
        scale * ((P.card : ℝ)⁻¹ * ∑ T ∈ P,
          (∫ ω, ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p)) := by
      rw [← mul_assoc, mul_comm scale, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hc0 : 0 ≤ scale / (P.card : ℝ) := div_nonneg hscale_nonneg hP_pos.le
      simp_rw [Real.mul_rpow hc0 (norm_nonneg _)]
      rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc0 p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul hc0, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      ring
    calc (∫ ω, ‖(coordSelector ω * M * (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p)
        ≤ _ := hmono
      _ ≤ _ := hmink
      _ = scale * ((P.card : ℝ)⁻¹ * ∑ T ∈ P, _) := hterm
      _ ≤ 2 * ((P.card : ℝ)⁻¹ * ∑ T ∈ P, _) :=
          mul_le_mul_of_nonneg_right hscale_le_two
            (mul_nonneg (inv_nonneg.mpr hP_pos.le) (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _))
  obtain ⟨T, hTP, hT_max⟩ := Finset.exists_max_image P
    (fun T ↦ (∫ ω, ‖(coordSelector ω * cutMatrix M T *
      (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p)) hP_ne
  have hT_ge_avg : (P.card : ℝ)⁻¹ * ∑ T' ∈ P,
      (∫ ω, ‖(coordSelector ω * cutMatrix M T' *
        (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) ≤
      (∫ ω, ‖(coordSelector ω * cutMatrix M T *
        (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hP_ne))]
    calc ∑ T' ∈ P, (∫ ω, ‖(coordSelector ω * cutMatrix M T' *
          (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p)
        ≤ ∑ _T' ∈ P, (∫ ω, ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) :=
          Finset.sum_le_sum hT_max
      _ = (P.card : ℝ) * (∫ ω, ‖(coordSelector ω * cutMatrix M T *
            (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂ProbabilityTheory.uniformCoordSampleMeasure m N) ^ (1 / p) := by simp
  have hT_card : T.card = N / 2 := (Finset.mem_powersetCard.mp hTP).2.trans hk_eq.symm
  exact ⟨_, _, havg_bound.trans (mul_le_mul_of_nonneg_left
    (hT_ge_avg.trans (cutMatrix_subsampling_moment_le hN2 ⟨k, hkN⟩ hm2 hM hT_card hp))
    zero_le_two)⟩

end MainDecoupling

section Witnesses

/-- Non-vacuity witness on `N = 2, m = 2`: decoupling applies to the hollow symmetric matrix
`Matrix.of ![![0, 1], ![1, 0]]` with `p = 1`. -/
theorem hollowMatrixDecoupling_fin_two_witness :
    ∃ (f g : Fin 1 ↪ Fin 2),
      (∫ ω, ‖(coordSelector ω * (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) *
          (coordSelector ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (1 : ℝ)
          ∂ProbabilityTheory.uniformCoordSampleMeasure 2 2) ^ (1 / (1 : ℝ)) ≤
        2 * (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.zero_lt_one⟩⟩) fun idx : Fin 1 ↦
          let m₁ := idx.1 + 1
          let m₂ := 2 - m₁
          (∫ pω : (Fin m₁ → Fin 1) × (Fin m₂ → Fin 1),
            ‖(coordSelector pω.1 *
              ((Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).submatrix f g) *
              (coordSelector pω.2)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ (1 : ℝ)
            ∂((ProbabilityTheory.uniformCoordSampleMeasure m₁ 1).prod
              (ProbabilityTheory.uniformCoordSampleMeasure m₂ 1))) ^ (1 / (1 : ℝ))) :=
  exists_submatrix_hollow_subsampling_moment_le le_rfl ⟨1, rfl⟩ le_rfl
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by fin_cases i <;> rfl) le_rfl

end Witnesses

end Matrix
