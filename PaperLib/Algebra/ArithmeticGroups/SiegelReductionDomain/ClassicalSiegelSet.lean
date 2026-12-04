module

public import PaperLib.LinearAlgebra.Matrix.IwasawaDecomposition
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix

/-!
# Classical Siegel Sets and Hermite–Borel Reduction in `SL(n, ℝ)`

This module formalizes split-torus Siegel cones, bounded unipotent upper-triangular boxes,
classical closed Siegel sets `𝔖_{t,u}` in `SL(n, ℝ)`, Borel's root-conjugation boundedness lemma,
and the unconditional Hermite–Borel reduction theorem `SL(n, ℝ) = 𝔖_{t,u} · SL(n, ℤ)` for all
`n : ℕ`, `t ≥ 2 / √3`, and `u ≥ 1 / 2` (Hermite 1850; Borel 1969, Theorem 1.4 and §§1.2–1.6).
It further establishes sharpness of the Hermite constant `2 / √3` at `n = 2` via the hexagonal
lattice matrix and provides an explicit `SL(2, ℤ)` reduction witness on a concrete shear-swapped
matrix in `SL(2, ℝ)`.

## Main declarations

* `siegelDiagCone`, `mem_siegelDiagCone_iff`, `const_one_mem_siegelDiagCone`,
  `siegelDiagCone_mono`, `mem_siegelDiagCone_le_pow_mul`: split-torus Siegel cone `d_i > 0`,
  `∏_i d_i = 1`, `d_i ≤ t d_{i+1}`, monotonicity, and root-power bounds `d_i ≤ t^{j - i} d_j`.
* `boundedUnipotentMat`, `one_mem_boundedUnipotentMat`, `boundedUnipotentMat_mono`,
  `isCompact_boundedUnipotentMat`, `isClosed_boundedUnipotentMat`: bounded unipotent
  upper-triangular box `|Z_{i,j}| ≤ u` (`i < j`), monotonicity, compactness, and closedness.
* `diagonal_conj_apply`, `isUnipotentUpperTriangular_diagonal_conj`,
  `abs_diagonal_conj_apply_le_of_lt`, `abs_diagonal_conj_apply_le`,
  `exists_uniform_bound_diagonal_conj`: Borel's root-conjugation boundedness for
  `diagonal d * Z * (diagonal d)⁻¹`.
* `classicalSiegelSet`, `mem_classicalSiegelSet_iff_iwasawa`, `classicalSiegelSet_mono`,
  `one_mem_classicalSiegelSet`: classical closed Siegel sets in `SL(n, ℝ)` and equivalence with
  constructive Gram–Schmidt Iwasawa factors.
* `slIntToReal`, `exists_slInt_mulVec_eq_single_zero`,
  `exists_mul_slInt_mem_classicalSiegelSet`: arithmetic inclusion `SL(n, ℤ) →* SL(n, ℝ)`,
  Bézout row reduction in `SL(n + 1, ℤ)`, and Hermite–Borel reduction for all `n : ℕ`.
* `hexagonalSiegelCounterexample`, `hexagonalSiegelCounterexample_mul_notMem_classicalSiegelSet`,
  `forall_exists_mul_slInt_mem_classicalSiegelSet_two_iff`, `shearSwapExample`,
  `shearSwapReducer`, `shearSwapExample_mul_reducer_mem_classicalSiegelSet`: sharpness of
  `2 / √3` at `n = 2` and explicit `SL(2, ℝ)` reduction witness.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix MatrixGroups

namespace Algebra.ArithmeticGroups.ClassicalSiegelSet

/-! ### 1. Split-torus Siegel cones, bounded unipotent boxes, and classical Siegel sets -/

section SiegelGeometry

/-- The split-torus Siegel diagonal cone of parameter `t : ℝ` in `ℝ^n`, consisting of strictly
positive diagonal vectors `d : Fin n → ℝ` of unit product satisfying `d i ≤ t * d (i + 1)` for
all simple positive roots. -/
def siegelDiagCone (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {d | (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩}

/-- Membership characterization for `siegelDiagCone`. -/
theorem mem_siegelDiagCone_iff {n : ℕ} {t : ℝ} {d : Fin n → ℝ} :
    d ∈ siegelDiagCone n t ↔
      (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧
        ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩ :=
  Iff.rfl

/-- For `1 ≤ t`, the constant all-ones vector belongs to `siegelDiagCone n t`. -/
theorem const_one_mem_siegelDiagCone {n : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ siegelDiagCone n t := by
  refine ⟨fun _ ↦ zero_lt_one, by simp, fun _ _ ↦ ?_⟩
  linarith

/-- In dimension `0`, every vector in `Fin 0 → ℝ` belongs to `siegelDiagCone 0 t`. -/
@[scoped simp]
theorem mem_siegelDiagCone_zero (t : ℝ) (d : Fin 0 → ℝ) :
    d ∈ siegelDiagCone 0 t :=
  ⟨fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩

/-- In dimension `1`, the constant all-ones vector belongs to `siegelDiagCone 1 t` for every
`t : ℝ`. -/
@[scoped simp]
theorem mem_siegelDiagCone_one (t : ℝ) :
    (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ siegelDiagCone 1 t := by
  refine ⟨fun _ ↦ zero_lt_one, by simp, fun i hi ↦ ?_⟩
  omega

/-- The Siegel diagonal cone is monotone in the root threshold parameter `t`. -/
theorem siegelDiagCone_mono {n : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    siegelDiagCone n t₁ ⊆ siegelDiagCone n t₂ := by
  intro d hd
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  exact (hd.2.2 i hi).trans (mul_le_mul_of_nonneg_right ht (hd.1 ⟨i.val + 1, hi⟩).le)

private lemma siegelDiagCone_le_pow_aux {n : ℕ} {t : ℝ} {d : Fin n → ℝ}
    (hd : d ∈ siegelDiagCone n t) (i : Fin n) :
    ∀ (k : ℕ) (hk : i.val + k < n), d i ≤ t ^ k * d ⟨i.val + k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have heq : (⟨i.val + 0, hk⟩ : Fin n) = i := by
      apply Fin.ext
      simp
    rw [pow_zero, one_mul, heq]
  | succ k ih =>
    intro hk
    have hk0 : i.val + k < n := by omega
    have hk_step : (⟨i.val + k, hk0⟩ : Fin n).val + 1 < n := by
      change (i.val + k) + 1 < n
      omega
    have ht_pos : 0 < t :=
      (mul_pos_iff_of_pos_right (hd.1 _)).mp ((hd.1 _).trans_le (hd.2.2 ⟨i.val + k, hk0⟩ hk_step))
    have hmul : t ^ k * d ⟨i.val + k, hk0⟩ ≤ t ^ k * (t * d ⟨i.val + k + 1, hk_step⟩) :=
      mul_le_mul_of_nonneg_left (hd.2.2 ⟨i.val + k, hk0⟩ hk_step) (pow_nonneg ht_pos.le k)
    have hidx : (⟨i.val + k + 1, hk_step⟩ : Fin n) = ⟨i.val + (k + 1), hk⟩ := by
      apply Fin.ext
      dsimp
      omega
    calc
      d i ≤ t ^ k * d ⟨i.val + k, hk0⟩ := ih hk0
      _ ≤ t ^ k * (t * d ⟨i.val + k + 1, hk_step⟩) := hmul
      _ = t ^ (k + 1) * d ⟨i.val + (k + 1), hk⟩ := by rw [hidx, pow_succ, mul_assoc]

/-- For `d ∈ siegelDiagCone n t` and `i ≤ j`, the positive root ratio satisfies
`d i ≤ t ^ (j.val - i.val) * d j`. -/
theorem mem_siegelDiagCone_le_pow_mul {n : ℕ} {t : ℝ} {d : Fin n → ℝ}
    (hd : d ∈ siegelDiagCone n t) {i j : Fin n} (hij : i ≤ j) :
    d i ≤ t ^ (j.val - i.val) * d j := by
  have hij_val : i.val ≤ j.val := hij
  have hk : i.val + (j.val - i.val) < n := by omega
  have haux := siegelDiagCone_le_pow_aux hd i (j.val - i.val) hk
  have hj_eq : (⟨i.val + (j.val - i.val), hk⟩ : Fin n) = j := by
    apply Fin.ext
    dsimp
    omega
  rwa [hj_eq] at haux

/-- The bounded unipotent upper-triangular box of width `u : ℝ` in `M_n(ℝ)`, consisting of
unipotent upper-triangular matrices `Z` with `|Z i j| ≤ u` strictly above the diagonal. -/
def boundedUnipotentMat (n : ℕ) (u : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Z | Z.IsUnipotentUpperTriangular ∧ ∀ i j : Fin n, i < j → |Z i j| ≤ u}

/-- Membership characterization for `boundedUnipotentMat`. -/
theorem mem_boundedUnipotentMat_iff {n : ℕ} {u : ℝ} {Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ boundedUnipotentMat n u ↔
      Z.IsUnipotentUpperTriangular ∧ ∀ i j : Fin n, i < j → |Z i j| ≤ u :=
  Iff.rfl

/-- For `0 ≤ u`, the identity matrix belongs to `boundedUnipotentMat n u`. -/
theorem one_mem_boundedUnipotentMat {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ boundedUnipotentMat n u := by
  refine ⟨Matrix.isUnipotentUpperTriangular_one, fun i j hij ↦ ?_⟩
  rw [Matrix.one_apply_ne hij.ne, abs_zero]
  exact hu

/-- The bounded unipotent box is monotone in the off-diagonal bound `u`. -/
theorem boundedUnipotentMat_mono {n : ℕ} {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    boundedUnipotentMat n u₁ ⊆ boundedUnipotentMat n u₂ :=
  fun _ hZ ↦ ⟨hZ.1, fun i j hij ↦ (hZ.2 i j hij).trans hu⟩

/-- The bounded unipotent upper-triangular box `boundedUnipotentMat n u` is compact in the matrix
topology on `M_n(ℝ)`. -/
theorem isCompact_boundedUnipotentMat (n : ℕ) (u : ℝ) :
    IsCompact (boundedUnipotentMat n u) := by
  let S : Fin n → Fin n → Set ℝ := fun i j ↦
    if j < i then ({0} : Set ℝ) else if i = j then ({1} : Set ℝ) else Set.Icc (-u) u
  let P : Set (Fin n → Fin n → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ S i j
  have hP : IsCompact P := by
    refine isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ ?_
    dsimp only [S]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_Icc
  have hcont : Continuous (fun f : Fin n → Fin n → ℝ ↦ Matrix.of f) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have himg : (fun f : Fin n → Fin n → ℝ ↦ Matrix.of f) '' P = boundedUnipotentMat n u := by
    ext Z
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨(Matrix.isUnipotentUpperTriangular_def _).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩,
          fun i j hij ↦ ?_⟩
      · have hlt : j < i := hji
        simpa [S, hlt] using hf i trivial j trivial
      · simpa [S] using hf i trivial i trivial
      · simpa [S, asymm hij, hij.ne, abs_le] using hf i trivial j trivial
    · rintro ⟨hZ_uni, hbound⟩
      refine ⟨fun i j ↦ Z i j, fun i _ j _ ↦ ?_, rfl⟩
      dsimp only [S]
      split_ifs with hji hij
      · exact hZ_uni.apply_of_lt hji
      · rw [← hij]
        exact hZ_uni.apply_diag i
      · exact abs_le.mp (hbound i j (lt_of_le_of_ne (not_lt.mp hji) hij))
  rw [← himg]
  exact hP.image hcont

/-- The bounded unipotent upper-triangular box `boundedUnipotentMat n u` is closed in `M_n(ℝ)`. -/
theorem isClosed_boundedUnipotentMat (n : ℕ) (u : ℝ) :
    IsClosed (boundedUnipotentMat n u) :=
  (isCompact_boundedUnipotentMat n u).isClosed

private lemma inv_diagonal_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(hd i).ne']
  · simp [hij]

/-- Explicit entry formula `(diagonal d * Z * (diagonal d)⁻¹) i j = d i * Z i j * (d j)⁻¹` when
all entries of `d` are strictly positive. -/
theorem diagonal_conj_apply {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.diagonal d * Z * (Matrix.diagonal d)⁻¹) i j = d i * Z i j * (d j)⁻¹ := by
  rw [inv_diagonal_of_pos hd]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Conjugating a unipotent upper-triangular matrix `Z` by a strictly positive diagonal matrix
`diagonal d` preserves unipotent upper-triangularity. -/
theorem isUnipotentUpperTriangular_diagonal_conj {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsUnipotentUpperTriangular) :
    (Matrix.diagonal d * Z * (Matrix.diagonal d)⁻¹).IsUnipotentUpperTriangular := by
  rw [Matrix.isUnipotentUpperTriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [diagonal_conj_apply hd Z i j, hZ.apply_of_lt (show j < i from hji), mul_zero, zero_mul]
  · rw [diagonal_conj_apply hd Z i i, hZ.apply_diag i, mul_one, mul_inv_cancel₀ (hd i).ne']

/-- **Borel's root-conjugation bound (strictly superdiagonal entries)**: for
`d ∈ siegelDiagCone n t`, `Z ∈ boundedUnipotentMat n u`, and `i < j`, the `(i, j)` entry of
`diagonal d * Z * (diagonal d)⁻¹` has absolute value at most `u * t ^ (j.val - i.val)`. -/
theorem abs_diagonal_conj_apply_le_of_lt {n : ℕ} {t u : ℝ} {d : Fin n → ℝ}
    (hd : d ∈ siegelDiagCone n t) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z ∈ boundedUnipotentMat n u) {i j : Fin n} (hij : i < j) :
    |(Matrix.diagonal d * Z * (Matrix.diagonal d)⁻¹) i j| ≤ u * t ^ (j.val - i.val) := by
  have hdj : 0 < d j := hd.1 j
  have hratio_le : d i * (d j)⁻¹ ≤ t ^ (j.val - i.val) := by
    calc
      d i * (d j)⁻¹ ≤ (t ^ (j.val - i.val) * d j) * (d j)⁻¹ :=
        mul_le_mul_of_nonneg_right (mem_siegelDiagCone_le_pow_mul hd hij.le) (inv_nonneg.mpr hdj.le)
      _ = t ^ (j.val - i.val) := by rw [mul_assoc, mul_inv_cancel₀ hdj.ne', mul_one]
  have hratio_pos : 0 < d i * (d j)⁻¹ := mul_pos (hd.1 i) (inv_pos.mpr hdj)
  rw [diagonal_conj_apply hd.1 Z i j]
  have rearr : d i * Z i j * (d j)⁻¹ = (d i * (d j)⁻¹) * Z i j := by ring
  rw [rearr, abs_mul, abs_of_pos hratio_pos]
  calc
    (d i * (d j)⁻¹) * |Z i j| ≤ t ^ (j.val - i.val) * |Z i j| :=
      mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _)
    _ ≤ t ^ (j.val - i.val) * u :=
      mul_le_mul_of_nonneg_left (hZ.2 i j hij) (hratio_pos.le.trans hratio_le)
    _ = u * t ^ (j.val - i.val) := mul_comm _ _

/-- **Borel's root-conjugation bound (all entries)**: for `d ∈ siegelDiagCone n t` and
`Z ∈ boundedUnipotentMat n u`, every `(i, j)` entry of `diagonal d * Z * (diagonal d)⁻¹` is
bounded in absolute value by `max 1 (max u 0 * max t 1 ^ n)`. -/
theorem abs_diagonal_conj_apply_le {n : ℕ} {t u : ℝ} {d : Fin n → ℝ}
    (hd : d ∈ siegelDiagCone n t) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z ∈ boundedUnipotentMat n u) (i j : Fin n) :
    |(Matrix.diagonal d * Z * (Matrix.diagonal d)⁻¹) i j| ≤
      max 1 (max u 0 * max t 1 ^ n) := by
  have hconj_uni := isUnipotentUpperTriangular_diagonal_conj hd.1 hZ.1
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hlt := abs_diagonal_conj_apply_le_of_lt hd hZ hij
    have hu0 : 0 ≤ u := (abs_nonneg (Z i j)).trans (hZ.2 i j hij)
    have ht_pos : 0 < t :=
      (mul_pos_iff_of_pos_right (hd.1 _)).mp
        ((hd.1 i).trans_le (hd.2.2 ⟨i.val, i.isLt⟩ (by omega : i.val + 1 < n)))
    have hpow : t ^ (j.val - i.val) ≤ max t 1 ^ n :=
      (pow_le_pow_left₀ ht_pos.le (le_max_left t 1) _).trans
        (pow_le_pow_right₀ (le_max_right t 1) (by omega))
    have hprod : u * t ^ (j.val - i.val) ≤ max u 0 * max t 1 ^ n :=
      (mul_le_mul_of_nonneg_left hpow hu0).trans
        (mul_le_mul_of_nonneg_right (le_max_left u 0)
          (pow_nonneg (zero_le_one.trans (le_max_right t 1)) n))
    exact (hlt.trans hprod).trans (le_max_right 1 _)
  · rw [hconj_uni.apply_diag i, abs_one]
    exact le_max_left 1 _
  · rw [hconj_uni.apply_of_lt hji, abs_zero]
    exact zero_le_one.trans (le_max_left 1 _)

/-- **Borel's uniform root-conjugation boundedness**: there exists a nonnegative constant `C`
depending only on `(n, t, u)` bounding all entries of `diagonal d * Z * (diagonal d)⁻¹` uniformly
over `d ∈ siegelDiagCone n t` and `Z ∈ boundedUnipotentMat n u`. -/
theorem exists_uniform_bound_diagonal_conj (n : ℕ) (t u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d ∈ siegelDiagCone n t, ∀ Z ∈ boundedUnipotentMat n u,
      ∀ i j : Fin n, |(Matrix.diagonal d * Z * (Matrix.diagonal d)⁻¹) i j| ≤ C :=
  ⟨max 1 (max u 0 * max t 1 ^ n), zero_le_one.trans (le_max_left 1 _),
    fun _ hd _ hZ i j ↦ abs_diagonal_conj_apply_le hd hZ i j⟩

/-- The classical closed Siegel set `𝔖_{t,u} ⊆ SL(n, ℝ)` of parameters `(t, u)`, consisting of
matrices admitting an Iwasawa decomposition `g.1 = R * diagonal d * Z` with
`d ∈ siegelDiagCone n t` and `Z ∈ boundedUnipotentMat n u`. -/
def classicalSiegelSet (n : ℕ) (t u : ℝ) : Set SL(n, ℝ) :=
  {g | ∃ R d Z, Matrix.IsIwasawaDecomposition g.1 R d Z ∧
    d ∈ siegelDiagCone n t ∧ Z ∈ boundedUnipotentMat n u}

/-- Definitional membership characterization for `classicalSiegelSet`. -/
theorem mem_classicalSiegelSet_iff {n : ℕ} {t u : ℝ} {g : SL(n, ℝ)} :
    g ∈ classicalSiegelSet n t u ↔
      ∃ R d Z, Matrix.IsIwasawaDecomposition g.1 R d Z ∧
        d ∈ siegelDiagCone n t ∧ Z ∈ boundedUnipotentMat n u :=
  Iff.rfl

/-- Characterization of `classicalSiegelSet` in terms of the constructive Gram–Schmidt factors
`Matrix.iwasawaDiag` and `Matrix.iwasawaUnipotent`. -/
theorem mem_classicalSiegelSet_iff_iwasawa {n : ℕ} {t u : ℝ} {g : SL(n, ℝ)} :
    g ∈ classicalSiegelSet n t u ↔
      Matrix.iwasawaDiag g.1 ∈ siegelDiagCone n t ∧
        Matrix.iwasawaUnipotent g.1 ∈ boundedUnipotentMat n u := by
  have hunit : IsUnit g.1.det := by
    rw [g.2]
    exact isUnit_one
  have hGS := Matrix.isIwasawaDecomposition_of_isUnit_det hunit
  constructor
  · rintro ⟨R, d, Z, hIwa, hd, hZ⟩
    obtain ⟨_, rfl, rfl⟩ := hIwa.eq_of_isIwasawaDecomposition hGS
    exact ⟨hd, hZ⟩
  · rintro ⟨hd, hZ⟩
    exact ⟨Matrix.iwasawaOrthogonal g.1, Matrix.iwasawaDiag g.1, Matrix.iwasawaUnipotent g.1,
      hGS, hd, hZ⟩

/-- Monotonicity of `classicalSiegelSet n t u` in both parameters `(t, u)`. -/
theorem classicalSiegelSet_mono {n : ℕ} {t₁ t₂ u₁ u₂ : ℝ} (ht : t₁ ≤ t₂) (hu : u₁ ≤ u₂) :
    classicalSiegelSet n t₁ u₁ ⊆ classicalSiegelSet n t₂ u₂ :=
  fun _ ⟨R, d, Z, hIwa, hd, hZ⟩ ↦ ⟨R, d, Z, hIwa, siegelDiagCone_mono ht hd,
    boundedUnipotentMat_mono hu hZ⟩

/-- For `1 ≤ t` and `0 ≤ u`, the identity element `1 : SL(n, ℝ)` belongs to
`classicalSiegelSet n t u`. -/
theorem one_mem_classicalSiegelSet {n : ℕ} {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (1 : SL(n, ℝ)) ∈ classicalSiegelSet n t u :=
  ⟨1, fun _ ↦ 1, 1, Matrix.IsIwasawaDecomposition.one n,
    const_one_mem_siegelDiagCone ht, one_mem_boundedUnipotentMat hu⟩

/-- Every element of `SL(0, ℝ)` belongs to `classicalSiegelSet 0 t u`. -/
@[scoped simp]
theorem mem_classicalSiegelSet_zero (t u : ℝ) (g : SL(0, ℝ)) :
    g ∈ classicalSiegelSet 0 t u := by
  rw [Subsingleton.elim g 1]
  exact ⟨1, fun _ ↦ 1, 1, Matrix.IsIwasawaDecomposition.one 0,
    mem_siegelDiagCone_zero t _, ⟨Matrix.isUnipotentUpperTriangular_one, fun i ↦ Fin.elim0 i⟩⟩

/-- Every element of `SL(1, ℝ)` belongs to `classicalSiegelSet 1 t u`. -/
@[scoped simp]
theorem mem_classicalSiegelSet_one (t u : ℝ) (g : SL(1, ℝ)) :
    g ∈ classicalSiegelSet 1 t u := by
  rw [Subsingleton.elim g 1]
  refine ⟨1, fun _ ↦ 1, 1, Matrix.IsIwasawaDecomposition.one 1, mem_siegelDiagCone_one t,
    ⟨Matrix.isUnipotentUpperTriangular_one, fun i j hij ↦ ?_⟩⟩
  omega

end SiegelGeometry

/-! ### 2. Bézout row reduction in `SL(n + 1, ℤ)` and Hermite–Borel reduction -/

section HermiteBorelReduction

/-- The standard group homomorphism embedding the arithmetic subgroup `SL(n, ℤ)` into
`SL(n, ℝ)` via `Int.castRingHom ℝ`. -/
def slIntToReal (n : ℕ) : SL(n, ℤ) →* SL(n, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- Entrywise coercion formula for `slIntToReal`. -/
@[scoped simp]
theorem coe_slIntToReal_apply (n : ℕ) (γ : SL(n, ℤ)) (i j : Fin n) :
    (slIntToReal n γ).1 i j = (γ.1 i j : ℝ) :=
  rfl

/-- The arithmetic group inclusion `slIntToReal n : SL(n, ℤ) →* SL(n, ℝ)` is injective. -/
theorem slIntToReal_injective (n : ℕ) :
    Function.Injective (slIntToReal n) := by
  intro γ₁ γ₂ h
  ext i j
  have hij : (γ₁.1 i j : ℝ) = (γ₂.1 i j : ℝ) := by
    simpa [slIntToReal] using congrArg (fun M : SL(n, ℝ) ↦ M.1 i j) h
  exact Int.cast_injective hij

private def borderUpper {n : ℕ} {R : Type*} [Zero R] (a₀ : R) (u₀ : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cases (Fin.cases a₀ u₀) (fun i ↦ Fin.cases 0 (fun j ↦ M i j)))

private lemma borderUpper_mul {n : ℕ} {R : Type*} [Semiring R] (a₁ a₂ : R) (u₁ u₂ : Fin n → R)
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    borderUpper a₁ u₁ M₁ * borderUpper a₂ u₂ M₂ =
      borderUpper (a₁ * a₂) (fun j ↦ a₁ * u₂ j + ∑ k : Fin n, u₁ k * M₂ k j) (M₁ * M₂) := by
  ext r c
  refine Fin.cases ?_ (fun a ↦ ?_) r
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [borderUpper]
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [borderUpper]
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [borderUpper]
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [borderUpper, Matrix.mul_apply]

private lemma borderUpper_one {n : ℕ} {R : Type*} [Semiring R] :
    borderUpper (1 : R) 0 (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext r c
  refine Fin.cases ?_ (fun a ↦ ?_) r
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · rfl
    · rw [Matrix.one_apply_ne (Fin.succ_ne_zero b).symm]
      rfl
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · rw [Matrix.one_apply_ne (Fin.succ_ne_zero a)]
      rfl
    · simp [borderUpper, Matrix.one_apply]

private lemma borderUpper_zero_transpose {n : ℕ} {R : Type*} [Zero R] (a₀ : R)
    (M : Matrix (Fin n) (Fin n) R) :
    (borderUpper a₀ 0 M)ᵀ = borderUpper a₀ 0 Mᵀ := by
  ext r c
  refine Fin.cases ?_ (fun a ↦ ?_) r
  · refine Fin.cases rfl (fun _ ↦ rfl) c
  · refine Fin.cases rfl (fun _ ↦ rfl) c

private lemma borderUpper_mem_orthogonalGroup {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    borderUpper 1 0 R ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hR ⊢
  rw [borderUpper_zero_transpose, borderUpper_mul, hR]
  have h0 : (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
  simp only [mul_one, mul_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, h0]
  exact borderUpper_one (n := n) (R := ℝ)

private lemma borderUpper_det {n : ℕ} {R : Type*} [CommRing R] (a₀ : R) (u₀ : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) :
    (borderUpper a₀ u₀ M).det = a₀ * M.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have htail : ∑ i : Fin n, (-1) ^ (i.succ : ℕ) * borderUpper a₀ u₀ M i.succ 0 *
      ((borderUpper a₀ u₀ M).submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [borderUpper]
  have hsub : (borderUpper a₀ u₀ M).submatrix (0 : Fin (n + 1)).succAbove Fin.succ = M := by
    ext i j
    rfl
  rw [htail, add_zero, hsub]
  simp [borderUpper]

private lemma isUnipotentUpperTriangular_borderUpper {n : ℕ} (u₀ : Fin n → ℝ)
    {Z₂ : Matrix (Fin n) (Fin n) ℝ} (hZ₂ : Z₂.IsUnipotentUpperTriangular) :
    (borderUpper 1 u₀ Z₂).IsUnipotentUpperTriangular := by
  rw [Matrix.isUnipotentUpperTriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero j)) (fun a hja ↦ ?_) i hji
    refine Fin.cases (fun _ ↦ rfl) (fun b hba ↦ ?_) j hja
    exact hZ₂.apply_of_lt (Fin.succ_lt_succ_iff.mp hba)
  · refine Fin.cases rfl (fun a ↦ hZ₂.apply_diag a) i

private def borderUpperSL {n : ℕ} (u₀ : Fin n → ℤ) (γ : SL(n, ℤ)) : SL(n + 1, ℤ) :=
  ⟨borderUpper 1 u₀ γ.1, by rw [borderUpper_det, γ.2, one_mul]⟩

private lemma slIntToReal_borderUpperSL {n : ℕ} (u₀ : Fin n → ℤ) (γ : SL(n, ℤ)) :
    (slIntToReal (n + 1) (borderUpperSL u₀ γ)).1 =
      borderUpper 1 (fun j ↦ (u₀ j : ℝ)) (slIntToReal n γ).1 := by
  ext r c
  rw [coe_slIntToReal_apply]
  change Int.cast (borderUpper 1 u₀ γ.1 r c) = _
  refine Fin.cases ?_ (fun a ↦ ?_) r
  · refine Fin.cases (by simp [borderUpper]) (fun b ↦ by simp [borderUpper]) c
  · refine Fin.cases (by simp [borderUpper]) (fun b ↦ rfl) c

private def blockDiagTwo {n : ℕ} (x y z w : ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then x else if j.val = 1 then y else 0)
    else if i.val = 1 then (if j.val = 0 then z else if j.val = 1 then w else 0)
    else if i.val = j.val then 1 else 0

private lemma blockDiagTwo_det {n : ℕ} (x y z w : ℤ) :
    (blockDiagTwo (n := n) x y z w).det = x * w - y * z := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ k : Fin n, (-1) ^ (k.succ.succ : ℕ) *
      blockDiagTwo (n := n) x y z w 0 k.succ.succ *
      ((blockDiagTwo (n := n) x y z w).submatrix Fin.succ k.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [blockDiagTwo]
  have hsub0 : (blockDiagTwo (n := n) x y z w).submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
      Matrix.diagonal (Fin.cons w (fun _ : Fin n ↦ (1 : ℤ))) := by
    ext r c
    refine Fin.cases ?_ (fun a ↦ ?_) r
    · refine Fin.cases (by simp [blockDiagTwo])
        (fun b ↦ by simp [blockDiagTwo, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero b).symm]) c
    · refine Fin.cases (by simp [blockDiagTwo]) (fun b ↦ ?_) c
      by_cases hab : a = b
      · subst hab
        simp [blockDiagTwo]
      · simp [blockDiagTwo, hab, show a.val ≠ b.val from fun h ↦ hab (Fin.ext h)]
  have hsub1 : (blockDiagTwo (n := n) x y z w).submatrix Fin.succ
      ((0 : Fin (n + 1)).succ.succAbove) =
      Matrix.diagonal (Fin.cons z (fun _ : Fin n ↦ (1 : ℤ))) := by
    ext r c
    refine Fin.cases ?_ (fun a ↦ ?_) r
    · refine Fin.cases (by simp [blockDiagTwo]) (fun b ↦ by
        simp [blockDiagTwo, Fin.succAbove, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero b).symm]) c
    · refine Fin.cases (by simp [blockDiagTwo]) (fun b ↦ ?_) c
      by_cases hab : a = b
      · subst hab
        simp [blockDiagTwo, Fin.succAbove]
      · simp [blockDiagTwo, Fin.succAbove, hab, show a.val ≠ b.val from fun h ↦ hab (Fin.ext h)]
  rw [htail, add_zero, hsub0, hsub1, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [blockDiagTwo]
  ring

/-- **Bézout row reduction in `SL(n + 1, ℤ)`**: for every integer vector `v : Fin (n + 1) → ℤ`,
there exist `M : SL(n + 1, ℤ)` and `g : ℤ` such that `M.1.mulVec v = Pi.single 0 g`. -/
theorem exists_slInt_mulVec_eq_single_zero (n : ℕ) (v : Fin (n + 1) → ℤ) :
    ∃ (M : SL(n + 1, ℤ)) (g : ℤ), M.1.mulVec v = Pi.single 0 g := by
  induction n with
  | zero =>
    refine ⟨1, v 0, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    simp
  | succ n ih =>
    obtain ⟨M₀, b, hb⟩ := ih (fun i : Fin (n + 1) ↦ v i.succ)
    let M₁ : SL(n + 2, ℤ) := borderUpperSL 0 M₀
    let a : ℤ := v 0
    let wv : Fin (n + 2) → ℤ := Fin.cons a (Pi.single 0 b)
    have hM₁v : M₁.1.mulVec v = wv := by
      ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [M₁, wv, borderUpperSL, borderUpper, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, a]
      · simpa [M₁, wv, borderUpperSL, borderUpper, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          using congrFun hb k
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨M₁, 0, ?_⟩
      rw [hM₁v]
      ext i
      exact Fin.cases (by simp [wv, hab.1]) (fun k ↦ by simp [wv, hab.2]) i
    · let d : ℕ := Int.gcd a b
      have hd_int_ne : (d : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr fun hd0 ↦ hab (Int.gcd_eq_zero_iff.mp hd0)
      let p : ℤ := a / (d : ℤ)
      let q : ℤ := b / (d : ℤ)
      have hp : p * (d : ℤ) = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
      have hq : q * (d : ℤ) = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
      let x : ℤ := Int.gcdA a b
      let y : ℤ := Int.gcdB a b
      have hbez : (d : ℤ) = a * x + b * y := Int.gcd_eq_gcd_ab a b
      have hdet1 : x * p - y * (-q) = 1 := by
        apply mul_right_cancel₀ hd_int_ne
        calc
          (x * p - y * (-q)) * (d : ℤ) = (p * d) * x + (q * d) * y := by ring
          _ = a * x + b * y := by rw [hp, hq]
          _ = 1 * (d : ℤ) := by rw [← hbez, one_mul]
      let B : SL(n + 2, ℤ) :=
        ⟨blockDiagTwo (n := n) x y (-q) p, by rw [blockDiagTwo_det, hdet1]⟩
      refine ⟨B * M₁, (d : ℤ), ?_⟩
      have hmul : (B * M₁).1.mulVec v = B.1.mulVec (M₁.1.mulVec v) := by
        simp [Matrix.mulVec_mulVec]
      rw [hmul, hM₁v]
      have hwv_ss : ∀ k : Fin n, wv k.succ.succ = 0 := fun k ↦ by simp [wv]
      ext i
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have htail0 : ∑ k : Fin n, B.1 0 k.succ.succ * wv k.succ.succ = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hwv_ss k, mul_zero]
        rw [htail0, add_zero]
        simp only [B, blockDiagTwo, Matrix.of_apply, Fin.val_zero, Fin.val_succ, ↓reduceIte,
          Nat.succ_ne_zero, zero_add, wv, Fin.cons_zero, Fin.cons_succ, Pi.single_eq_same]
        linarith
      · refine Fin.cases ?_ (fun s ↦ ?_) r
        · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have htail1 : ∑ k : Fin n, B.1 (0 : Fin (n + 1)).succ k.succ.succ * wv k.succ.succ = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hwv_ss k, mul_zero]
          rw [htail1, add_zero]
          simp only [B, blockDiagTwo, Matrix.of_apply, Fin.val_zero, Fin.val_succ, zero_add,
            Nat.one_ne_zero, ↓reduceIte, wv, Fin.cons_zero, Fin.cons_succ, Pi.single_eq_same,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          calc
            -q * a + p * b = -q * (p * (d : ℤ)) + p * (q * (d : ℤ)) := by rw [hp, hq]
            _ = 0 := by ring
        · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have htail_s : ∑ k : Fin n, B.1 s.succ.succ k.succ.succ * wv k.succ.succ = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hwv_ss k, mul_zero]
          rw [htail_s, add_zero]
          simp [B, blockDiagTwo]

private def eVec {m : ℕ} (j : Fin m) : Fin m → ℤ :=
  fun k ↦ if k = j then 1 else 0

private lemma eVec_ne_zero {m : ℕ} (j : Fin m) : eVec j ≠ 0 := by
  intro h
  have hj : eVec j j = 0 := congrFun h j
  simp [eVec] at hj

private noncomputable def latNorm {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℤ) : ℝ :=
  ‖WithLp.toLp 2 (Q.mulVec (fun i ↦ (v i : ℝ)))‖

private lemma latNorm_nonneg {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℤ) :
    0 ≤ latNorm Q v :=
  norm_nonneg _

private lemma latNorm_sq {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℤ) :
    latNorm Q v ^ 2 = ∑ i : Fin m, (Q.mulVec (fun j ↦ (v j : ℝ)) i) ^ 2 := by
  rw [latNorm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma abs_mulVec_le_latNorm {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℤ)
    (k : Fin m) :
    |Q.mulVec (fun j ↦ (v j : ℝ)) k| ≤ latNorm Q v := by
  have hsq : |Q.mulVec (fun j ↦ (v j : ℝ)) k| ^ 2 ≤ latNorm Q v ^ 2 := by
    rw [sq_abs, latNorm_sq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  nlinarith [latNorm_nonneg Q v, abs_nonneg (Q.mulVec (fun j ↦ (v j : ℝ)) k)]

private lemma exists_min_latNorm {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ : IsUnit Q.det) :
    ∃ v₀ : Fin (n + 1) → ℤ, v₀ ≠ 0 ∧
      ∀ v : Fin (n + 1) → ℤ, v ≠ 0 → latNorm Q v₀ ≤ latNorm Q v := by
  classical
  let e₀ : Fin (n + 1) → ℤ := eVec 0
  let B₀ : ℝ := latNorm Q e₀
  let C : ℝ := (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), |Q⁻¹ i k|) * B₀
  let N : ℕ := Nat.ceil C
  let box : Finset (Fin (n + 1) → ℤ) :=
    Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
  let S : Finset (Fin (n + 1) → ℤ) := box.filter (fun v ↦ v ≠ 0)
  have hmem_box : ∀ v : Fin (n + 1) → ℤ, latNorm Q v ≤ B₀ → v ∈ box := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    have hvi : (v i : ℝ) = (Q⁻¹.mulVec (Q.mulVec (fun j ↦ (v j : ℝ)))) i := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
    have habs_vi : |(v i : ℝ)| ≤ C := by
      rw [hvi, Matrix.mulVec, dotProduct]
      calc
        |∑ k : Fin (n + 1), Q⁻¹ i k * Q.mulVec (fun j ↦ (v j : ℝ)) k| ≤
            ∑ k : Fin (n + 1), |Q⁻¹ i k| * |Q.mulVec (fun j ↦ (v j : ℝ)) k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
        _ ≤ ∑ k : Fin (n + 1), |Q⁻¹ i k| * B₀ :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left ((abs_mulVec_le_latNorm Q v k).trans hv) (abs_nonneg _)
        _ = (∑ k : Fin (n + 1), |Q⁻¹ i k|) * B₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ C :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (Q⁻¹ r k))
              (Finset.mem_univ i))
            (latNorm_nonneg Q e₀)
    have habs_N : |(v i : ℝ)| ≤ ((N : ℤ) : ℝ) := by simpa using habs_vi.trans (Nat.le_ceil C)
    obtain ⟨hl, hr⟩ := abs_le.mp habs_N
    exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp (by simpa using hl), Int.cast_le.mp hr⟩
  have he₀_mem : e₀ ∈ S := Finset.mem_filter.mpr ⟨hmem_box e₀ le_rfl, eVec_ne_zero 0⟩
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := Finset.exists_min_image S (latNorm Q) ⟨e₀, he₀_mem⟩
  refine ⟨v₀, (Finset.mem_filter.mp hv₀S).2, fun v hv ↦ ?_⟩
  by_cases hle : latNorm Q v ≤ B₀
  · exact hv₀_min v (Finset.mem_filter.mpr ⟨hmem_box v hle, hv⟩)
  · exact (hv₀_min e₀ he₀_mem).trans (le_of_not_ge hle)

private lemma latNorm_mul_slInt {m : ℕ} (g : SL(m, ℝ)) (γ : SL(m, ℤ)) (v : Fin m → ℤ) :
    latNorm (g * slIntToReal m γ).1 v = latNorm g.1 (γ.1.mulVec v) := by
  have hvec : (fun i ↦ ((γ.1.mulVec v) i : ℝ)) =
      (slIntToReal m γ).1.mulVec (fun i ↦ (v i : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  change ‖WithLp.toLp 2 ((g.1 * (slIntToReal m γ).1).mulVec (fun i ↦ (v i : ℝ)))‖ = _
  rw [← Matrix.mulVec_mulVec, ← hvec]
  rfl

private lemma mulVec_slInt_ne_zero {m : ℕ} (γ : SL(m, ℤ)) {v : Fin m → ℤ} (hv : v ≠ 0) :
    γ.1.mulVec v ≠ 0 := by
  intro h0
  apply hv
  have hinv : γ⁻¹.1 * γ.1 = 1 := by
    change (γ⁻¹ * γ).1 = 1
    rw [inv_mul_cancel]
    rfl
  calc
    v = (1 : Matrix (Fin m) (Fin m) ℤ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (γ⁻¹.1 * γ.1).mulVec v := by rw [hinv]
    _ = γ⁻¹.1.mulVec (γ.1.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

private lemma exists_slInt_min_col_zero {n : ℕ} (g : SL(n + 1, ℝ)) :
    ∃ γ₁ : SL(n + 1, ℤ), ∀ v : Fin (n + 1) → ℤ, v ≠ 0 →
      latNorm (g * slIntToReal (n + 1) γ₁).1 (eVec 0) ≤
        latNorm (g * slIntToReal (n + 1) γ₁).1 v := by
  have hunit : IsUnit g.1.det := by
    rw [g.2]
    exact isUnit_one
  obtain ⟨v₀, hv₀_ne, hv₀_min⟩ := exists_min_latNorm g.1 hunit
  obtain ⟨M, k, hk⟩ := exists_slInt_mulVec_eq_single_zero n v₀
  let γ₁ : SL(n + 1, ℤ) := M⁻¹
  have hv₀_eq : v₀ = k • (γ₁.1.mulVec (eVec 0)) := by
    have hinv : γ₁.1 * M.1 = 1 := by
      change (M⁻¹ * M).1 = 1
      rw [inv_mul_cancel]
      rfl
    have hsingle : (Pi.single 0 k : Fin (n + 1) → ℤ) = k • eVec 0 := by
      ext j
      by_cases hj : j = 0
      · subst hj
        simp [eVec]
      · simp [eVec, hj]
    calc
      v₀ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec v₀ := (Matrix.one_mulVec v₀).symm
      _ = (γ₁.1 * M.1).mulVec v₀ := by rw [hinv]
      _ = γ₁.1.mulVec (M.1.mulVec v₀) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = k • (γ₁.1.mulVec (eVec 0)) := by rw [hk, hsingle, Matrix.mulVec_smul]
  have hk_ne : k ≠ 0 := fun hk0 ↦ hv₀_ne (by simpa [hk0] using hv₀_eq)
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
  have hcol_le : latNorm g.1 (γ₁.1.mulVec (eVec 0)) ≤ latNorm g.1 v₀ := by
    have hcast : (fun i ↦ (v₀ i : ℝ)) =
        (k : ℝ) • (fun i ↦ ((γ₁.1.mulVec (eVec 0)) i : ℝ)) := by
      ext i
      rw [hv₀_eq, Pi.smul_apply]
      simp
    have hnorm_eq : latNorm g.1 v₀ = |(k : ℝ)| * latNorm g.1 (γ₁.1.mulVec (eVec 0)) := by
      simp only [latNorm, hcast, Matrix.mulVec_smul]
      have hlp : WithLp.toLp 2 ((k : ℝ) • g.1.mulVec (fun i ↦ ((γ₁.1.mulVec (eVec 0)) i : ℝ))) =
          (k : ℝ) • WithLp.toLp 2 (g.1.mulVec (fun i ↦ ((γ₁.1.mulVec (eVec 0)) i : ℝ))) := rfl
      rw [hlp, norm_smul, Real.norm_eq_abs]
    rw [hnorm_eq]
    calc
      latNorm g.1 (γ₁.1.mulVec (eVec 0)) = 1 * latNorm g.1 (γ₁.1.mulVec (eVec 0)) :=
        (one_mul _).symm
      _ ≤ |(k : ℝ)| * latNorm g.1 (γ₁.1.mulVec (eVec 0)) :=
        mul_le_mul_of_nonneg_right hk_abs (latNorm_nonneg _ _)
  refine ⟨γ₁, fun v hv ↦ ?_⟩
  rw [latNorm_mul_slInt, latNorm_mul_slInt]
  exact hcol_le.trans (hv₀_min (γ₁.1.mulVec v) (mulVec_slInt_ne_zero γ₁ hv))

private lemma col_sq_sum_of_isIwasawaDecomposition {m : ℕ}
    {Q R : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (h : Matrix.IsIwasawaDecomposition Q R d Z) (j : Fin m) :
    ∑ r : Fin m, (Q r j) ^ 2 = ∑ i : Fin m, (d i * Z i j) ^ 2 := by
  have hR_orth : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp h.orthogonal_mem
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d * Z
  have hB_apply : ∀ r c : Fin m, B r c = d r * Z r c := fun r c ↦ Matrix.diagonal_mul d Z r c
  have hQtQ : (Qᵀ * Q) j j = (Bᵀ * B) j j := by
    have hQeq : Q = R * B := by simpa [B, Matrix.mul_assoc] using h.eq_mul
    calc
      (Qᵀ * Q) j j = ((R * B)ᵀ * (R * B)) j j := by rw [hQeq]
      _ = (Bᵀ * (Rᵀ * R) * B) j j := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Bᵀ * B) j j := by rw [hR_orth, Matrix.mul_one]
  calc
    ∑ r : Fin m, (Q r j) ^ 2 = (Qᵀ * Q) j j := by simp [Matrix.mul_apply, sq]
    _ = (Bᵀ * B) j j := hQtQ
    _ = ∑ i : Fin m, B i j * B i j := by simp [Matrix.mul_apply]
    _ = ∑ i : Fin m, (d i * Z i j) ^ 2 := by simp [hB_apply, sq]

private lemma latNorm_eVec_sq {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    latNorm Q (eVec j) ^ 2 = ∑ r : Fin m, (Q r j) ^ 2 := by
  rw [latNorm_sq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcol : Q.mulVec (fun k ↦ (eVec j k : ℝ)) r = Q r j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [eVec]
    · intro k _ hkj
      simp [eVec, hkj]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  rw [hcol]

private lemma diag_zero_sq_of_isIwasawaDecomposition {n : ℕ}
    {Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {d : Fin (n + 1) → ℝ}
    {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Matrix.IsIwasawaDecomposition Q R d Z) :
    (d 0) ^ 2 = ∑ r : Fin (n + 1), (Q r 0) ^ 2 := by
  rw [col_sq_sum_of_isIwasawaDecomposition h 0, Fin.sum_univ_succ]
  have htail : ∑ i : Fin n, (d i.succ * Z i.succ 0) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h.unipotent.apply_of_lt (Fin.succ_pos i), mul_zero, zero_pow two_ne_zero]
  rw [htail, add_zero, h.unipotent.apply_diag 0, mul_one]

private lemma latNorm_eVec_zero_of_isIwasawaDecomposition {n : ℕ}
    {Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {d : Fin (n + 1) → ℝ}
    {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Matrix.IsIwasawaDecomposition Q R d Z) :
    latNorm Q (eVec 0) = d 0 := by
  have hsq : latNorm Q (eVec 0) ^ 2 = (d 0) ^ 2 := by
    rw [latNorm_eVec_sq, diag_zero_sq_of_isIwasawaDecomposition h]
  nlinarith [h.diag_pos 0, latNorm_nonneg Q (eVec 0)]

private lemma diagonal_cons_eq_borderUpper {n : ℕ} (a₀ : ℝ) (v : Fin n → ℝ) :
    Matrix.diagonal (Fin.cons a₀ v) = borderUpper a₀ 0 (Matrix.diagonal v) := by
  ext r c
  refine Fin.cases ?_ (fun a ↦ ?_) r
  · refine Fin.cases rfl (fun b ↦ ?_) c
    rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero b).symm]
    rfl
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero a)]
      rfl
    · simp [borderUpper, Matrix.diagonal_apply]

private lemma diagonal_mul_unipotent_eq_borderUpper {n : ℕ} (d₁ : Fin (n + 1) → ℝ)
    {Z₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hZ₁ : Z₁.IsUnipotentUpperTriangular) :
    Matrix.diagonal d₁ * Z₁ =
      borderUpper (d₁ 0) (fun x ↦ d₁ 0 * Z₁ 0 x.succ)
        (Matrix.diagonal (fun i : Fin n ↦ d₁ i.succ) * Z₁.submatrix Fin.succ Fin.succ) := by
  ext r c
  refine Fin.cases ?_ (fun a ↦ ?_) r
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · simp [Matrix.diagonal_mul, hZ₁.apply_diag 0, borderUpper]
    · simp [Matrix.diagonal_mul, borderUpper]
  · refine Fin.cases ?_ (fun b ↦ ?_) c
    · rw [Matrix.diagonal_mul, hZ₁.apply_of_lt (Fin.succ_pos a), mul_zero]
      rfl
    · simp [Matrix.diagonal_mul, borderUpper]

private lemma border_iwasawa_step {n : ℕ} {d₁ : Fin (n + 1) → ℝ}
    {Z₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hZ₁ : Z₁.IsUnipotentUpperTriangular)
    {s : ℝ} (hs : s ≠ 0) {R₂ G₂ Z₂ : Matrix (Fin n) (Fin n) ℝ} {d₂ : Fin n → ℝ}
    (hsub : Matrix.diagonal (fun i : Fin n ↦ s * d₁ i.succ) *
        Z₁.submatrix Fin.succ Fin.succ * G₂ = R₂ * Matrix.diagonal d₂ * Z₂) :
    Matrix.diagonal d₁ * Z₁ * borderUpper 1 0 G₂ =
      borderUpper 1 0 R₂ *
        Matrix.diagonal (Fin.cons (d₁ 0) (fun i : Fin n ↦ s⁻¹ * d₂ i)) *
        borderUpper 1 (fun b ↦ ∑ x : Fin n, Z₁ 0 x.succ * G₂ x b) Z₂ := by
  rw [diagonal_mul_unipotent_eq_borderUpper d₁ hZ₁, diagonal_cons_eq_borderUpper]
  rw [borderUpper_mul, borderUpper_mul, borderUpper_mul]
  have htop : (fun j : Fin n ↦ d₁ 0 * (0 : Fin n → ℝ) j +
        ∑ k : Fin n, d₁ 0 * Z₁ 0 k.succ * G₂ k j) =
      fun j : Fin n ↦ (1 * d₁ 0) * (∑ x : Fin n, Z₁ 0 x.succ * G₂ x j) +
        ∑ k : Fin n, (1 * (0 : Fin n → ℝ) k +
          ∑ l : Fin n, (0 : Fin n → ℝ) l * Matrix.diagonal (fun i ↦ s⁻¹ * d₂ i) l k) *
          Z₂ k j := by
    ext j
    simp [Finset.mul_sum, mul_assoc]
  have hbot : Matrix.diagonal (fun i : Fin n ↦ d₁ i.succ) *
        Z₁.submatrix Fin.succ Fin.succ * G₂ =
      R₂ * Matrix.diagonal (fun i : Fin n ↦ s⁻¹ * d₂ i) * Z₂ := by
    have hl : Matrix.diagonal (fun i : Fin n ↦ d₁ i.succ) =
        s⁻¹ • Matrix.diagonal (fun i : Fin n ↦ s * d₁ i.succ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [inv_mul_cancel_left₀ hs]
      · simp [hij]
    have hr : Matrix.diagonal (fun i : Fin n ↦ s⁻¹ * d₂ i) = s⁻¹ • Matrix.diagonal d₂ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    calc
      Matrix.diagonal (fun i : Fin n ↦ d₁ i.succ) * Z₁.submatrix Fin.succ Fin.succ * G₂ =
          s⁻¹ • (Matrix.diagonal (fun i : Fin n ↦ s * d₁ i.succ) *
            Z₁.submatrix Fin.succ Fin.succ * G₂) := by
        simp [hl]
      _ = s⁻¹ • (R₂ * Matrix.diagonal d₂ * Z₂) := by rw [hsub]
      _ = R₂ * Matrix.diagonal (fun i : Fin n ↦ s⁻¹ * d₂ i) * Z₂ := by
        simp [hr]
  rw [htop, hbot]
  simp

/-- **Hermite–Borel reduction theorem** (Hermite 1850; Borel 1969, Theorem 1.4): for every
`n : ℕ`, every `t ≥ 2 / √3`, every `u ≥ 1 / 2`, and every `g : SL(n, ℝ)`, there exists
`γ : SL(n, ℤ)` such that `g * slIntToReal n γ ∈ classicalSiegelSet n t u`. -/
theorem exists_mul_slInt_mem_classicalSiegelSet (n : ℕ) {t u : ℝ}
    (ht : 2 / Real.sqrt 3 ≤ t) (hu : (1 / 2 : ℝ) ≤ u) (g : SL(n, ℝ)) :
    ∃ γ : SL(n, ℤ), g * slIntToReal n γ ∈ classicalSiegelSet n t u := by
  induction n with
  | zero => exact ⟨1, mem_classicalSiegelSet_zero t u _⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨1, mem_classicalSiegelSet_one t u _⟩
    · obtain ⟨γ₁, hmin₁⟩ := exists_slInt_min_col_zero g
      let g₁ : SL(n + 1, ℝ) := g * slIntToReal (n + 1) γ₁
      have hg₁_unit : IsUnit g₁.1.det := by
        rw [g₁.2]
        exact isUnit_one
      let R₁ := Matrix.iwasawaOrthogonal g₁.1
      let d₁ := Matrix.iwasawaDiag g₁.1
      let Z₁ := Matrix.iwasawaUnipotent g₁.1
      have hIwa₁ : Matrix.IsIwasawaDecomposition g₁.1 R₁ d₁ Z₁ :=
        Matrix.isIwasawaDecomposition_of_isUnit_det hg₁_unit
      have hd₁_tail_prod : ∏ i : Fin n, d₁ i.succ = (d₁ 0)⁻¹ := by
        have hp := hIwa₁.prod_diag_eq_one_of_det_eq_one g₁.2
        rw [Fin.prod_univ_succ] at hp
        exact eq_inv_of_mul_eq_one_right hp
      have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      let s : ℝ := (d₁ 0) ^ ((1 : ℝ) / (n : ℝ))
      have hs_pos : 0 < s := Real.rpow_pos_of_pos (hIwa₁.diag_pos 0) _
      have hs_pow : s ^ n = d₁ 0 := by
        calc
          s ^ n = ((d₁ 0) ^ ((1 : ℝ) / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast s n).symm
          _ = (d₁ 0) ^ (((1 : ℝ) / (n : ℝ)) * (n : ℝ)) :=
            (Real.rpow_mul (hIwa₁.diag_pos 0).le _ _).symm
          _ = (d₁ 0) ^ (1 : ℝ) := by rw [div_mul_cancel₀ 1 hn_real_ne]
          _ = d₁ 0 := Real.rpow_one (d₁ 0)
      let Z₁_sub : Matrix (Fin n) (Fin n) ℝ := Z₁.submatrix Fin.succ Fin.succ
      have hZ₁_sub_uni : Z₁_sub.IsUnipotentUpperTriangular :=
        hIwa₁.unipotent.submatrix Fin.strictMono_succ
      let A_sub : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.diagonal (fun i : Fin n ↦ s * d₁ i.succ) * Z₁_sub
      have hA_sub_det : A_sub.det = 1 := by
        rw [Matrix.det_mul, Matrix.det_diagonal, hZ₁_sub_uni.det_eq_one, mul_one]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hs_pow, hd₁_tail_prod, mul_inv_cancel₀ (hIwa₁.diag_pos 0).ne']
      obtain ⟨γ₂, R₂, d₂, Z₂, hIwa₂, hd₂_cone, hZ₂_box⟩ := ih ⟨A_sub, hA_sub_det⟩
      let γ₂' : SL(n + 1, ℤ) := borderUpperSL 0 γ₂
      let R' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := R₁ * borderUpper 1 0 R₂
      let d' : Fin (n + 1) → ℝ := Fin.cons (d₁ 0) (fun i : Fin n ↦ s⁻¹ * d₂ i)
      let u₀ : Fin n → ℝ := fun b ↦ ∑ x : Fin n, Z₁ 0 x.succ * (slIntToReal n γ₂).1 x b
      let c : Fin n → ℤ := fun j ↦ -round (u₀ j)
      let γ₃ : SL(n + 1, ℤ) := borderUpperSL c 1
      let γ_tot : SL(n + 1, ℤ) := γ₁ * γ₂' * γ₃
      let g₃ : SL(n + 1, ℝ) := g * slIntToReal (n + 1) γ_tot
      let u₁ : Fin n → ℝ := fun j ↦ (c j : ℝ) + u₀ j
      let Z'' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := borderUpper 1 u₁ Z₂
      have hZ''_uni : Z''.IsUnipotentUpperTriangular :=
        isUnipotentUpperTriangular_borderUpper u₁ hIwa₂.unipotent
      have hd'_pos : ∀ i : Fin (n + 1), 0 < d' i :=
        Fin.cases (hIwa₁.diag_pos 0) (fun a ↦ mul_pos (inv_pos.mpr hs_pos) (hd₂_cone.1 a))
      have hR'_orth : R' ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
        mul_mem hIwa₁.orthogonal_mem (borderUpper_mem_orthogonalGroup hIwa₂.orthogonal_mem)
      have hshear_mul : borderUpper 1 u₀ Z₂ * borderUpper 1 (fun j ↦ (c j : ℝ)) 1 = Z'' := by
        rw [borderUpper_mul]
        simp [Z'', u₁, Matrix.one_apply]
      have hg₃_mat : g₃.1 = R' * Matrix.diagonal d' * Z'' := by
        have hg₃_split : g₃.1 =
            g₁.1 * (slIntToReal (n + 1) γ₂').1 * (slIntToReal (n + 1) γ₃).1 := by
          have hm : g₃ = g₁ * slIntToReal (n + 1) γ₂' * slIntToReal (n + 1) γ₃ := by
            simp [g₃, g₁, γ_tot, map_mul, mul_assoc]
          rw [hm]
          rfl
        have hstep := border_iwasawa_step hIwa₁.unipotent hs_pos.ne' hIwa₂.eq_mul
        have h0_fun : (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
        have hγ₂'_coe : (slIntToReal (n + 1) γ₂').1 = borderUpper 1 0 (slIntToReal n γ₂).1 := by
          simpa [h0_fun] using slIntToReal_borderUpperSL 0 γ₂
        have hγ₃_coe : (slIntToReal (n + 1) γ₃).1 = borderUpper 1 (fun j ↦ (c j : ℝ)) 1 := by
          simpa using slIntToReal_borderUpperSL c 1
        calc
          g₃.1 = R₁ * (Matrix.diagonal d₁ * Z₁ * borderUpper 1 0 (slIntToReal n γ₂).1) *
              borderUpper 1 (fun j ↦ (c j : ℝ)) 1 := by
            rw [hg₃_split, hIwa₁.eq_mul, hγ₂'_coe, hγ₃_coe]
            simp only [Matrix.mul_assoc]
          _ = R' * Matrix.diagonal d' *
              (borderUpper 1 u₀ Z₂ * borderUpper 1 (fun j ↦ (c j : ℝ)) 1) := by
            rw [hstep]
            simp only [R', d', u₀, Matrix.mul_assoc]
          _ = R' * Matrix.diagonal d' * Z'' := by rw [hshear_mul]
      have hIwa₃ : Matrix.IsIwasawaDecomposition g₃.1 R' d' Z'' :=
        (Matrix.isIwasawaDecomposition_def _ _ _ _).mpr ⟨hR'_orth, hd'_pos, hZ''_uni, hg₃_mat⟩
      have hu₁_bound : ∀ b : Fin n, |u₁ b| ≤ 1 / 2 := by
        intro b
        have heq : u₁ b = u₀ b - (round (u₀ b) : ℝ) := by
          simp only [u₁, c, Int.cast_neg]
          ring
        rw [heq]
        exact abs_sub_round (u₀ b)
      have hZ''_box : Z'' ∈ boundedUnipotentMat (n + 1) u := by
        refine ⟨hZ''_uni, fun i j hij ↦ ?_⟩
        refine Fin.cases (fun h0j ↦ ?_) (fun a haj ↦ ?_) i hij
        · refine Fin.cases (fun h00 ↦ absurd h00 (lt_irrefl 0)) (fun b _ ↦ ?_) j h0j
          exact (hu₁_bound b).trans hu
        · refine Fin.cases (fun ha0 ↦ absurd ha0 (Fin.not_lt_zero _)) (fun b hab ↦ ?_) j haj
          exact hZ₂_box.2 a b (Fin.succ_lt_succ_iff.mp hab)
      have hd'_cone : d' ∈ siegelDiagCone (n + 1) t := by
        refine ⟨hd'_pos, hIwa₃.prod_diag_eq_one_of_det_eq_one g₃.2, fun i hi ↦ ?_⟩
        refine Fin.cases (fun h01 ↦ ?_) (fun a ha ↦ ?_) i hi
        · let b₀ : Fin n := ⟨0, hn_pos⟩
          have hidx_eq : (⟨(0 : Fin (n + 1)).val + 1, h01⟩ : Fin (n + 1)) = b₀.succ :=
            Fin.ext rfl
          rw [hidx_eq]
          have hg₃_g₁ : g₃ = g₁ * slIntToReal (n + 1) (γ₂' * γ₃) := by
            simp [g₃, g₁, γ_tot, map_mul, mul_assoc]
          have hd0_le_col1 : d' 0 ≤ latNorm g₃.1 (eVec b₀.succ) := by
            have hd0_eq : d' 0 = latNorm (g * slIntToReal (n + 1) γ₁).1 (eVec 0) :=
              (latNorm_eVec_zero_of_isIwasawaDecomposition hIwa₁).symm
            have hlat : latNorm g₃.1 (eVec b₀.succ) =
                latNorm (g * slIntToReal (n + 1) γ₁).1 ((γ₂' * γ₃).1.mulVec (eVec b₀.succ)) := by
              rw [hg₃_g₁, latNorm_mul_slInt]
            rw [hd0_eq, hlat]
            exact hmin₁ _ (mulVec_slInt_ne_zero (γ₂' * γ₃) (eVec_ne_zero b₀.succ))
          have hcol1_sq : latNorm g₃.1 (eVec b₀.succ) ^ 2 =
              (d' 0 * u₁ b₀) ^ 2 + (d' b₀.succ) ^ 2 := by
            rw [latNorm_eVec_sq, col_sq_sum_of_isIwasawaDecomposition hIwa₃ b₀.succ]
            rw [Fin.sum_univ_succ]
            have htail : ∑ k : Fin n, (d' k.succ * Z'' k.succ b₀.succ) ^ 2 =
                (d' b₀.succ) ^ 2 := by
              rw [Finset.sum_eq_single b₀]
              · rw [hZ''_uni.apply_diag b₀.succ, mul_one]
              · intro k _ hkb₀
                have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hkb₀ (Fin.ext h0)
                have hlt : b₀.succ < k.succ := by
                  change 1 < k.val + 1
                  omega
                rw [hZ''_uni.apply_of_lt hlt, mul_zero, zero_pow two_ne_zero]
              · exact fun hb₀ ↦ absurd (Finset.mem_univ b₀) hb₀
            rw [htail]
            rfl
          have hd0_sq_le : (d' 0) ^ 2 ≤ latNorm g₃.1 (eVec b₀.succ) ^ 2 := by
            nlinarith [(hd'_pos 0).le, latNorm_nonneg g₃.1 (eVec b₀.succ)]
          have hZ_sq_le : (u₁ b₀) ^ 2 ≤ 1 / 4 := by
            obtain ⟨hl, hr⟩ := abs_le.mp (hu₁_bound b₀)
            nlinarith
          have hthree_fourths : (3 / 4 : ℝ) * (d' 0) ^ 2 ≤ (d' b₀.succ) ^ 2 := by
            have hmul_le := mul_le_mul_of_nonneg_left hZ_sq_le (sq_nonneg (d' 0))
            nlinarith [hd0_sq_le, hcol1_sq]
          have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          have hsq_target : (d' 0) ^ 2 ≤ ((2 / Real.sqrt 3) * d' b₀.succ) ^ 2 := by
            have hrhs : ((2 / Real.sqrt 3) * d' b₀.succ) ^ 2 = (4 / 3 : ℝ) * (d' b₀.succ) ^ 2 := by
              calc
                ((2 / Real.sqrt 3) * d' b₀.succ) ^ 2 =
                    (4 / (Real.sqrt 3 ^ 2)) * (d' b₀.succ) ^ 2 := by ring
                _ = (4 / 3 : ℝ) * (d' b₀.succ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
            rw [hrhs]
            linarith
          have hd0_le_hermite : d' 0 ≤ (2 / Real.sqrt 3) * d' b₀.succ := by
            have hrhs_pos := mul_pos (div_pos zero_lt_two hsqrt3_pos) (hd'_pos b₀.succ)
            nlinarith [hd'_pos 0]
          exact hd0_le_hermite.trans (mul_le_mul_of_nonneg_right ht (hd'_pos b₀.succ).le)
        · have ha_lt : a.val + 1 < n := by
            change a.val + 1 + 1 < n + 1 at ha
            omega
          have hidx_eq : (⟨a.succ.val + 1, ha⟩ : Fin (n + 1)) =
              (⟨a.val + 1, ha_lt⟩ : Fin n).succ := Fin.ext rfl
          rw [hidx_eq]
          simp only [d', Fin.cons_succ]
          calc
            s⁻¹ * d₂ a ≤ s⁻¹ * (t * d₂ ⟨a.val + 1, ha_lt⟩) :=
              mul_le_mul_of_nonneg_left (hd₂_cone.2.2 a ha_lt) (inv_nonneg.mpr hs_pos.le)
            _ = t * (s⁻¹ * d₂ ⟨a.val + 1, ha_lt⟩) := by ring
      exact ⟨γ_tot, R', d', Z'', hIwa₃, hd'_cone, hZ''_box⟩

end HermiteBorelReduction

/-! ### 3. Hexagonal sharpness counterexample at `n = 2` and explicit reduction witness -/

section SharpnessAndWitness

private lemma matrix_fin_two_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma mem_boundedUnipotentMat_fin_two {c u : ℝ} (hc : |c| ≤ u) :
    Matrix.of ![![1, c], ![0, (1 : ℝ)]] ∈ boundedUnipotentMat 2 u := by
  refine ⟨(Matrix.isUnipotentUpperTriangular_def _).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩,
      fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact absurd hji (Fin.not_lt_zero j)
    · fin_cases j
      · rfl
      · exact absurd hji (lt_irrefl _)
  · fin_cases i
    · rfl
    · rfl
  · fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simpa using hc
    · fin_cases j
      · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 2) < 1))
      · exact absurd hij (lt_irrefl _)

private lemma hexScale_pos : 0 < Real.sqrt (2 / Real.sqrt 3) :=
  Real.sqrt_pos.mpr (div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num)))

private lemma hexScale_sq : Real.sqrt (2 / Real.sqrt 3) ^ 2 = 2 / Real.sqrt 3 :=
  Real.sq_sqrt (div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))).le

private lemma hexScale_inv_sq :
    (Real.sqrt (2 / Real.sqrt 3))⁻¹ ^ 2 = (3 / 4 : ℝ) * Real.sqrt (2 / Real.sqrt 3) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [inv_pow, hexScale_sq]
  field_simp [h3_ne]
  linarith

/-- The hexagonal lattice matrix in `SL(2, ℝ)` realizing the extremal root ratio `d_0 / d_1 =
2 / √3` and unipotent coordinate `1 / 2`:
`![![√(2 / √3), (1 / 2) * √(2 / √3)], ![0, (√(2 / √3))⁻¹]]`. -/
noncomputable def hexagonalSiegelCounterexample : SL(2, ℝ) :=
  ⟨Matrix.of
    ![![Real.sqrt (2 / Real.sqrt 3), (1 / 2 : ℝ) * Real.sqrt (2 / Real.sqrt 3)],
      ![0, (Real.sqrt (2 / Real.sqrt 3))⁻¹]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact mul_inv_cancel₀ hexScale_pos.ne'⟩

/-- The hexagonal lattice matrix `hexagonalSiegelCounterexample` lies in the critical Siegel set
`classicalSiegelSet 2 (2 / √3) (1 / 2)`. -/
theorem hexagonalSiegelCounterexample_mem_classicalSiegelSet :
    hexagonalSiegelCounterexample ∈ classicalSiegelSet 2 (2 / Real.sqrt 3) (1 / 2) := by
  let a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  let d : Fin 2 → ℝ := ![a, a⁻¹]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, (1 / 2 : ℝ)], ![0, 1]]
  have hZ_box : Z ∈ boundedUnipotentMat 2 (1 / 2) :=
    mem_boundedUnipotentMat_fin_two (by norm_num)
  have hd_pos : ∀ i : Fin 2, 0 < d i := by
    intro i
    fin_cases i
    · exact hexScale_pos
    · exact inv_pos.mpr hexScale_pos
  have hIwa : Matrix.IsIwasawaDecomposition hexagonalSiegelCounterexample.1 1 d Z := by
    rw [Matrix.isIwasawaDecomposition_def]
    refine ⟨one_mem _, hd_pos, hZ_box.1, matrix_fin_two_ext ?_ ?_ ?_ ?_⟩
    · simp [hexagonalSiegelCounterexample, a, d, Z, Matrix.diagonal_mul]
    · simp [hexagonalSiegelCounterexample, a, d, Z, Matrix.diagonal_mul]
      ring
    · simp [hexagonalSiegelCounterexample, a, d, Z, Matrix.diagonal_mul]
    · simp [hexagonalSiegelCounterexample, a, d, Z, Matrix.diagonal_mul]
  have hd_cone : d ∈ siegelDiagCone 2 (2 / Real.sqrt 3) := by
    refine ⟨hd_pos, ?_, fun i hi ↦ ?_⟩
    · rw [Fin.prod_univ_two]
      exact mul_inv_cancel₀ hexScale_pos.ne'
    · have hi0 : i = 0 := by
        apply Fin.ext
        omega
      subst hi0
      have hidx : (⟨(0 : Fin 2).val + 1, hi⟩ : Fin 2) = 1 := rfl
      rw [hidx]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha_sq : a ^ 2 = 2 / Real.sqrt 3 := hexScale_sq
      rw [← ha_sq, sq, mul_assoc, mul_inv_cancel₀ hexScale_pos.ne', mul_one]
  exact ⟨1, d, Z, hIwa, hd_cone, hZ_box⟩

private lemma one_le_hex_quad_int {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    (1 : ℤ) ≤ x ^ 2 + x * y + y ^ 2 := by
  have hfour : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
  by_cases hy : y = 0
  · subst hy
    rcases hxy with hx | hy0
    · have hx2 : (1 : ℤ) ≤ |x| := Int.one_le_abs hx
      have habs : 1 ≤ |x| ^ 2 := by nlinarith
      rw [sq_abs] at habs
      linarith
    · exact absurd rfl hy0
  · have habs1 : (1 : ℤ) ≤ |y| := Int.one_le_abs hy
    have habs2 : 1 ≤ |y| ^ 2 := by nlinarith
    rw [sq_abs] at habs2
    have hpos4 : 0 < 4 * (x ^ 2 + x * y + y ^ 2) := by
      rw [hfour]
      nlinarith [sq_nonneg (2 * x + y)]
    omega

/-- **Sharpness of the Hermite constant `2 / √3` at `n = 2`**: for every `t < 2 / √3`, every
`u : ℝ`, and every `γ : SL(2, ℤ)`, the right translate `hexagonalSiegelCounterexample * γ` does
not belong to `classicalSiegelSet 2 t u`. -/
theorem hexagonalSiegelCounterexample_mul_notMem_classicalSiegelSet (t : ℝ)
    (ht : t < 2 / Real.sqrt 3) (u : ℝ) (γ : SL(2, ℤ)) :
    hexagonalSiegelCounterexample * slIntToReal 2 γ ∉ classicalSiegelSet 2 t u := by
  rintro ⟨R, d, Z, hIwa, hd_cone, _⟩
  let a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  let x : ℤ := γ.1 0 0
  let y : ℤ := γ.1 1 0
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0
    push Not at h0
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    change x * γ.1 1 1 - γ.1 0 1 * y = 1 at hdet
    rw [h0.1, h0.2, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hquad_real : (1 : ℝ) ≤ (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 := by
    exact_mod_cast one_le_hex_quad_int hxy_ne
  have hcol_sq : (d 0) ^ 2 = a ^ 2 * ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2) := by
    rw [diag_zero_sq_of_isIwasawaDecomposition hIwa, Fin.sum_univ_two]
    have h00 : (hexagonalSiegelCounterexample * slIntToReal 2 γ).1 0 0 =
        a * ((x : ℝ) + (1 / 2 : ℝ) * (y : ℝ)) := by
      change (hexagonalSiegelCounterexample.1 * (slIntToReal 2 γ).1) 0 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, coe_slIntToReal_apply, coe_slIntToReal_apply]
      simp only [hexagonalSiegelCounterexample, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, a, x, y]
      ring
    have h10 : (hexagonalSiegelCounterexample * slIntToReal 2 γ).1 1 0 = a⁻¹ * (y : ℝ) := by
      change (hexagonalSiegelCounterexample.1 * (slIntToReal 2 γ).1) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, coe_slIntToReal_apply, coe_slIntToReal_apply]
      simp only [hexagonalSiegelCounterexample, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, a, y]
      ring
    rw [h00, h10]
    calc
      (a * ((x : ℝ) + (1 / 2 : ℝ) * (y : ℝ))) ^ 2 + (a⁻¹ * (y : ℝ)) ^ 2 =
          a ^ 2 * ((x : ℝ) + (1 / 2 : ℝ) * (y : ℝ)) ^ 2 + a⁻¹ ^ 2 * (y : ℝ) ^ 2 := by ring
      _ = a ^ 2 * ((x : ℝ) + (1 / 2 : ℝ) * (y : ℝ)) ^ 2 +
            (3 / 4 : ℝ) * a ^ 2 * (y : ℝ) ^ 2 := by
        dsimp only [a]
        rw [hexScale_inv_sq]
      _ = a ^ 2 * ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2) := by ring
  have hd0_sq_ge : 2 / Real.sqrt 3 ≤ (d 0) ^ 2 := by
    rw [hcol_sq]
    dsimp only [a]
    rw [hexScale_sq]
    have hpos : 0 < 2 / Real.sqrt 3 := div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))
    nlinarith
  have hd_prod : d 0 * d 1 = 1 := by
    have hp := hd_cone.2.1
    rwa [Fin.prod_univ_two] at hp
  have hd1_pos : 0 < d 1 := hd_cone.1 1
  have hd0_ge : (2 / Real.sqrt 3) * d 1 ≤ d 0 := by
    have hmul := mul_le_mul_of_nonneg_right hd0_sq_ge hd1_pos.le
    have hsimp : (d 0) ^ 2 * d 1 = d 0 := by
      calc
        (d 0) ^ 2 * d 1 = d 0 * (d 0 * d 1) := by ring
        _ = d 0 := by rw [hd_prod, mul_one]
    rwa [hsimp] at hmul
  have ht_ge : 2 / Real.sqrt 3 ≤ t :=
    le_of_mul_le_mul_right (hd0_ge.trans (hd_cone.2.2 0 (by decide))) hd1_pos
  linarith

/-- For `t < 2 / √3`, `classicalSiegelSet 2 t u` fails to meet every `SL(2, ℤ)`-orbit in
`SL(2, ℝ)`. -/
theorem not_forall_exists_mul_slInt_mem_classicalSiegelSet_of_lt (t : ℝ)
    (ht : t < 2 / Real.sqrt 3) (u : ℝ) :
    ¬ ∀ g : SL(2, ℝ), ∃ γ : SL(2, ℤ), g * slIntToReal 2 γ ∈ classicalSiegelSet 2 t u := by
  rintro h
  obtain ⟨γ, hγ⟩ := h hexagonalSiegelCounterexample
  exact hexagonalSiegelCounterexample_mul_notMem_classicalSiegelSet t ht u γ hγ

/-- **Exact Hermite threshold characterization at `n = 2`**: when `1 / 2 ≤ u`, the Siegel set
`classicalSiegelSet 2 t u` meets every right `SL(2, ℤ)`-coset in `SL(2, ℝ)` if and only if
`2 / √3 ≤ t`. -/
theorem forall_exists_mul_slInt_mem_classicalSiegelSet_two_iff {t u : ℝ}
    (hu : (1 / 2 : ℝ) ≤ u) :
    (∀ g : SL(2, ℝ), ∃ γ : SL(2, ℤ), g * slIntToReal 2 γ ∈ classicalSiegelSet 2 t u) ↔
      2 / Real.sqrt 3 ≤ t := by
  constructor
  · intro h
    by_contra ht_not
    exact not_forall_exists_mul_slInt_mem_classicalSiegelSet_of_lt t (lt_of_not_ge ht_not) u h
  · intro ht g
    exact exists_mul_slInt_mem_classicalSiegelSet 2 ht hu g

/-- Concrete shear-swapped matrix `![![-2, -10], ![1/8, 1/8]]` in `SL(2, ℝ)` whose initial root
ratio `d_0 / d_1 = 257 / 64 > 2 / √3` lies strictly outside the classical Siegel domain. -/
noncomputable def shearSwapExample : SL(2, ℝ) :=
  ⟨Matrix.of ![![(-2 : ℝ), (-10 : ℝ)], ![(1 / 8 : ℝ), (1 / 8 : ℝ)]], by
    rw [Matrix.det_fin_two]
    norm_num⟩

/-- Explicit arithmetic reducer `![![5, 1], ![-1, 0]] ∈ SL(2, ℤ)` sending `shearSwapExample` into
`classicalSiegelSet 2 (2 / √3) (1 / 2)`. -/
def shearSwapReducer : SL(2, ℤ) :=
  ⟨Matrix.of ![![(5 : ℤ), 1], ![-1, 0]], by
    rw [Matrix.det_fin_two]
    norm_num⟩

/-- The reducer `shearSwapReducer` is a nontrivial element of `SL(2, ℤ)`. -/
theorem shearSwapReducer_ne_one : shearSwapReducer ≠ 1 := by
  intro h
  have h00 : shearSwapReducer.1 0 0 = (1 : SL(2, ℤ)).1 0 0 :=
    congrArg (fun M : SL(2, ℤ) ↦ M.1 0 0) h
  norm_num [shearSwapReducer] at h00

/-- Before right-multiplication by `SL(2, ℤ)`, `shearSwapExample` does not belong to
`classicalSiegelSet 2 (2 / √3) (1 / 2)`. -/
theorem shearSwapExample_notMem_classicalSiegelSet :
    shearSwapExample ∉ classicalSiegelSet 2 (2 / Real.sqrt 3) (1 / 2) := by
  rintro ⟨R, d, Z, hIwa, hd_cone, _⟩
  have hd0_sq : (d 0) ^ 2 = 257 / 64 := by
    rw [diag_zero_sq_of_isIwasawaDecomposition hIwa, Fin.sum_univ_two]
    norm_num [shearSwapExample]
  have hd_prod : d 0 * d 1 = 1 := by
    have hp := hd_cone.2.1
    rwa [Fin.prod_univ_two] at hp
  have hd1_pos : 0 < d 1 := hd_cone.1 1
  have hd0_eq_mul : d 0 = (257 / 64 : ℝ) * d 1 := by
    calc
      d 0 = d 0 * (d 0 * d 1) := by rw [hd_prod, mul_one]
      _ = (d 0) ^ 2 * d 1 := by ring
      _ = (257 / 64 : ℝ) * d 1 := by rw [hd0_sq]
  have hstep : d 0 ≤ (2 / Real.sqrt 3) * d 1 := hd_cone.2.2 0 (by decide)
  rw [hd0_eq_mul] at hstep
  have hle : (257 / 64 : ℝ) ≤ 2 / Real.sqrt 3 := le_of_mul_le_mul_right hstep hd1_pos
  have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : 2 / Real.sqrt 3 < 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  linarith

/-- Right-multiplying `shearSwapExample` by `shearSwapReducer` maps it into the classical Siegel
domain `classicalSiegelSet 2 (2 / √3) (1 / 2)` with explicit rotation `R = ![![0, -1], ![1, 0]]`,
diagonal `d = ![1/2, 2]`, and unipotent factor `Z = ![![1, 1/4], ![0, 1]]`. -/
theorem shearSwapExample_mul_reducer_mem_classicalSiegelSet :
    shearSwapExample * slIntToReal 2 shearSwapReducer ∈
      classicalSiegelSet 2 (2 / Real.sqrt 3) (1 / 2) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let d : Fin 2 → ℝ := ![(1 / 2 : ℝ), 2]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, (1 / 4 : ℝ)], ![0, 1]]
  have hZ_box : Z ∈ boundedUnipotentMat 2 (1 / 2) :=
    mem_boundedUnipotentMat_fin_two (by norm_num)
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [R]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [R]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [R]
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [R]
  have hd_pos : ∀ i : Fin 2, 0 < d i := by
    intro i
    fin_cases i
    · norm_num [d]
    · norm_num [d]
  have hIwa : Matrix.IsIwasawaDecomposition
      (shearSwapExample * slIntToReal 2 shearSwapReducer).1 R d Z := by
    rw [Matrix.isIwasawaDecomposition_def]
    refine ⟨hR_orth, hd_pos, hZ_box.1, matrix_fin_two_ext ?_ ?_ ?_ ?_⟩
    · change (shearSwapExample.1 * (slIntToReal 2 shearSwapReducer).1) 0 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, coe_slIntToReal_apply, coe_slIntToReal_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [shearSwapExample, shearSwapReducer, R, d, Z, Matrix.mul_diagonal]
    · change (shearSwapExample.1 * (slIntToReal 2 shearSwapReducer).1) 0 1 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, coe_slIntToReal_apply, coe_slIntToReal_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [shearSwapExample, shearSwapReducer, R, d, Z, Matrix.mul_diagonal]
    · change (shearSwapExample.1 * (slIntToReal 2 shearSwapReducer).1) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, coe_slIntToReal_apply, coe_slIntToReal_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [shearSwapExample, shearSwapReducer, R, d, Z, Matrix.mul_diagonal]
    · change (shearSwapExample.1 * (slIntToReal 2 shearSwapReducer).1) 1 1 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, coe_slIntToReal_apply, coe_slIntToReal_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [shearSwapExample, shearSwapReducer, R, d, Z, Matrix.mul_diagonal]
  have hd_cone : d ∈ siegelDiagCone 2 (2 / Real.sqrt 3) := by
    refine ⟨hd_pos, ?_, fun i hi ↦ ?_⟩
    · rw [Fin.prod_univ_two]
      norm_num [d]
    · have hi0 : i = 0 := by
        apply Fin.ext
        omega
      subst hi0
      have hidx : (⟨(0 : Fin 2).val + 1, hi⟩ : Fin 2) = 1 := rfl
      rw [hidx]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsqrt3_lt_two : Real.sqrt 3 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
      have hgt_one : 1 < 2 / Real.sqrt 3 :=
        (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt3_lt_two
      linarith
  exact ⟨R, d, Z, hIwa, hd_cone, hZ_box⟩

end SharpnessAndWitness

end Algebra.ArithmeticGroups.ClassicalSiegelSet
