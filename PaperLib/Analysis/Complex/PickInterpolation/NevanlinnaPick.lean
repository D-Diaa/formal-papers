module

public import PaperLib.Analysis.Complex.PickInterpolation.Basic

import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeNormalFamily
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Szegő Kernel, Nevanlinna–Pick Interpolation, and Two-Point Pick Bodies

Classical Hilbert-space Pick interpolation on the open unit disc `Metric.ball (0 : ℂ) 1` and
two-point Pick body characterizations on finite-dimensional Carathéodory hyperbolic domains:
1. The Szegő kernel matrix `PaperLib.Complex.szegoKernelMatrix`, the unit-diagonal normalized Szegő
   matrix `PaperLib.Complex.normalizedSzegoMatrix`, and the Szegő-convention Pick matrix
   `PaperLib.Complex.szegoPickMatrix`, with geometric-series positive semidefiniteness, Vandermonde
   positive definiteness at distinct nodes, diagonal congruence invariance of kernel Pick bodies,
   and the pseudo-hyperbolic norm formula.
2. Möbius congruence, block Schur reduction, and the **Nevanlinna–Pick interpolation theorem**
   (`PaperLib.Complex.nevanlinna_pick_unitDisc`) identifying
   `PaperLib.Complex.pickBody (Metric.ball (0 : ℂ) 1) α` with
   `PaperLib.Complex.kernelPickBody (PaperLib.Complex.szegoKernelMatrix α)`, necessity without
   injectivity (`PaperLib.Complex.posSemidef_szegoPickMatrix_of_mapsTo_closedBall`), and
   biholomorphic / Möbius invariance.
3. Montel attainment for `PaperLib.Complex.genCaratheodoryOn`
   (`PaperLib.Complex.exists_genCaratheodory_extremal_open`), the two-point Pick body formula
   (`PaperLib.Complex.pickBody_pair_eq`), model-disc comparison
   (`PaperLib.Complex.pickBody_pair_eq_pickBody_unitDisc`,
   `PaperLib.Complex.pickBody_unitDisc_pair_eq`), frontier characterization
   (`PaperLib.Complex.mem_frontier_pickBody_pair_of_mem_ball`), and coordinate-axis membership
   (`PaperLib.Complex.single_mem_pickBody_iff_norm_le_genCaratheodoryOn`,
   `PaperLib.Complex.snoc_zero_mem_pickBody_iff_norm_le_genCaratheodoryOn`).

## Main definitions

* `PaperLib.Complex.szegoKernelMatrix`: the Szegő kernel Gram matrix
  `((1 - α i * conj (α j))⁻¹)`.
* `PaperLib.Complex.szegoPickMatrix`: the Szegő-convention Pick matrix
  `((1 - w i * conj (w j)) / (1 - α i * conj (α j)))`.
* `PaperLib.Complex.normalizedSzegoMatrix`: the unit-diagonal normalized Szegő kernel matrix.

## Main results

* `PaperLib.Complex.mem_kernelPickBody_szegoKernelMatrix_iff`,
  `PaperLib.Complex.posSemidef_szegoKernelMatrix`, `PaperLib.Complex.posDef_szegoKernelMatrix`.
* `PaperLib.Complex.normalizedSzegoMatrix_diag`,
  `PaperLib.Complex.kernelPickBody_normalizedSzegoMatrix_eq`,
  `PaperLib.Complex.posSemidef_normalizedSzegoMatrix`,
  `PaperLib.Complex.posDef_normalizedSzegoMatrix`,
  `PaperLib.Complex.norm_normalizedSzegoMatrix_apply`.
* `PaperLib.Complex.nevanlinna_pick_unitDisc`,
  `PaperLib.Complex.posSemidef_szegoPickMatrix_of_mapsTo_closedBall`,
  `PaperLib.Complex.pickBody_unitDisc_eq_kernelPickBody`,
  `PaperLib.Complex.pickBody_of_isBiholomorphicOn`, `PaperLib.Complex.pickBody_unitBallMobius`,
  `PaperLib.Complex.pickBody_unitDisc_moebius`, `PaperLib.Complex.pickBody_unitDisc_pair_eq`.
* `PaperLib.Complex.exists_genCaratheodory_extremal_open`,
  `PaperLib.Complex.genCaratheodoryOn_lt_one_of_isOpen_isPreconnected`,
  `PaperLib.Complex.pickBody_pair_eq`, `PaperLib.Complex.pickBody_pair_eq_pickBody_unitDisc`,
  `PaperLib.Complex.mem_frontier_pickBody_pair_of_mem_ball`,
  `PaperLib.Complex.single_mem_pickBody_iff_norm_le_genCaratheodoryOn`,
  `PaperLib.Complex.snoc_zero_mem_pickBody_iff_norm_le_genCaratheodoryOn`.

## References

* J. Agler and J. E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*, Graduate Studies
  in Mathematics 44, AMS, 2002, DOI: 10.1090/gsm/044.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, DOI: 10.1017/cbo9781316219232.
* J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Springer, 2007,
  DOI: 10.1007/0-387-49763-3.
* G. Pick, *Über die Beschränkungen analytischer Funktionen durch vorgegebene Funktionswerte*,
  Math. Ann. 77 (1917), 7–23, DOI: 10.1007/bf01457103.
* D. Sarason, *Generalized Interpolation in H∞*, Trans. Amer. Math. Soc. 127 (1967), 179–203,
  DOI: 10.2307/1994641.
* N. Aronszajn, *Theory of reproducing kernels*, Trans. Amer. Math. Soc. 68 (1950), 337–404,
  DOI: 10.1090/s0002-9947-1950-0051437-7.
-/

public section

open Complex Filter Function Matrix Metric Set Topology
open scoped ComplexConjugate ComplexOrder

namespace PaperLib.Complex

/-! ### 1. The Szegő kernel, normalized Szegő kernel, and Pick matrix -/

section SzegoKernel

private lemma one_sub_mul_conj_ne_zero {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    1 - z * starRingEnd ℂ w ≠ 0 := by
  rw [mul_comm]; exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hw

private lemma star_diagonal_eq {ι : Type*} [DecidableEq ι] (d : ι → ℂ) :
    star (Matrix.diagonal d) = Matrix.diagonal (star d) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The **Szegő kernel Gram matrix** `((1 - α i * conj (α j))⁻¹)` associated with a family of
complex nodes `α : ι → ℂ`. -/
noncomputable def szegoKernelMatrix {ι : Type*} (α : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (1 - α i * starRingEnd ℂ (α j))⁻¹

lemma szegoKernelMatrix_def {ι : Type*} (α : ι → ℂ) :
    szegoKernelMatrix α = Matrix.of fun i j ↦ (1 - α i * starRingEnd ℂ (α j))⁻¹ := by rfl

@[simp, grind =]
lemma szegoKernelMatrix_apply {ι : Type*} (α : ι → ℂ) (i j : ι) :
    szegoKernelMatrix α i j = (1 - α i * starRingEnd ℂ (α j))⁻¹ := by rfl

@[simp]
lemma szegoKernelMatrix_submatrix {ι κ : Type*} (α : ι → ℂ) (I : κ → ι) :
    (szegoKernelMatrix α).submatrix I I = szegoKernelMatrix (α ∘ I) := by ext i j; rfl

/-- The Szegő-kernel-convention **Pick matrix**
`((1 - w i * conj (w j)) / (1 - α i * conj (α j)))` associated with nodes `α : ι → ℂ` and target
values `w : ι → ℂ`, matching `PaperLib.Complex.szegoKernelMatrix` and
`PaperLib.Complex.kernelPickBody` (the entrywise conjugate / transpose of the `conj (w i) * w j`
convention in `Complex.pickMatrix`). -/
noncomputable def szegoPickMatrix {ι : Type*} (α w : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) / (1 - α i * starRingEnd ℂ (α j))

lemma szegoPickMatrix_def {ι : Type*} (α w : ι → ℂ) :
    szegoPickMatrix α w =
      Matrix.of fun i j ↦ (1 - w i * starRingEnd ℂ (w j)) / (1 - α i * starRingEnd ℂ (α j)) := by
  rfl

@[simp, grind =]
lemma szegoPickMatrix_apply {ι : Type*} (α w : ι → ℂ) (i j : ι) :
    szegoPickMatrix α w i j =
      (1 - w i * starRingEnd ℂ (w j)) / (1 - α i * starRingEnd ℂ (α j)) := by rfl

@[simp]
lemma szegoPickMatrix_submatrix {ι κ : Type*} (α w : ι → ℂ) (I : κ → ι) :
    (szegoPickMatrix α w).submatrix I I = szegoPickMatrix (α ∘ I) (w ∘ I) := by ext i j; rfl

/-- Membership in `PaperLib.Complex.kernelPickBody (PaperLib.Complex.szegoKernelMatrix α)` is
equivalent to positive semidefiniteness of `PaperLib.Complex.szegoPickMatrix α w`. -/
@[grind =]
theorem mem_kernelPickBody_szegoKernelMatrix_iff {ι : Type*} {α w : ι → ℂ} :
    w ∈ kernelPickBody (szegoKernelMatrix α) ↔ (szegoPickMatrix α w).PosSemidef := by
  rw [mem_kernelPickBody_iff]; convert Iff.rfl using 2; ext i j; simp [div_eq_mul_inv]

private lemma isHermitian_szegoKernelMatrix {ι : Type*} (α : ι → ℂ) :
    (szegoKernelMatrix α).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, szegoKernelMatrix_apply, starRingEnd_apply]
  rw [star_inv₀, star_sub, star_one, star_mul, star_star, mul_comm]

private lemma hasSum_quadForm_szegoKernelMatrix {ι : Type*} {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (x : ι →₀ ℂ) :
    HasSum (fun k : ℕ ↦ ‖∑ j ∈ x.support, x j * starRingEnd ℂ (α j) ^ k‖ ^ 2)
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * szegoKernelMatrix α i j * xj).re ∧
      0 = (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * szegoKernelMatrix α i j * xj).im := by
  have hterm (i j : ι) :
      HasSum (fun k : ℕ ↦ starRingEnd ℂ (x i) * (α i * starRingEnd ℂ (α j)) ^ k * x j)
        (starRingEnd ℂ (x i) * szegoKernelMatrix α i j * x j) := by
    have hi := mem_ball_zero_iff.mp (hα i); have hj := mem_ball_zero_iff.mp (hα j)
    have hnorm : ‖α i * starRingEnd ℂ (α j)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (α i), norm_nonneg (α j)]
    simpa only [szegoKernelMatrix_apply] using
      ((hasSum_geometric_of_norm_lt_one hnorm).mul_left (starRingEnd ℂ (x i))).mul_right (x j)
  have hsum : HasSum (fun k : ℕ ↦ ((‖∑ j ∈ x.support, x j * starRingEnd ℂ (α j) ^ k‖ ^ 2 : ℝ) : ℂ))
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * szegoKernelMatrix α i j * xj) := by
    convert hasSum_sum (s := x.support) fun i _ ↦
      hasSum_sum (s := x.support) fun j _ ↦ hterm i j using 1
    · ext k
      let c : ℂ := ∑ j ∈ x.support, x j * starRingEnd ℂ (α j) ^ k
      rw [(Complex.ofReal_pow ‖c‖ 2).trans (Complex.conj_mul' c).symm]
      dsimp only [c]; rw [map_sum, Finset.sum_mul]
      simp only [map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    · simp only [Finsupp.sum, RCLike.star_def]
  have hre : HasSum (fun k : ℕ ↦ ‖∑ j ∈ x.support, x j * starRingEnd ℂ (α j) ^ k‖ ^ 2)
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * szegoKernelMatrix α i j * xj).re := by
    convert Complex.reCLM.hasSum hsum using 1
    · simp [-Complex.ofReal_pow]
    · simp
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ))
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * szegoKernelMatrix α i j * xj).im := by
    convert Complex.imCLM.hasSum hsum using 1
    · simp [-Complex.ofReal_pow]
    · simp
  exact ⟨hre, hasSum_zero.unique him⟩

/-- For any family of nodes `α : ι → ℂ` in `Metric.ball (0 : ℂ) 1`,
`PaperLib.Complex.szegoKernelMatrix α` is positive semidefinite. -/
theorem posSemidef_szegoKernelMatrix {ι : Type*} {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) : (szegoKernelMatrix α).PosSemidef := by
  refine ⟨isHermitian_szegoKernelMatrix α, fun x ↦ ?_⟩
  obtain ⟨hre, him⟩ := hasSum_quadForm_szegoKernelMatrix hα x
  exact Complex.nonneg_iff.mpr ⟨hre.nonneg fun _ ↦ sq_nonneg _, him⟩

/-- For any injective family of nodes `α : ι → ℂ` in `Metric.ball (0 : ℂ) 1`,
`PaperLib.Complex.szegoKernelMatrix α` is strictly positive definite. -/
theorem posDef_szegoKernelMatrix {ι : Type*} {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective α) :
    (szegoKernelMatrix α).PosDef := by
  refine ⟨isHermitian_szegoKernelMatrix α, fun x hx ↦ ?_⟩
  obtain ⟨hre, him⟩ := hasSum_quadForm_szegoKernelMatrix hα x
  refine Complex.pos_iff.mpr
    ⟨lt_of_le_of_ne (hre.nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ ?_, him⟩
  have hck (k : ℕ) : ∑ j ∈ x.support, x j * starRingEnd ℂ (α j) ^ k = 0 := by
    have hle : ‖∑ j ∈ x.support, x j * starRingEnd ℂ (α j) ^ k‖ ^ 2 ≤ 0 := by
      simpa only [Finset.sum_singleton, hzero.symm] using
        sum_le_hasSum ({k} : Finset ℕ) (fun _ _ ↦ sq_nonneg _) hre
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  classical
  let e : Fin x.support.card ≃ x.support := (Finset.equivFin x.support).symm
  let v : Fin x.support.card → ℂ := fun m ↦ x (e m)
  let u : Fin x.support.card → ℂ := fun m ↦ starRingEnd ℂ (α (e m))
  have hu_inj : Function.Injective u := fun _ _ hm ↦
    e.injective (Subtype.ext (hinj (star_injective hm)))
  have hv_sum (k : Fin x.support.card) : (∑ m, v m * u m ^ (k : ℕ)) = 0 :=
    (Equiv.sum_comp e fun j : x.support ↦ x j.1 * starRingEnd ℂ (α j.1) ^ (k : ℕ)).trans
      ((Finset.sum_coe_sort x.support (fun j ↦ x j * starRingEnd ℂ (α j) ^ (k : ℕ))).trans (hck k))
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu_inj hv_sum
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact (Finsupp.mem_support_iff.mp hi) (by simpa [v] using congr_fun hv0 (e.symm ⟨i, hi⟩))

/-- The **normalized Szegő kernel matrix** with unit diagonal entries
`((√(1 - ‖α i‖²) * √(1 - ‖α j‖²)) / (1 - α i * conj (α j)))`. -/
noncomputable def normalizedSzegoMatrix {ι : Type*} (α : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    ((Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α j‖ ^ 2) : ℂ)) /
      (1 - α i * starRingEnd ℂ (α j))

lemma normalizedSzegoMatrix_def {ι : Type*} (α : ι → ℂ) :
    normalizedSzegoMatrix α = Matrix.of fun i j ↦
      ((Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α j‖ ^ 2) : ℂ)) /
        (1 - α i * starRingEnd ℂ (α j)) := by rfl

@[simp, grind =]
lemma normalizedSzegoMatrix_apply {ι : Type*} (α : ι → ℂ) (i j : ι) :
    normalizedSzegoMatrix α i j =
      ((Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α j‖ ^ 2) : ℂ)) /
        (1 - α i * starRingEnd ℂ (α j)) := by rfl

@[simp]
lemma normalizedSzegoMatrix_submatrix {ι κ : Type*} (α : ι → ℂ) (I : κ → ι) :
    (normalizedSzegoMatrix α).submatrix I I = normalizedSzegoMatrix (α ∘ I) := by ext i j; rfl

/-- Every diagonal entry of `PaperLib.Complex.normalizedSzegoMatrix α` at
`α i ∈ Metric.ball (0 : ℂ) 1` equals `1`. -/
theorem normalizedSzegoMatrix_diag {ι : Type*} {α : ι → ℂ} {i : ι}
    (hα : α i ∈ Metric.ball (0 : ℂ) 1) : normalizedSzegoMatrix α i i = 1 := by
  have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hα)
  have hden : 1 - α i * starRingEnd ℂ (α i) = ((1 - ‖α i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [normalizedSzegoMatrix_apply, hden, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  exact div_self (Complex.ofReal_ne_zero.mpr hpos.ne')

private lemma normalizedSzegoMatrix_eq_diag_congr {ι : Type*} (α : ι → ℂ) :
    normalizedSzegoMatrix α = Matrix.of fun i j ↦
      star ((Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ)) * (Real.sqrt (1 - ‖α j‖ ^ 2) : ℂ) *
        szegoKernelMatrix α i j := by ext i j; simp [div_eq_mul_inv]

/-- For finite index types and nodes in `Metric.ball (0 : ℂ) 1`, the kernel Pick bodies of
`PaperLib.Complex.normalizedSzegoMatrix α` and `PaperLib.Complex.szegoKernelMatrix α` coincide. -/
theorem kernelPickBody_normalizedSzegoMatrix_eq {ι : Type*} [Finite ι] {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) :
    kernelPickBody (normalizedSzegoMatrix α) = kernelPickBody (szegoKernelMatrix α) := by
  rw [normalizedSzegoMatrix_eq_diag_congr]
  exact kernelPickBody_diag_congr (szegoKernelMatrix α) fun i ↦ Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hα i)))).ne'

private lemma quadForm_diag_congr {ι : Type*} (M : Matrix ι ι ℂ) (c : ι → ℂ) (x : ι →₀ ℂ) :
    ∃ y : ι →₀ ℂ, (∀ i, y i = c i * x i) ∧
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (star (c i) * c j * M i j) * xj) =
        y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * M i j * yj := by
  classical
  let y : ι →₀ ℂ := Finsupp.onFinset x.support (fun i ↦ c i * x i) fun i hi ↦ by
    by_contra hx0; exact hi (by simp [Finsupp.notMem_support_iff.mp hx0])
  have hy (i : ι) : y i = c i * x i := rfl
  have hsub : y.support ⊆ x.support := fun i hi ↦ by
    by_contra hx0
    exact Finsupp.mem_support_iff.mp hi (by simp [hy, Finsupp.notMem_support_iff.mp hx0])
  refine ⟨y, hy, ?_⟩
  rw [Finsupp.sum_of_support_subset y hsub _ (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_of_support_subset y hsub _ (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hy, star_mul]; ring

/-- For any family of nodes `α : ι → ℂ` in `Metric.ball (0 : ℂ) 1`,
`PaperLib.Complex.normalizedSzegoMatrix α` is positive semidefinite. -/
theorem posSemidef_normalizedSzegoMatrix {ι : Type*} {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) : (normalizedSzegoMatrix α).PosSemidef := by
  have hS := posSemidef_szegoKernelMatrix hα
  rw [normalizedSzegoMatrix_eq_diag_congr]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hji : star (szegoKernelMatrix α j i) = szegoKernelMatrix α i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]; rw [hji]; ring
  · obtain ⟨y, -, heq⟩ := quadForm_diag_congr (szegoKernelMatrix α)
      (fun i ↦ (Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ)) x
    simpa only [Matrix.of_apply, heq] using hS.2 y

/-- For any injective family of nodes `α : ι → ℂ` in `Metric.ball (0 : ℂ) 1`,
`PaperLib.Complex.normalizedSzegoMatrix α` is strictly positive definite. -/
theorem posDef_normalizedSzegoMatrix {ι : Type*} {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective α) :
    (normalizedSzegoMatrix α).PosDef := by
  have hS := posDef_szegoKernelMatrix hα hinj
  refine ⟨(posSemidef_normalizedSzegoMatrix hα).isHermitian, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := quadForm_diag_congr (szegoKernelMatrix α)
    (fun i ↦ (Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ)) x
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hci : (Real.sqrt (1 - ‖α i‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (mem_ball_zero_iff.mp (hα i)))).ne'
    have hyi : y i = 0 := by simp [hy0]
    rw [hy] at hyi
    exact (Finsupp.mem_support_iff.mp hi) ((mul_eq_zero.mp hyi).resolve_left hci)
  rw [normalizedSzegoMatrix_eq_diag_congr]; simpa only [Matrix.of_apply, heq] using hS.2 hy_ne

/-- Off-diagonal norm identity for `PaperLib.Complex.normalizedSzegoMatrix`: for `α i, α j` in
`Metric.ball (0 : ℂ) 1`, `‖normalizedSzegoMatrix α i j‖ = √(1 - m(α i, α j)²)`. -/
theorem norm_normalizedSzegoMatrix_apply {ι : Type*} {α : ι → ℂ} {i j : ι}
    (hαi : α i ∈ Metric.ball (0 : ℂ) 1) (hαj : α j ∈ Metric.ball (0 : ℂ) 1) :
    ‖normalizedSzegoMatrix α i j‖ =
      Real.sqrt (1 - TauCeti.pseudoHyperbolicExpr (α i) (α j) ^ 2) := by
  have hi := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hαi)).le
  have hj := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hαj)).le
  have hden_eq : ‖1 - α i * starRingEnd ℂ (α j)‖ = ‖1 - starRingEnd ℂ (α i) * α j‖ := by
    rw [← Complex.norm_conj (1 - α i * starRingEnd ℂ (α j)), map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [normalizedSzegoMatrix_apply, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), hden_eq,
    TauCeti.pseudoHyperbolicExpr_comm (α i) (α j), one_sub_pseudoHyperbolicExpr_sq hαi hαj,
    Real.sqrt_div (mul_nonneg hi hj), Real.sqrt_mul hi, Real.sqrt_sq (norm_nonneg _)]

end SzegoKernel

/-! ### 2. Classical Nevanlinna–Pick interpolation on the open unit disc -/

section NevanlinnaPick

private noncomputable def discMoebius (a z : ℂ) : ℂ := (z - a) / (1 - starRingEnd ℂ a * z)

private lemma discMoebius_self (a : ℂ) : discMoebius a a = 0 := by simp [discMoebius]

private lemma discMoebius_neg_zero (a : ℂ) : discMoebius (-a) 0 = a := by simp [discMoebius]

private lemma discMoebius_leftInv_closedBall {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    discMoebius (-a) (discMoebius a z) = z := by
  have h1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha
  have h1c : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1
  have h2c : 1 - a * starRingEnd ℂ a ≠ 0 := one_sub_mul_conj_ne_zero ha.le ha
  simp only [discMoebius, map_neg, neg_mul, sub_neg_eq_add]
  have hden : 1 + starRingEnd ℂ a * ((z - a) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by field_simp [h1]; ring
  rw [hden]; field_simp [h1c, h2c]; ring

private lemma one_sub_discMoebius_mul_conj {a z w : ℂ} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    1 - discMoebius a z * starRingEnd ℂ (discMoebius a w) =
      star ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ a * z)) *
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ a * w)) *
        (1 - z * starRingEnd ℂ w) := by
  have hpos := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
  have h1z := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha
  have haa : 1 - a * starRingEnd ℂ a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hsq : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ)) * (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) =
      1 - a * starRingEnd ℂ a := by rw [haa, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  simp only [discMoebius, RCLike.star_def, map_div₀, map_sub, map_one, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  have h1w' : 1 - a * starRingEnd ℂ w ≠ 0 := fun h ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw ha
      (by simpa [map_sub, map_one, map_mul] using congrArg (starRingEnd ℂ) h)
  have h1zc : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using h1z
  rw [div_mul_div_comm, div_mul_div_comm, hsq]; field_simp [h1z, h1zc, h1w']; ring

private lemma isUnit_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  refine ⟨⟨Matrix.diagonal d, Matrix.diagonal fun i ↦ (d i)⁻¹, ?_, ?_⟩, rfl⟩ <;>
  · ext i j; by_cases hij : i = j
    · subst hij; simp [hd i]
    · simp [hij]

private lemma szegoPickMatrix_moebius_congr {n : ℕ} {α w : Fin (n + 1) → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hw : ∀ i, ‖w i‖ ≤ 1) (hw0 : ‖w 0‖ < 1) :
    ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsUnit D ∧
      szegoPickMatrix (fun i ↦ discMoebius (α 0) (α i)) (fun i ↦ discMoebius (w 0) (w i)) =
        star D * szegoPickMatrix α w * D := by
  have ha0 := mem_ball_zero_iff.mp (hα 0)
  let qa : Fin (n + 1) → ℂ := fun i ↦
    (Real.sqrt (1 - ‖α 0‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ (α 0) * α i)
  let qw : Fin (n + 1) → ℂ := fun i ↦
    (Real.sqrt (1 - ‖w 0‖ ^ 2) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ (w 0) * w i)
  have hqa_ne (i : Fin (n + 1)) : qa i ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha0)).ne')
    (star_ne_zero.mpr (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hα i)).le ha0))
  have hqw_ne (i : Fin (n + 1)) : qw i ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw0)).ne')
    (star_ne_zero.mpr (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hw i) hw0))
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun i ↦ qw i / qa i
  refine ⟨D, isUnit_diagonal_of_ne_zero fun i ↦ div_ne_zero (hqw_ne i) (hqa_ne i), ?_⟩
  rw [star_diagonal_eq]; ext i j
  have hnum := one_sub_discMoebius_mul_conj hw0 (hw i) (hw j)
  have hden := one_sub_discMoebius_mul_conj ha0
    (mem_ball_zero_iff.mp (hα i)).le (mem_ball_zero_iff.mp (hα j)).le
  have hden0 := one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp (hα i)).le
    (mem_ball_zero_iff.mp (hα j))
  simp only [szegoPickMatrix_apply, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply]
  rw [hnum, hden]
  change (star (qw i) * qw j * (1 - w i * starRingEnd ℂ (w j))) /
      (star (qa i) * qa j * (1 - α i * starRingEnd ℂ (α j))) =
    star (qw i / qa i) * ((1 - w i * starRingEnd ℂ (w j)) /
      (1 - α i * starRingEnd ℂ (α j))) * (qw j / qa j)
  have hsqa : star (qa i) ≠ 0 := star_ne_zero.mpr (hqa_ne i)
  rw [star_div₀ (qw i) (qa i)]; field_simp [hqa_ne j, hsqa, hden0]

private lemma schur_step_szegoPickMatrix_iff {n : ℕ} {α w : Fin (n + 1) → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective α)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hw0 : ‖w 0‖ < 1) :
    let μ : Fin n → ℂ := fun i ↦ discMoebius (α 0) (α i.succ)
    let ζ : Fin n → ℂ := fun i ↦ discMoebius (w 0) (w i.succ) / discMoebius (α 0) (α i.succ)
    (szegoPickMatrix α w).PosSemidef ↔ (szegoPickMatrix μ ζ).PosSemidef := by
  intro μ ζ
  have ha0 := mem_ball_zero_iff.mp (hα 0)
  let μ0 : Fin (n + 1) → ℂ := fun i ↦ discMoebius (α 0) (α i)
  let u0 : Fin (n + 1) → ℂ := fun i ↦ discMoebius (w 0) (w i)
  obtain ⟨D, hD, hQ_eq⟩ := szegoPickMatrix_moebius_congr hα hw hw0
  have hμ_ne (i : Fin n) : μ i ≠ 0 := fun h0 ↦ Fin.succ_ne_zero i (hinj (by
    have := discMoebius_leftInv_closedBall ha0 (mem_ball_zero_iff.mp (hα i.succ)).le
    simpa [μ, h0, discMoebius_neg_zero] using this.symm))
  let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ, invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun x ↦ by cases x <;> simp
      right_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp }
  let B : Matrix Unit (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  let Qsub : Matrix (Fin n) (Fin n) ℂ := (szegoPickMatrix μ0 u0).submatrix Fin.succ Fin.succ
  have hblock : (szegoPickMatrix μ0 u0).submatrix e e =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) B Bᴴ Qsub := by
    ext x y; cases x <;> cases y <;> simp [e, B, Qsub, μ0, u0, discMoebius_self]
  let _ : Invertible (1 : Matrix Unit Unit ℂ) := invertibleOne
  have hones : Bᴴ * (1 : Matrix Unit Unit ℂ)⁻¹ * B = Matrix.of (fun _ _ : Fin n ↦ (1 : ℂ)) := by
    ext i j; simp [B, Matrix.mul_apply]
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ starRingEnd ℂ (μ i)
  have hC : IsUnit C := isUnit_diagonal_of_ne_zero fun i ↦ star_ne_zero.mpr (hμ_ne i)
  have hstarC : star C = Matrix.diagonal μ := by
    rw [star_diagonal_eq]; congr 1; ext i; exact star_star (μ i)
  have hschur : Qsub - Bᴴ * (1 : Matrix Unit Unit ℂ)⁻¹ * B = star C * szegoPickMatrix μ ζ * C := by
    rw [hones, hstarC]; ext i j
    have hμi_lt : ‖μ i‖ < 1 := mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0 (hα i.succ))
    have hμj_lt : ‖μ j‖ < 1 := mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0 (hα j.succ))
    have hden_ne : 1 - μ i * starRingEnd ℂ (μ j) ≠ 0 := one_sub_mul_conj_ne_zero hμi_lt.le hμj_lt
    simp only [Qsub, Matrix.sub_apply, Matrix.submatrix_apply, szegoPickMatrix_apply,
      Matrix.of_apply, C, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change (1 - u0 i.succ * starRingEnd ℂ (u0 j.succ)) / (1 - μ i * starRingEnd ℂ (μ j)) - 1 =
      μ i * ((1 - ζ i * starRingEnd ℂ (ζ j)) / (1 - μ i * starRingEnd ℂ (μ j))) *
        starRingEnd ℂ (μ j)
    rw [(mul_div_cancel₀ (u0 i.succ) (hμ_ne i)).symm, (mul_div_cancel₀ (u0 j.succ) (hμ_ne j)).symm,
      map_mul]
    field_simp [hden_ne]; ring
  rw [← hD.posSemidef_star_left_conjugate_iff, ← hQ_eq, ← Matrix.posSemidef_submatrix_equiv e,
    hblock, Matrix.PosDef.fromBlocks₁₁ B Qsub Matrix.PosDef.one, hschur,
    hC.posSemidef_star_left_conjugate_iff]

/-- **Classical Nevanlinna–Pick interpolation theorem on the unit disc**: for pairwise distinct
nodes `α : Fin n → ℂ` in `Metric.ball (0 : ℂ) 1` and target values `w : Fin n → ℂ`, there exists a
holomorphic map `f : Metric.ball (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1` satisfying
`f (α i) = w i` for all `i` if and only if `PaperLib.Complex.szegoPickMatrix α w` is positive
semidefinite. -/
theorem nevanlinna_pick_unitDisc {n : ℕ} {α w : Fin n → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective α) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ i, f (α i) = w i) ↔ (szegoPickMatrix α w).PosSemidef := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ⟨?_, fun x ↦ ?_⟩, fun _ ↦ ⟨fun _ ↦ 0, differentiableOn_const 0,
      fun _ _ ↦ mem_closedBall_self zero_le_one, fun i ↦ i.elim0⟩⟩
    · ext i; exact i.elim0
    · simp [show x = 0 from Finsupp.ext fun i ↦ i.elim0]
  | succ n ih =>
    have ha0 := mem_ball_zero_iff.mp (hα 0)
    let μ : Fin n → ℂ := fun i ↦ discMoebius (α 0) (α i.succ)
    let ζ : Fin n → ℂ := fun i ↦ discMoebius (w 0) (w i.succ) / discMoebius (α 0) (α i.succ)
    have hμ_ball (i : Fin n) : μ i ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0 (hα i.succ)
    have hμ_ne (i : Fin n) : μ i ≠ 0 := fun h0 ↦ Fin.succ_ne_zero i (hinj (by
      have := discMoebius_leftInv_closedBall ha0 (mem_ball_zero_iff.mp (hα i.succ)).le
      simpa [μ, h0, discMoebius_neg_zero] using this.symm))
    have hμ_inj : Function.Injective μ := fun i j hij ↦ by
      have hi := discMoebius_leftInv_closedBall ha0 (mem_ball_zero_iff.mp (hα i.succ)).le
      have hj := discMoebius_leftInv_closedBall ha0 (mem_ball_zero_iff.mp (hα j.succ)).le
      exact Fin.succ_injective n (hinj (hi.symm.trans
        ((congrArg (discMoebius (-(α 0))) hij).trans hj)))
    constructor
    · rintro ⟨f, hf, hmaps, hfα⟩
      have hw_le (i : Fin (n + 1)) : ‖w i‖ ≤ 1 := by
        simpa only [hfα i, mem_closedBall_zero_iff] using hmaps (hα i)
      rcases (hw_le 0).eq_or_lt with hw0_eq | hw0_lt
      · rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall isOpen_ball
          (convex_ball (0 : ℂ) 1).isPreconnected hf hmaps with hball | ⟨c, hc, heq⟩
        · exfalso; have := mem_ball_zero_iff.mp (hball (hα 0))
          rw [hfα 0, hw0_eq] at this; exact lt_irrefl 1 this
        · have hwi (i : Fin (n + 1)) : w i = c := by rw [← hfα i, heq (hα i)]; rfl
          have hzero : szegoPickMatrix α w = 0 := by
            ext i j
            have hcc : 1 - c * starRingEnd ℂ c = 0 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
            simp [hwi i, hwi j, hcc]
          rw [hzero]; exact Matrix.PosSemidef.zero
      · have hna0 : ‖-(α 0)‖ < 1 := by simpa using ha0
        have hf_ball : MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
          rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall isOpen_ball
            (convex_ball (0 : ℂ) 1).isPreconnected hf hmaps with hb | ⟨c, hc, heq⟩
          · exact hb
          · exfalso; have : ‖w 0‖ = 1 := by rw [← hfα 0, heq (hα 0), Function.const_apply, hc]
            linarith
        let h : ℂ → ℂ := discMoebius (w 0) ∘ f ∘ discMoebius (-(α 0))
        have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
          ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw0_lt).comp
            hf hf_ball).comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna0)
            (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna0)
        have hh0 : h 0 = 0 := by simp [h, discMoebius_neg_zero, hfα 0, discMoebius_self]
        have hh_maps : MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.closedBall (h 0) 1) := fun z hz ↦ by
          rw [hh0]
          exact ball_subset_closedBall (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
            hw0_lt (hf_ball (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna0 hz)))
        refine (schur_step_szegoPickMatrix_iff hα hinj hw_le hw0_lt).mpr ((ih hμ_ball hμ_inj).mp
          ⟨dslope h 0, (differentiableOn_dslope
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hh_diff,
            fun z hz ↦ mem_closedBall_zero_iff.mpr
              (by simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hh_diff hh_maps hz),
            fun i ↦ ?_⟩)
        have hinv_a := discMoebius_leftInv_closedBall ha0 (mem_ball_zero_iff.mp (hα i.succ)).le
        rw [dslope_of_ne _ (hμ_ne i), slope_def_field, hh0, sub_zero, sub_zero]
        simp [h, μ, hinv_a, hfα i.succ]
    · intro hpsd
      have hw_le (i : Fin (n + 1)) : ‖w i‖ ≤ 1 := by
        refine norm_le_one_of_mem_kernelPickBody (K := szegoKernelMatrix α) (fun j ↦ ?_)
          (mem_kernelPickBody_szegoKernelMatrix_iff.mpr hpsd) i
        have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hα j))
        have hden : 1 - α j * starRingEnd ℂ (α j) = ((1 - ‖α j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [szegoKernelMatrix_apply, hden, ← Complex.ofReal_inv, Complex.ofReal_re]
        exact inv_pos.mpr hpos
      rcases (hw_le 0).eq_or_lt with hw0_eq | hw0_lt
      · have h00 : 1 - w 0 * starRingEnd ℂ (w 0) = 0 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw0_eq]; norm_num
        have hcol0 : szegoPickMatrix α w *ᵥ Pi.single 0 1 = 0 :=
          hpsd.dotProduct_mulVec_zero_iff.mp
            (by simp [dotProduct, Matrix.mulVec, Pi.single_apply, h00])
        refine ⟨fun _ ↦ w 0, differentiableOn_const (w 0),
          fun _ _ ↦ by rw [mem_closedBall_zero_iff, hw0_eq], fun i ↦ ?_⟩
        have hi0 : szegoPickMatrix α w i 0 = 0 := by simpa [Matrix.mulVec] using congr_fun hcol0 i
        have hden_ne := one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp (hα i)).le ha0
        rw [szegoPickMatrix_apply, div_eq_zero_iff] at hi0
        have hmul1 : w i * starRingEnd ℂ (w 0) = 1 :=
          (sub_eq_zero.mp (hi0.resolve_right hden_ne)).symm
        have hw0_conj : starRingEnd ℂ (w 0) * w 0 = 1 := by
          rw [Complex.conj_mul', hw0_eq]; norm_num
        calc w 0 = (w i * starRingEnd ℂ (w 0)) * w 0 := by rw [hmul1, one_mul]
          _ = w i * (starRingEnd ℂ (w 0) * w 0) := mul_assoc _ _ _
          _ = w i := by rw [hw0_conj, mul_one]
      · obtain ⟨g, hg_diff, hg_maps, hg_val⟩ :=
          (ih hμ_ball hμ_inj).mpr ((schur_step_szegoPickMatrix_iff hα hinj hw_le hw0_lt).mp hpsd)
        have hnw0 : ‖-(w 0)‖ < 1 := by simpa using hw0_lt
        let ψ : ℂ → ℂ := fun z ↦ discMoebius (α 0) z * g (discMoebius (α 0) z)
        have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
          (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha0).mul
            (hg_diff.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha0)
              (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0))
        have hψ_ball : MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
          have hu := mem_ball_zero_iff.mp
            (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0 hz)
          have hgu := mem_closedBall_zero_iff.mp
            (hg_maps (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0 hz))
          exact mem_ball_zero_iff.mpr ((norm_mul _ _).trans_lt
            ((mul_le_of_le_one_right (norm_nonneg _) hgu).trans_lt hu))
        refine ⟨discMoebius (-(w 0)) ∘ ψ,
          (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnw0).comp
            hψ_diff hψ_ball,
          fun z hz ↦ ball_subset_closedBall
            (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw0 (hψ_ball hz)),
          Fin.cases (by simp [ψ, discMoebius_self, discMoebius_neg_zero]) fun i ↦ ?_⟩
        change discMoebius (-(w 0)) (μ i * g (μ i)) = w i.succ
        rw [hg_val i, mul_div_cancel₀ _ (hμ_ne i)]
        exact discMoebius_leftInv_closedBall hw0_lt (hw_le i.succ)

/-- **Necessity of Pick matrix positivity without node injectivity**: for any index type `ι`, any
family `α : ι → ℂ` in `Metric.ball (0 : ℂ) 1`, and any holomorphic map
`f : Metric.ball (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1`,
`PaperLib.Complex.szegoPickMatrix α (f ∘ α)` is positive semidefinite. -/
theorem posSemidef_szegoPickMatrix_of_mapsTo_closedBall {ι : Type*} {α : ι → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1)) :
    (szegoPickMatrix α (f ∘ α)).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, szegoPickMatrix_apply, Function.comp_apply,
      starRingEnd_apply]
    rw [star_div₀, star_sub, star_sub, star_one, star_mul, star_mul, star_star, star_star]
  · classical
    let s : Finset ℂ := x.support.image α
    let e : Fin s.card ≃ s := (Finset.equivFin s).symm
    let α' : Fin s.card → ℂ := fun k ↦ (e k : ℂ)
    have hα'_ball (k : Fin s.card) : α' k ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp (e k).2
      dsimp only [α']; rw [← hi_eq]; exact hα i
    have hpsd' : (szegoPickMatrix α' (f ∘ α')).PosSemidef :=
      (nevanlinna_pick_unitDisc hα'_ball fun _ _ hk ↦ e.injective (Subtype.ext hk)).mp
        ⟨f, hf, hmaps, fun _ ↦ rfl⟩
    let idx : x.support → Fin s.card := fun i ↦ e.symm ⟨α i.1, Finset.mem_image_of_mem α i.2⟩
    have hidx (i : x.support) : α' (idx i) = α i.1 := by simp [α', idx]
    have hsub := (hpsd'.submatrix idx).dotProduct_mulVec_nonneg (fun i : x.support ↦ x i.1)
    have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * szegoPickMatrix α (f ∘ α) i j * xj) =
        star (fun i : x.support ↦ x i.1) ⬝ᵥ
          ((szegoPickMatrix α' (f ∘ α')).submatrix idx idx *ᵥ fun i : x.support ↦ x i.1) := by
      simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
        szegoPickMatrix_apply, Function.comp_apply, hidx, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum, mul_assoc]
      rw [← Finset.sum_coe_sort x.support]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support]
    rwa [heq]

/-- On `Metric.ball (0 : ℂ) 1`, the Pick interpolation body at pairwise distinct nodes `α` equals
the kernel Pick body of `PaperLib.Complex.szegoKernelMatrix α`. -/
theorem pickBody_unitDisc_eq_kernelPickBody {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective α) :
    pickBody (Metric.ball (0 : ℂ) 1) α = kernelPickBody (szegoKernelMatrix α) := by
  ext w; rw [mem_pickBody_iff, mem_kernelPickBody_szegoKernelMatrix_iff]
  exact nevanlinna_pick_unitDisc hα hinj

/-- **Biholomorphic invariance** of `PaperLib.Complex.pickBody`: if `Φ` is a biholomorphism from
`Ω` onto `Ω'` and `z : ι → E` lies in `Ω`, then `pickBody Ω' (Φ ∘ z) = pickBody Ω z`. -/
theorem pickBody_of_isBiholomorphicOn {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set E} {Ω' : Set F} {Φ : E → F} (hΦ : IsBiholomorphicOn Φ Ω Ω')
    {z : ι → E} (hz : ∀ i, z i ∈ Ω) : pickBody Ω' (Φ ∘ z) = pickBody Ω z := by
  obtain ⟨hΦ_diff, hΦ_bij, Ψ, hΨ_diff, hleft, -⟩ := isBiholomorphicOn_iff.mp hΦ
  have hΨ_maps : MapsTo Ψ Ω' Ω := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hΦ_bij.surjOn hy; exact (hleft hx).symm ▸ hx
  ext w
  rw [mem_pickBody_iff, mem_pickBody_iff]
  refine ⟨fun ⟨f, hf, hm, hfz⟩ ↦ ⟨f ∘ Φ, hf.comp hΦ_diff hΦ_bij.mapsTo,
      hm.comp hΦ_bij.mapsTo, hfz⟩,
    fun ⟨g, hg, hm, hgz⟩ ↦ ⟨g ∘ Ψ, hg.comp hΨ_diff hΨ_maps, hm.comp hΨ_maps, fun i ↦ ?_⟩⟩
  simp only [Function.comp_apply, hleft (hz i), hgz i]

/-- **Möbius invariance** of `PaperLib.Complex.pickBody` on the open unit ball of a complex inner
product space under `Complex.unitBallMobius`. -/
theorem pickBody_unitBallMobius {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : H} (ha : a ∈ Metric.ball (0 : H) 1) {z : ι → H}
    (hz : ∀ i, z i ∈ Metric.ball (0 : H) 1) :
    pickBody (Metric.ball (0 : H) 1) (unitBallMobius a ∘ z) =
      pickBody (Metric.ball (0 : H) 1) z :=
  pickBody_of_isBiholomorphicOn (isBiholomorphicOn_unitBallMobius ha) hz

/-- **Möbius invariance** of `PaperLib.Complex.pickBody` on `Metric.ball (0 : ℂ) 1` under standard
scalar disc automorphisms `z ↦ (z - a) / (1 - conj a * z)`. -/
theorem pickBody_unitDisc_moebius {ι : Type*} {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {α : ι → ℂ} (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) :
    pickBody (Metric.ball (0 : ℂ) 1) (fun i ↦ (α i - a) / (1 - starRingEnd ℂ a * α i)) =
      pickBody (Metric.ball (0 : ℂ) 1) α := by
  have heq : (fun i ↦ (α i - a) / (1 - starRingEnd ℂ a * α i)) =
      unitBallMobius (0 : ℂ) ∘ (unitBallMobius a ∘ α) := by
    ext i; simp [unitBallMobius_complex_eq]
  rw [heq, pickBody_unitBallMobius (mem_ball_self zero_lt_one) (z := unitBallMobius a ∘ α)
    (fun i ↦ mapsTo_unitBallMobius ha (hα i)), pickBody_unitBallMobius ha hα]

end NevanlinnaPick

/-! ### 3. Generalized Carathéodory attainment and two-point Pick bodies -/

section TwoPointAndAxis

private lemma exists_open_exhaustion_np {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {U : Set V} (hU : IsOpen U) :
    ∃ D : ℕ → Set V, (∀ k, IsOpen (D k)) ∧ (∀ k, IsCompact (closure (D k))) ∧
      (∀ k, closure (D k) ⊆ U) ∧ (⋃ k, D k) = U := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  by_cases hUc : Uᶜ.Nonempty
  · let D : ℕ → Set V := fun k ↦
      U ∩ {z : V | ‖z‖ < (k : ℝ) + 1} ∩ {z : V | ((k : ℝ) + 1)⁻¹ < Metric.infDist z Uᶜ}
    refine ⟨D, fun k ↦ (hU.inter (isOpen_lt continuous_norm continuous_const)).inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)),
      fun k ↦ (isBounded_ball (x := (0 : V)) (r := (k : ℝ) + 1) |>.subset
        fun _ (hz : _ ∈ D k) ↦ mem_ball_zero_iff.mpr hz.1.2).isCompact_closure,
      fun k z hz ↦ ?_, ?_⟩
    · have hsub : closure (D k) ⊆ {z : V | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ} :=
        closure_minimal (fun _ hw ↦ (show ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist _ Uᶜ from
          LT.lt.le hw.2)) (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
      exact not_not.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr
        (lt_of_lt_of_le (by positivity) (hsub hz)))
    · ext z; simp only [mem_iUnion, D, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨hzU, _⟩, _⟩ ↦ hzU, fun hzU ↦ ?_⟩
      have hpos := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not.mpr hzU)
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (Metric.infDist z Uᶜ)⁻¹
      let k := max k₁ k₂
      have hk2 : (Metric.infDist z Uᶜ)⁻¹ < (k : ℝ) + 1 :=
        hk₂.trans_le (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ k))
      exact ⟨k, ⟨hzU, hk₁.trans_le (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_succ k))⟩,
        (inv_lt_comm₀ hpos (by positivity)).mp hk2⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; subst hUc
    refine ⟨fun k ↦ Metric.ball (0 : V) ((k : ℝ) + 1), fun _ ↦ isOpen_ball,
      fun _ ↦ isBounded_ball.isCompact_closure, fun _ ↦ subset_univ _, ?_⟩
    ext z; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖; exact ⟨k, hk.trans (by linarith)⟩

/-- **Montel attainment for `PaperLib.Complex.genCaratheodoryOn`**: on a preconnected open domain
`Ω` in a finite-dimensional complex normed space `E`, for any `z₀ ∈ Ω` and any nonempty `zs ⊆ Ω`,
there exists a holomorphic map `f : Ω → Metric.ball (0 : ℂ) 1` vanishing on `zs` such that
`‖f z₀‖ = genCaratheodoryOn Ω z₀ zs`. -/
theorem exists_genCaratheodory_extremal_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω)
    {zs : Set E} (hzs_sub : zs ⊆ Ω) (hzs_ne : zs.Nonempty) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ zs, f z = 0) ∧ ‖f z₀‖ = genCaratheodoryOn Ω z₀ zs := by
  let c := genCaratheodoryOn Ω z₀ zs
  have hne_sup : {r : ℝ | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ zs, f z = 0) ∧ r = ‖f z₀‖}.Nonempty :=
    ⟨0, fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one,
      fun _ _ ↦ rfl, by simp⟩
  have hseq (n : ℕ) : ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧
      MapsTo f Ω (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ zs, f z = 0) ∧
      c - 1 / ((n : ℝ) + 1) < ‖f z₀‖ := by
    have hlt : c - 1 / ((n : ℝ) + 1) < genCaratheodoryOn Ω z₀ zs := by
      dsimp only [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [genCaratheodoryOn_def] at hlt
    obtain ⟨_, ⟨f, hf, hm, hfz, rfl⟩, hrl⟩ := exists_lt_of_lt_csSup hne_sup hlt
    exact ⟨f, hf, hm, hfz, hrl⟩
  choose h hh_holo hh_maps hh_vanish hh_norm using hseq
  obtain ⟨D, hD_open, hD_cpt, hD_sub, hD_union⟩ := exists_open_exhaustion_np hΩ_open
  have hstep (j : ℕ) (α : ℕ → ℕ) :=
    exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic (hD_open j) hΩ_open (hD_cpt j)
      (hD_sub j) (fun r ↦ hh_holo (α r))
      (fun r z hz ↦ (mem_ball_zero_iff.mp (hh_maps (α r) hz)).le)
  let stepθ (j : ℕ) (α : ℕ → ℕ) := Classical.choose (hstep j α)
  have hspec (j : ℕ) (α : ℕ → ℕ) := Classical.choose_spec (Classical.choose_spec (hstep j α))
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec ⟨stepθ 0 id, (hspec 0 id).1⟩
    fun j prev ↦ ⟨prev.1 ∘ stepθ (j + 1) prev.1, prev.2.comp (hspec (j + 1) prev.1).1⟩
  let g : ℕ → E → ℂ := fun j ↦ Nat.casesOn j (Classical.choose (Classical.choose_spec (hstep 0 id)))
    fun m ↦ Classical.choose (Classical.choose_spec (hstep (m + 1) (seq m).1))
  have hg_holo (j : ℕ) : DifferentiableOn ℂ (g j) (D j) := by cases j <;> exact (hspec _ _).2.1
  have hg_unif (j : ℕ) : TendstoUniformlyOn (fun r ↦ h ((seq j).1 r)) (g j) atTop (D j) := by
    cases j <;> exact (hspec _ _).2.2
  have hφ_subseq (j m : ℕ) (hjm : j ≤ m) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq m).1 = (seq j).1 ∘ ψ := by
    induction hjm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ψ₁, hψ₁, h1⟩ := ih
      exact ⟨ψ₁ ∘ stepθ (m + 1) (seq m).1, hψ₁.comp (hspec (m + 1) (seq m).1).1,
        by change (seq m).1 ∘ stepθ (m + 1) (seq m).1 = _; rw [h1]; rfl⟩
  let δ : ℕ → ℕ := fun k ↦ (seq k).1 k
  have hδ_strict : StrictMono δ := fun a b hab ↦
    let ⟨ψ, hψ, heq⟩ := hφ_subseq a b hab.le
    ((seq a).2 hab).trans_le (((seq a).2.monotone (hψ.id_le b)).trans_eq (congrFun heq b).symm)
  have hδ_tendsto (j : ℕ) (z : E) (hz : z ∈ D j) :
      Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (g j z)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hg_unif j).tendsto_at hz) ε hε
    refine ⟨max j N, fun k hk ↦ ?_⟩
    obtain ⟨ψ, hψ, heq⟩ := hφ_subseq j k (le_of_max_le_left hk)
    exact (congrArg (fun n ↦ dist (h n z) (g j z)) (congrFun heq k)).trans_lt
      (hN (ψ k) ((le_of_max_le_right hk).trans (hψ.id_le k)))
  let f : E → ℂ := fun z ↦ limUnder atTop (fun k ↦ h (δ k) z)
  have hf_eq (j : ℕ) : Set.EqOn f (g j) (D j) := fun z hz ↦ (hδ_tendsto j z hz).limUnder_eq
  have hf_tendsto (z : E) (hz : z ∈ Ω) : Tendsto (fun k ↦ h (δ k) z) atTop (𝓝 (f z)) := by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz); simpa [hf_eq j hzj] using hδ_tendsto j z hzj
  have hf_holo : DifferentiableOn ℂ f Ω := fun z hz ↦ by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hD_union ▸ hz)
    exact (((hg_holo j).differentiableAt ((hD_open j).mem_nhds hzj)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hD_open j).mem_nhds hzj) fun w hw ↦ hf_eq j hw)
      ).differentiableWithinAt
  have hf_cl : MapsTo f Ω (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦
    mem_closedBall_zero_iff.mpr (le_of_tendsto (hf_tendsto z hz).norm
      (Eventually.of_forall fun k ↦ (mem_ball_zero_iff.mp (hh_maps (δ k) hz)).le))
  have hf_vanish (z : E) (hz : z ∈ zs) : f z = 0 := by
    have hlim := hf_tendsto z (hzs_sub hz); simp only [hh_vanish _ z hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hf_ball : MapsTo f Ω (Metric.ball (0 : ℂ) 1) := by
    rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hΩ_open hΩ_conn hf_holo hf_cl with
      hb | ⟨u, hu, heq⟩
    · exact hb
    · exfalso; obtain ⟨s, hs⟩ := hzs_ne
      have : ‖f s‖ = 1 := by rw [heq (hzs_sub hs), Function.const_apply, hu]
      simp [hf_vanish s hs] at this
  have htop : Tendsto (fun k : ℕ ↦ (δ k : ℝ) + 1) atTop atTop := tendsto_atTop_mono
    (fun k : ℕ ↦ (by exact_mod_cast Nat.add_le_add_right (hδ_strict.id_le k) 1 : (k : ℝ) + 1 ≤ _))
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_c : Tendsto (fun k : ℕ ↦ c - 1 / ((δ k : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop)
  refine ⟨f, hf_holo, hf_ball, hf_vanish, le_antisymm
    (le_genCaratheodoryOn hz₀ hf_holo hf_ball hf_vanish)
    (le_of_tendsto_of_tendsto hlim_c (hf_tendsto z₀ hz₀).norm
      (Eventually.of_forall fun k ↦ (hh_norm (δ k)).le))⟩

/-- On a preconnected open domain `Ω` in a finite-dimensional complex normed space, for any
`z₀ ∈ Ω` and nonempty `zs ⊆ Ω`, `genCaratheodoryOn Ω z₀ zs < 1`. -/
theorem genCaratheodoryOn_lt_one_of_isOpen_isPreconnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω)
    {zs : Set E} (hzs_sub : zs ⊆ Ω) (hzs_ne : zs.Nonempty) :
    genCaratheodoryOn Ω z₀ zs < 1 := by
  obtain ⟨f, -, hmaps, -, hnorm⟩ :=
    exists_genCaratheodory_extremal_open hΩ_open hΩ_conn hz₀ hzs_sub hzs_ne
  exact hnorm ▸ mem_ball_zero_iff.mp (hmaps hz₀)

private lemma pickBody_unitDisc_pair_set_eq {α₀ α₁ : ℂ}
    (hα₀ : α₀ ∈ Metric.ball (0 : ℂ) 1) (hα₁ : α₁ ∈ Metric.ball (0 : ℂ) 1) (hne : α₀ ≠ α₁) :
    pickBody (Metric.ball (0 : ℂ) 1) ![α₀, α₁] =
      {w : Fin 2 → ℂ |
        (w 0 ∈ Metric.ball (0 : ℂ) 1 ∧ w 1 ∈ Metric.ball (0 : ℂ) 1 ∧
          TauCeti.pseudoHyperbolicExpr (w 0) (w 1) ≤ TauCeti.pseudoHyperbolicExpr α₀ α₁) ∨
        (‖w 0‖ = 1 ∧ w 1 = w 0)} := by
  have hinj : Function.Injective ![α₀, α₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [hne, hne.symm] at hij ⊢
  have hα : ∀ i : Fin 2, (![α₀, α₁] : Fin 2 → ℂ) i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    fin_cases i <;> assumption
  rw [pickBody_unitDisc_eq_kernelPickBody hα hinj, ← kernelPickBody_normalizedSzegoMatrix_eq hα]
  let K := normalizedSzegoMatrix ![α₀, α₁]
  have hK_pd : K.PosDef := posDef_normalizedSzegoMatrix hα hinj
  have hK01_norm : ‖K 0 1‖ = Real.sqrt (1 - TauCeti.pseudoHyperbolicExpr α₀ α₁ ^ 2) :=
    norm_normalizedSzegoMatrix_apply hα₀ hα₁
  have hph_lt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hα₀ hα₁
  have hK01_ne : K 0 1 ≠ 0 := norm_ne_zero_iff.mp
    (hK01_norm ▸ (Real.sqrt_pos.mpr (by nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg α₀ α₁])).ne')
  ext w
  rw [kernelPickBody_pair_iff hK_pd (normalizedSzegoMatrix_diag (hα 0))
    (normalizedSzegoMatrix_diag (hα 1)) hK01_ne w, hK01_norm, Set.mem_ofPred_eq, or_comm]
  refine or_congr_left (and_congr_right fun hw0 ↦ and_congr_right fun hw1 ↦ ?_)
  have hw_lt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw0 hw1
  have h2 : 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr (w 0) (w 1) ^ 2 := by
    nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (w 0) (w 1)]
  rw [Real.sqrt_le_sqrt_iff h2, sub_le_sub_iff_left,
    sq_le_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) (TauCeti.pseudoHyperbolicExpr_nonneg _ _)]

/-- Any two-point Pick body on `Metric.ball (0 : ℂ) 1` reduces to the canonical normalized pair
`![0, (TauCeti.pseudoHyperbolicExpr α₀ α₁ : ℂ)]`. -/
theorem pickBody_unitDisc_pair_eq {α₀ α₁ : ℂ}
    (hα₀ : α₀ ∈ Metric.ball (0 : ℂ) 1) (hα₁ : α₁ ∈ Metric.ball (0 : ℂ) 1) :
    pickBody (Metric.ball (0 : ℂ) 1) ![α₀, α₁] =
      pickBody (Metric.ball (0 : ℂ) 1) ![0, (TauCeti.pseudoHyperbolicExpr α₀ α₁ : ℂ)] := by
  by_cases hne : α₀ = α₁
  · subst hne; simp only [TauCeti.pseudoHyperbolicExpr_self, Complex.ofReal_zero]
    have hmob := pickBody_unitDisc_moebius hα₀ (α := ![α₀, α₀]) fun i ↦ by fin_cases i <;> exact hα₀
    have hz : (fun i : Fin 2 ↦ (![α₀, α₀] i - α₀) / (1 - starRingEnd ℂ α₀ * ![α₀, α₀] i)) =
        ![0, 0] := by ext i; fin_cases i <;> simp
    rw [hz] at hmob; exact hmob.symm
  · let r := TauCeti.pseudoHyperbolicExpr α₀ α₁
    have hr_pos : 0 < r := lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hα₀ hα₁).not.mpr hne))
    have hr_lt : r < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hα₀ hα₁
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
    rw [pickBody_unitDisc_pair_set_eq hα₀ hα₁ hne,
      pickBody_unitDisc_pair_set_eq (mem_ball_self zero_lt_one) hr_ball
        (Complex.ofReal_ne_zero.mpr hr_pos.ne' |>.symm)]
    simp only [TauCeti.pseudoHyperbolicExpr_zero_left, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, r]

/-- **Explicit two-point Pick body formula**: on a Carathéodory hyperbolic domain `Ω` in a
finite-dimensional complex normed space `E`, for any two distinct points `z₀, z₁ ∈ Ω`,
`PaperLib.Complex.pickBody Ω ![z₀, z₁]` is the union of
`{w ∈ 𝔻² | m(w 0, w 1) ≤ c_Ω*(z₀, z₁)}` and the unimodular diagonal `{![ζ, ζ] | ‖ζ‖ = 1}`. -/
theorem pickBody_pair_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsCaratheodoryHyperbolic Ω) {z₀ z₁ : E}
    (hz₀ : z₀ ∈ Ω) (hz₁ : z₁ ∈ Ω) (hne : z₀ ≠ z₁) :
    pickBody Ω ![z₀, z₁] =
      {w : Fin 2 → ℂ |
        (w 0 ∈ Metric.ball (0 : ℂ) 1 ∧ w 1 ∈ Metric.ball (0 : ℂ) 1 ∧
          TauCeti.pseudoHyperbolicExpr (w 0) (w 1) ≤ caratheodoryDistOn Ω z₀ z₁) ∨
        (‖w 0‖ = 1 ∧ w 1 = w 0)} := by
  ext w; rw [mem_pickBody_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hmaps, hfz⟩
    have hfz0 : f z₀ = w 0 := hfz 0; have hfz1 : f z₁ = w 1 := hfz 1
    rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hΩ.isOpen hΩ.isPreconnected hf hmaps with
      hball | ⟨c, hc, heq⟩
    · refine Or.inl ⟨hfz0 ▸ hball hz₀, hfz1 ▸ hball hz₁, ?_⟩
      simpa only [hfz0, hfz1] using le_caratheodoryDistOn hz₀ hz₁ hf hball
    · have hw0 : w 0 = c := by rw [← hfz0, heq hz₀]; rfl
      have hw1 : w 1 = c := by rw [← hfz1, heq hz₁]; rfl
      exact Or.inr ⟨hw0 ▸ hc, hw1.trans hw0.symm⟩
  · rintro (⟨hw0, hw1, hle⟩ | ⟨hw0_eq, hw1_eq⟩)
    · let r := caratheodoryDistOn Ω z₀ z₁
      have hr_pos := hΩ.caratheodoryDistOn_pos hz₀ hz₁ hne
      have hr_lt := hΩ.caratheodoryDistOn_lt_one hz₀ hz₁
      obtain ⟨g₀, hg₀_diff, hg₀_ball, hg₀0, hg₀1⟩ :=
        exists_caratheodory_extremal_open hΩ.isOpen hΩ.isPreconnected hz₁ hz₀
      rw [caratheodoryDistOn_comm] at hg₀1
      let u : ℂ := starRingEnd ℂ (g₀ z₁) / (r : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_conj, hg₀1, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          div_self hr_pos.ne']
      let g : E → ℂ := fun z ↦ u * g₀ z
      have hg_ball : MapsTo g Ω (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.mp (hg₀_ball hz)
      have hgz1 : g z₁ = (r : ℂ) := by
        dsimp only [g, u]
        rw [div_mul_eq_mul_div, Complex.conj_mul', hg₀1, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
      have hw_disc : w ∈ pickBody (Metric.ball (0 : ℂ) 1) ![0, (r : ℂ)] := by
        rw [pickBody_unitDisc_pair_set_eq (mem_ball_self zero_lt_one) hr_ball
          (Complex.ofReal_ne_zero.mpr hr_pos.ne' |>.symm), Set.mem_ofPred_eq]
        refine Or.inl ⟨hw0, hw1, ?_⟩
        rwa [TauCeti.pseudoHyperbolicExpr_zero_left, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      obtain ⟨h, hh_diff, hh_maps, hhz⟩ := mem_pickBody_iff.mp hw_disc
      refine ⟨h ∘ g, hh_diff.comp (hg₀_diff.const_mul u) hg_ball, hh_maps.comp hg_ball, fun i ↦ ?_⟩
      fin_cases i
      · simpa [g, hg₀0] using hhz 0
      · simpa [hgz1] using hhz 1
    · refine ⟨fun _ ↦ w 0, differentiableOn_const (w 0),
        fun _ _ ↦ by rw [mem_closedBall_zero_iff, hw0_eq], fun i ↦ ?_⟩
      fin_cases i <;> simp [hw1_eq]

/-- **Model-disc comparison for two-point Pick bodies**: if `α₀, α₁ ∈ Metric.ball (0 : ℂ) 1`
satisfy `TauCeti.pseudoHyperbolicExpr α₀ α₁ = caratheodoryDistOn Ω z₀ z₁` for distinct points
`z₀, z₁` of a Carathéodory hyperbolic domain `Ω`, then
`pickBody Ω ![z₀, z₁] = pickBody (Metric.ball (0 : ℂ) 1) ![α₀, α₁]`. -/
theorem pickBody_pair_eq_pickBody_unitDisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsCaratheodoryHyperbolic Ω) {z₀ z₁ : E}
    (hz₀ : z₀ ∈ Ω) (hz₁ : z₁ ∈ Ω) (hne : z₀ ≠ z₁) {α₀ α₁ : ℂ}
    (hα₀ : α₀ ∈ Metric.ball (0 : ℂ) 1) (hα₁ : α₁ ∈ Metric.ball (0 : ℂ) 1)
    (hdist : TauCeti.pseudoHyperbolicExpr α₀ α₁ = caratheodoryDistOn Ω z₀ z₁) :
    pickBody Ω ![z₀, z₁] = pickBody (Metric.ball (0 : ℂ) 1) ![α₀, α₁] := by
  have hα_ne : α₀ ≠ α₁ := fun heq ↦ lt_irrefl (0 : ℝ) (by
    have hpos := hΩ.caratheodoryDistOn_pos hz₀ hz₁ hne
    rwa [← hdist, heq, TauCeti.pseudoHyperbolicExpr_self] at hpos)
  rw [pickBody_pair_eq hΩ hz₀ hz₁ hne, pickBody_unitDisc_pair_set_eq hα₀ hα₁ hα_ne, hdist]

/-- **Interior-disc frontier characterization of two-point Pick bodies**: for
`w₀, w₁ ∈ Metric.ball (0 : ℂ) 1` and distinct points `z₀, z₁` of a Carathéodory hyperbolic domain
`Ω`, `![w₀, w₁] ∈ frontier (pickBody Ω ![z₀, z₁])` holds if and only if
`TauCeti.pseudoHyperbolicExpr w₀ w₁ = caratheodoryDistOn Ω z₀ z₁`. -/
theorem mem_frontier_pickBody_pair_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsCaratheodoryHyperbolic Ω)
    {z₀ z₁ : E} (hz₀ : z₀ ∈ Ω) (hz₁ : z₁ ∈ Ω) (hne : z₀ ≠ z₁) {w₀ w₁ : ℂ}
    (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1) :
    ![w₀, w₁] ∈ frontier (pickBody Ω ![z₀, z₁]) ↔
      TauCeti.pseudoHyperbolicExpr w₀ w₁ = caratheodoryDistOn Ω z₀ z₁ := by
  let S := pickBody Ω ![z₀, z₁]
  have hclosed : IsClosed S := isClosed_pickBody hΩ.isOpen fun i ↦ by fin_cases i <;> assumption
  let r := caratheodoryDistOn Ω z₀ z₁
  have hr_pos := hΩ.caratheodoryDistOn_pos hz₀ hz₁ hne
  have hr_lt := hΩ.caratheodoryDistOn_lt_one hz₀ hz₁
  have hw0_lt := mem_ball_zero_iff.mp hw₀; have hw1_lt := mem_ball_zero_iff.mp hw₁
  rw [frontier, hclosed.closure_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hmem, hnot_int⟩
    have hmem' := hmem
    rw [show S = pickBody Ω ![z₀, z₁] from rfl, pickBody_pair_eq hΩ hz₀ hz₁ hne,
      Set.mem_ofPred_eq] at hmem'
    have hle : TauCeti.pseudoHyperbolicExpr w₀ w₁ ≤ r := hmem'.elim
      (fun h ↦ h.2.2) (fun ⟨h1, _⟩ ↦ False.elim (by have : ‖w₀‖ = 1 := h1; linarith))
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · exfalso; apply hnot_int
      let U : Set (Fin 2 → ℂ) := {w | w 0 ∈ Metric.ball (0 : ℂ) 1 ∧
        w 1 ∈ Metric.ball (0 : ℂ) 1 ∧ TauCeti.pseudoHyperbolicExpr (w 0) (w 1) < r}
      have hU_sub : U ⊆ S := fun w hwU ↦ by
        rw [show S = pickBody Ω ![z₀, z₁] from rfl, pickBody_pair_eq hΩ hz₀ hz₁ hne,
          Set.mem_ofPred_eq]
        exact Or.inl ⟨hwU.1, hwU.2.1, hwU.2.2.le⟩
      have hb0 : {w : Fin 2 → ℂ | w 0 ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝 ![w₀, w₁] :=
        (isOpen_ball.preimage (continuous_apply 0)).mem_nhds hw₀
      have hb1 : {w : Fin 2 → ℂ | w 1 ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝 ![w₀, w₁] :=
        (isOpen_ball.preimage (continuous_apply 1)).mem_nhds hw₁
      have hcont_ph : ContinuousAt (fun w : Fin 2 → ℂ ↦
          TauCeti.pseudoHyperbolicExpr (w 0) (w 1)) ![w₀, w₁] := by
        simp only [TauCeti.pseudoHyperbolicExpr_def]
        refine ContinuousAt.norm (((continuous_apply 0).sub (continuous_apply 1)).continuousAt.div
          ?_ (by simpa using TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw₀ hw₁))
        exact continuousAt_const.sub ((Complex.continuous_conj.comp (continuous_apply 1)).mul
          (continuous_apply 0)).continuousAt
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (Filter.inter_mem hb0 (Filter.inter_mem hb1 (hcont_ph.eventually (gt_mem_nhds hlt))))
        hU_sub)
  · intro heq
    have hmem : ![w₀, w₁] ∈ S := by
      rw [show S = pickBody Ω ![z₀, z₁] from rfl, pickBody_pair_eq hΩ hz₀ hz₁ hne,
        Set.mem_ofPred_eq]
      exact Or.inl ⟨hw₀, hw₁, heq.le⟩
    refine ⟨hmem, fun hint ↦ ?_⟩
    let u : ℂ := discMoebius w₀ w₁
    have hu_norm : ‖u‖ = r := by
      rw [show ‖u‖ = TauCeti.pseudoHyperbolicExpr w₁ w₀ from
        (TauCeti.pseudoHyperbolicExpr_def w₁ w₀).symm, TauCeti.pseudoHyperbolicExpr_comm, heq]
    let γ : ℝ → (Fin 2 → ℂ) := fun t ↦ ![w₀, discMoebius (-w₀) ((t : ℂ) * u)]
    have hγ1 : γ 1 = ![w₀, w₁] := by
      ext i; fin_cases i; · rfl
      · change discMoebius (-w₀) ((1 : ℂ) * u) = w₁
        rw [one_mul]; exact discMoebius_leftInv_closedBall hw0_lt hw1_lt.le
    have hγ_cont : ContinuousAt γ 1 := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      fin_cases i; · exact continuousAt_const
      · change ContinuousAt (fun t : ℝ ↦ discMoebius (-w₀) ((t : ℂ) * u)) 1
        simp only [discMoebius, map_neg, neg_mul, sub_neg_eq_add]
        have hden1 : 1 + starRingEnd ℂ w₀ * ((1 : ℂ) * u) ≠ 0 := by
          rw [one_mul]
          have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (by rw [hu_norm]; exact hr_lt.le) (show ‖-w₀‖ < 1 by simpa using hw0_lt)
          simpa [map_neg, neg_mul, sub_neg_eq_add] using h
        exact ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).add
          continuousAt_const).div (continuousAt_const.add (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))) hden1
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t ∧ t * r < 1 := by
      filter_upwards [Ioo_mem_nhdsGT ((one_lt_div hr_pos).mpr hr_lt)] with t ht
      exact ⟨ht.1, (lt_div_iff₀ hr_pos).mp ht.2⟩
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 1, γ t ∈ S :=
      hγ_cont.continuousWithinAt.eventually (hγ1.symm ▸ mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨t, ⟨ht_gt, htr_lt⟩, hγt_mem⟩ := (h1.and h2).exists
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt
    rw [show S = pickBody Ω ![z₀, z₁] from rfl, pickBody_pair_eq hΩ hz₀ hz₁ hne,
      Set.mem_ofPred_eq] at hγt_mem
    have hle_t : TauCeti.pseudoHyperbolicExpr w₀ (discMoebius (-w₀) ((t : ℂ) * u)) ≤ r :=
      hγt_mem.elim (fun h ↦ h.2.2) (fun ⟨h1, _⟩ ↦ False.elim (by have : ‖w₀‖ = 1 := h1; linarith))
    have htu_ball : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm]
      exact htr_lt
    have hnw0 : ‖-w₀‖ < 1 := by simpa using hw0_lt
    have hγt1_ball : discMoebius (-w₀) ((t : ℂ) * u) ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw0 htu_ball
    have hinv_tu : discMoebius w₀ (discMoebius (-w₀) ((t : ℂ) * u)) = (t : ℂ) * u := by
      simpa using discMoebius_leftInv_closedBall hnw0 (mem_ball_zero_iff.mp htu_ball).le
    have hm_eq : TauCeti.pseudoHyperbolicExpr w₀ (discMoebius (-w₀) ((t : ℂ) * u)) = t * r := by
      rw [← pseudoHyperbolicExpr_unitBallMobius hw₀ hw₀ hγt1_ball, unitBallMobius_self,
        TauCeti.pseudoHyperbolicExpr_zero_left, unitBallMobius_complex_eq, norm_neg]
      change ‖discMoebius w₀ (discMoebius (-w₀) ((t : ℂ) * u))‖ = t * r
      rw [hinv_tu, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm]
    nlinarith

/-- **Coordinate-axis membership in `PaperLib.Complex.pickBody`**: on a preconnected open domain
`Ω` in a finite-dimensional complex normed space `E`, when `z : ι → E` lies in `Ω` and
`∃ j, j ≠ i₀`, `Pi.single i₀ μ ∈ pickBody Ω z` holds if and only if
`‖μ‖ ≤ genCaratheodoryOn Ω (z i₀) (z '' {j | j ≠ i₀})`. -/
theorem single_mem_pickBody_iff_norm_le_genCaratheodoryOn {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [DecidableEq ι]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {z : ι → E}
    (hz : ∀ i, z i ∈ Ω) {i₀ : ι} (hne : ∃ j, j ≠ i₀) (μ : ℂ) :
    Pi.single i₀ μ ∈ pickBody Ω z ↔
      ‖μ‖ ≤ genCaratheodoryOn Ω (z i₀) (z '' {j | j ≠ i₀}) := by
  let zs : Set E := z '' {j | j ≠ i₀}
  constructor
  · intro h
    obtain ⟨f, hf, hmaps, hfz⟩ := mem_pickBody_iff.mp h
    obtain ⟨j₀, hj₀⟩ := hne
    have hfj0 : f (z j₀) = 0 := by simpa [hj₀] using hfz j₀
    have hf_ball : MapsTo f Ω (Metric.ball (0 : ℂ) 1) := by
      rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hΩ_open hΩ_conn hf hmaps with
        hb | ⟨c, hc, heq⟩
      · exact hb
      · exfalso; have : ‖f (z j₀)‖ = 1 := by rw [heq (hz j₀), Function.const_apply, hc]
        simp [hfj0] at this
    have hvanish : ∀ x ∈ zs, f x = 0 := by
      rintro _ ⟨j, hj, rfl⟩; simpa [Set.mem_ofPred_eq.mp hj] using hfz j
    have hfi0 : f (z i₀) = μ := by simpa using hfz i₀
    exact hfi0 ▸ le_genCaratheodoryOn (hz i₀) hf hf_ball hvanish
  · intro hle
    by_cases hμ0 : μ = 0
    · subst hμ0; simpa using zero_mem_pickBody Ω z
    · obtain ⟨j₀, hj₀⟩ := hne
      obtain ⟨g, hg_diff, hg_ball, hg_vanish, hg_norm⟩ :=
        exists_genCaratheodory_extremal_open hΩ_open hΩ_conn (hz i₀) (zs := zs)
          (by rintro _ ⟨j, -, rfl⟩; exact hz j) ⟨z j₀, j₀, hj₀, rfl⟩
      have hg_pos : 0 < ‖g (z i₀)‖ := (norm_pos_iff.mpr hμ0).trans_le (hle.trans_eq hg_norm.symm)
      let c : ℂ := μ / g (z i₀)
      have hc_le : ‖c‖ ≤ 1 := by rw [norm_div, div_le_one hg_pos, hg_norm]; exact hle
      refine mem_pickBody_iff.mpr
        ⟨fun x ↦ c * g x, hg_diff.const_mul c, fun x hx ↦ ?_, fun j ↦ ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans
          (mem_ball_zero_iff.mp (hg_ball hx)).le
      · by_cases hji : j = i₀
        · subst hji; simp [c, div_mul_cancel₀ _ (norm_ne_zero_iff.mp hg_pos.ne')]
        · simp [hji, hg_vanish (z j) ⟨j, hji, rfl⟩]

/-- **Last-coordinate axis membership in `PaperLib.Complex.pickBody`**: for `n + 2` nodes `z` in a
preconnected open domain `Ω ⊆ E` (`[FiniteDimensional ℂ E]`),
`Pi.single (Fin.last (n + 1)) μ ∈ pickBody Ω z` holds if and only if
`‖μ‖ ≤ genCaratheodoryOn Ω (z (Fin.last (n + 1))) (z '' {i | i ≠ Fin.last (n + 1)})`. -/
theorem snoc_zero_mem_pickBody_iff_norm_le_genCaratheodoryOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) {n : ℕ}
    {z : Fin (n + 2) → E} (hz : ∀ i, z i ∈ Ω) (μ : ℂ) :
    Pi.single (Fin.last (n + 1)) μ ∈ pickBody Ω z ↔
      ‖μ‖ ≤ genCaratheodoryOn Ω (z (Fin.last (n + 1))) (z '' {i | i ≠ Fin.last (n + 1)}) :=
  single_mem_pickBody_iff_norm_le_genCaratheodoryOn hΩ_open hΩ_conn hz
    ⟨0, fun h ↦ by simp [Fin.ext_iff] at h⟩ μ

/-- Concrete non-vacuity witness at `![0, 1/2]` in `Metric.ball (0 : ℂ) 1`:
`PaperLib.Complex.szegoKernelMatrix ![0, 1/2]` is positive definite, `![0, 1/4]` lies in
`PaperLib.Complex.pickBody (Metric.ball (0 : ℂ) 1) ![0, 1/2]`, and `![0, 3/4]` does not. -/
private theorem szegoKernelMatrix_zero_half_witness :
    (szegoKernelMatrix ![0, (1 / 2 : ℂ)]).PosDef ∧
      (![0, (1 / 4 : ℂ)] : Fin 2 → ℂ) ∈
        pickBody (Metric.ball (0 : ℂ) 1) ![0, (1 / 2 : ℂ)] ∧
      (![0, (3 / 4 : ℂ)] : Fin 2 → ℂ) ∉
        pickBody (Metric.ball (0 : ℂ) 1) ![0, (1 / 2 : ℂ)] := by
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhalf_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hα : ∀ i : Fin 2, (![0, (1 / 2 : ℂ)] : Fin 2 → ℂ) i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    fin_cases i <;> assumption
  have hinj : Function.Injective (![0, (1 / 2 : ℂ)] : Fin 2 → ℂ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨posDef_szegoKernelMatrix hα hinj, ?_, ?_⟩
  · rw [pickBody_unitDisc_pair_set_eq h0_ball hhalf_ball (by norm_num), Set.mem_ofPred_eq]
    refine Or.inl ⟨h0_ball, by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num, ?_⟩
    simp [TauCeti.pseudoHyperbolicExpr_zero_left]; norm_num
  · rw [pickBody_unitDisc_pair_set_eq h0_ball hhalf_ball (by norm_num), Set.mem_ofPred_eq]
    rintro (⟨-, -, hle⟩ | ⟨h1, -⟩)
    · simp [TauCeti.pseudoHyperbolicExpr_zero_left] at hle; norm_num at hle
    · simp at h1

end TwoPointAndAxis

end PaperLib.Complex
