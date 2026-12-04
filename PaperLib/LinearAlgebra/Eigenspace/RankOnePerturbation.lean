module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Eigenvalue Disjointness Under Rank-One Matrix Perturbations

This module establishes spectral disjointness criteria for finite square matrices under rank-one
outer-product perturbations $B + c \, u v^{\mathsf{T}}$ and $B + c \, u v^*$.

## Main Results

* `Matrix.finrank_eigenspace_conjTranspose_star`: The geometric multiplicity of $\overline{\mu}$
  as an eigenvalue of the conjugate transpose $A^*$ equals the geometric multiplicity of $\mu$ as
  an eigenvalue of $A$ over $\mathbb{C}$.
* `Matrix.ne_eigenvalue_of_add_smul_vecMulVec`: If $y$ satisfies $B^* y = \overline{\mu} y$,
  $x$ is a right eigenvector of $B + c \, u v^{\mathsf{T}}$ for $\nu$ with $c \neq 0$, and both
  $y^* u \neq 0$ and $v^{\mathsf{T}} x \neq 0$, then $\mu \neq \nu$.
* `Matrix.ne_eigenvalue_of_rankOne_perturbation`: Specialization of
  `Matrix.ne_eigenvalue_of_add_smul_vecMulVec` to signed rank-one updates $B + c \, u v^*$ with
  $c \in \{1, -1\}$.
* `Matrix.ne_eigenvalue_of_rankOne_perturbation_of_finrank_eq_one`: Over $\mathbb{C}$, if $\mu$ is
  an eigenvalue of $B$ of geometric multiplicity $1$ and $\nu$ is an eigenvalue of
  $B + c \, u v^*$ ($c \in \{1, -1\}$) of geometric multiplicity $1$ such that $u$ is non-orthogonal
  to every nonzero eigenvector of $B^*$ for $\overline{\mu}$ and $v$ is non-orthogonal to every
  nonzero eigenvector of $B + c \, u v^*$ for $\nu$, then $\mu \neq \nu$.
-/

public section

namespace Matrix

private lemma finrank_ker_toLin'_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.ker Mᴴ.toLin') = Module.finrank ℂ (LinearMap.ker M.toLin') := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have h1 := LinearMap.finrank_range_add_finrank_ker Mᴴ.toLin'
  have h2 := LinearMap.finrank_range_add_finrank_ker M.toLin'
  have hr1 : Mᴴ.rank = Module.finrank ℂ (LinearMap.range Mᴴ.toLin') :=
    Mᴴ.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
  have hr2 : M.rank = Module.finrank ℂ (LinearMap.range M.toLin') :=
    M.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
  rw [← hr1, rank_conjTranspose, hr2] at h1
  omega

private lemma eigenspace_toLin'_eq_ker {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Module.End.eigenspace B.toLin' lam =
      LinearMap.ker (B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) lam).toLin' := by
  ext x
  simp [toLin'_apply, Algebra.algebraMap_eq_smul_one, sub_eq_zero]

/-- Over `ℂ`, the geometric multiplicity of `star μ` as an eigenvalue of `Aᴴ` equals the geometric
multiplicity of `μ` as an eigenvalue of `A`. -/
theorem finrank_eigenspace_conjTranspose_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace Aᴴ.toLin' (star μ)) =
      Module.finrank ℂ (Module.End.eigenspace A.toLin' μ) := by
  let M : Matrix (Fin n) (Fin n) ℂ := A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ
  have hMH : Mᴴ = Aᴴ - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (star μ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [M, Algebra.algebraMap_eq_smul_one, hij, eq_comm]
  rw [eigenspace_toLin'_eq_ker Aᴴ (star μ), eigenspace_toLin'_eq_ker A μ, ← hMH]
  exact finrank_ker_toLin'_conjTranspose M

private lemma dotProduct_star_mulVec_of_conjTranspose {n : ℕ} {R : Type*} [CommRing R] [StarRing R]
    {B : Matrix (Fin n) (Fin n) R} {μ : R} {y : Fin n → R} (hy : Bᴴ *ᵥ y = star μ • y)
    (x : Fin n → R) :
    (star y) ⬝ᵥ (B *ᵥ x) = μ * ((star y) ⬝ᵥ x) := by
  have hrow : ∀ j : Fin n, ∑ i : Fin n, B i j * star (y i) = μ * star (y j) := by
    intro j
    have hj := congrFun hy j
    simp only [mulVec, dotProduct, conjTranspose_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hstar := congrArg star hj
    simp only [star_sum, star_mul', star_star] at hstar
    simpa [mul_comm] using hstar
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ i : Fin n, star (y i) * (B i j * x j)
        = (∑ i : Fin n, B i j * star (y i)) * x j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (μ * star (y j)) * x j := by rw [hrow j]
    _ = μ * (star (y j) * x j) := by ring

private lemma dotProduct_vecMulVec_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (w u v x : Fin n → R) :
    w ⬝ᵥ (vecMulVec u v *ᵥ x) = (w ⬝ᵥ u) * (v ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- If `y` satisfies `Bᴴ *ᵥ y = star μ • y` and `x` is a `ν`-eigenvector of the rank-one update
`B + c • vecMulVec u v` with `c ≠ 0`, `star y ⬝ᵥ u ≠ 0`, and `v ⬝ᵥ x ≠ 0`, then `μ ≠ ν`. -/
theorem ne_eigenvalue_of_add_smul_vecMulVec {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [StarRing R] {B : Matrix (Fin n) (Fin n) R} {μ ν c : R} {y x u v : Fin n → R}
    (hc : c ≠ 0) (hy : Bᴴ *ᵥ y = star μ • y)
    (hx : (B + c • vecMulVec u v) *ᵥ x = ν • x)
    (hyu : (star y) ⬝ᵥ u ≠ 0) (hvx : v ⬝ᵥ x ≠ 0) :
    μ ≠ ν := by
  intro hμν
  have h1 : (star y) ⬝ᵥ ((B + c • vecMulVec u v) *ᵥ x) = ν * ((star y) ⬝ᵥ x) := by
    rw [hx, dotProduct_smul, smul_eq_mul]
  have h2 : (star y) ⬝ᵥ ((B + c • vecMulVec u v) *ᵥ x) =
      μ * ((star y) ⬝ᵥ x) + c * (((star y) ⬝ᵥ u) * (v ⬝ᵥ x)) := by
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_star_mulVec_of_conjTranspose hy x, dotProduct_vecMulVec_mulVec]
  have hzero : c * (((star y) ⬝ᵥ u) * (v ⬝ᵥ x)) = 0 := by
    rw [h1, hμν] at h2
    exact add_eq_left.mp h2.symm
  exact mul_ne_zero hc (mul_ne_zero hyu hvx) hzero

/-- Specialization of `Matrix.ne_eigenvalue_of_add_smul_vecMulVec` to rank-one updates of the form
`B + c • vecMulVec u (star v)` with `c ∈ {1, -1}`. -/
theorem ne_eigenvalue_of_rankOne_perturbation {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [StarRing R] {B : Matrix (Fin n) (Fin n) R} {μ ν c : R} {y x u v : Fin n → R}
    (hc : c = 1 ∨ c = -1) (hy : Bᴴ *ᵥ y = star μ • y)
    (hx : (B + c • vecMulVec u (star v)) *ᵥ x = ν • x)
    (hyu : (star y) ⬝ᵥ u ≠ 0) (hvx : (star v) ⬝ᵥ x ≠ 0) :
    μ ≠ ν := by
  have hc0 : c ≠ 0 := by
    rcases hc with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  exact ne_eigenvalue_of_add_smul_vecMulVec hc0 hy hx hyu hvx

/-- Over `ℂ`, if `μ` has geometric multiplicity `1` for `B` and `ν` has geometric multiplicity `1`
for `B + c • vecMulVec u (star v)` (`c ∈ {1, -1}`), and `u` (resp. `v`) is non-orthogonal to every
nonzero eigenvector of `Bᴴ` for `star μ` (resp. of `B + c • vecMulVec u (star v)` for `ν`), then
`μ ≠ ν`. -/
theorem ne_eigenvalue_of_rankOne_perturbation_of_finrank_eq_one {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} {μ ν c : ℂ} {u v : Fin n → ℂ}
    (hc : c = 1 ∨ c = -1)
    (hgeomB : Module.finrank ℂ (Module.End.eigenspace B.toLin' μ) = 1)
    (hgeomP : Module.finrank ℂ (Module.End.eigenspace (B + c • vecMulVec u (star v)).toLin' ν) = 1)
    (hyu : ∀ y : Fin n → ℂ, Bᴴ *ᵥ y = star μ • y → y ≠ 0 → (star y) ⬝ᵥ u ≠ 0)
    (hvx : ∀ x : Fin n → ℂ, (B + c • vecMulVec u (star v)) *ᵥ x = ν • x → x ≠ 0 →
      (star v) ⬝ᵥ x ≠ 0) :
    μ ≠ ν := by
  have hposB : 0 < Module.finrank ℂ (Module.End.eigenspace Bᴴ.toLin' (star μ)) := by
    rw [finrank_eigenspace_conjTranspose_star, hgeomB]
    exact Nat.zero_lt_one
  have hposP : 0 < Module.finrank ℂ
      (Module.End.eigenspace (B + c • vecMulVec u (star v)).toLin' ν) := by
    rw [hgeomP]
    exact Nat.zero_lt_one
  have hntB : Nontrivial (Module.End.eigenspace Bᴴ.toLin' (star μ)) :=
    Module.finrank_pos_iff.mp hposB
  have hntP : Nontrivial (Module.End.eigenspace (B + c • vecMulVec u (star v)).toLin' ν) :=
    Module.finrank_pos_iff.mp hposP
  obtain ⟨⟨y, hy_mem⟩, hy_ne⟩ := exists_ne (0 : Module.End.eigenspace Bᴴ.toLin' (star μ))
  obtain ⟨⟨x, hx_mem⟩, hx_ne⟩ :=
    exists_ne (0 : Module.End.eigenspace (B + c • vecMulVec u (star v)).toLin' ν)
  have hy0 : y ≠ 0 := fun h ↦ hy_ne (Subtype.ext h)
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have hy : Bᴴ *ᵥ y = star μ • y := by
    simpa [Module.End.mem_eigenspace_iff, toLin'_apply] using hy_mem
  have hx : (B + c • vecMulVec u (star v)) *ᵥ x = ν • x := by
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hx_mem
    exact hx_mem
  exact ne_eigenvalue_of_rankOne_perturbation hc hy hx (hyu y hy hy0) (hvx x hx hx0)

end Matrix
