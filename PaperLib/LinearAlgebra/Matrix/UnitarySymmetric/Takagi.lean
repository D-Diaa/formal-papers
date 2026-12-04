module

public import PaperLib.LinearAlgebra.Matrix.UnitarySymmetric.Completion
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.SingularValues

/-!
# The Autonne–Takagi Factorization and Symmetrized Outer-Product Alignment

Constructive proof of the Autonne–Takagi factorization `A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ`
for any complex symmetric matrix `A : Matrix ι ι ℂ` (`A.IsSymm`), identification of the sorted
Takagi diagonal entries on `Fin n` with the operator singular values
`(toEuclideanLin A).singularValues`, factorization characterizations of complex unitary symmetric
matrices `IsUnitarySymm S` as `S = Q * Qᵀ` (`Q ∈ unitaryGroup ι ℂ`) and as
`S = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ` (`V ∈ orthogonalGroup ι ℝ`,
`∀ i, ‖d i‖ = 1`), and the symmetrized rank-2 outer-product Takagi alignment theorem for
`symmOuterAdd u v = u v^* + (u v^*)ᵀ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.symmOuterAdd`: symmetrized rank-2 outer-product matrix
  `vecMulVec u (star v) + (vecMulVec u (star v))ᵀ`.

## Main results

- `PaperLib.Matrix.IsSymm.inner_toLp_mulVec_star_eq`: fundamental antilinear symmetry identity
  `⟪WithLp.toLp 2 (A *ᵥ star u.ofLp), v⟫_ℂ = ⟪WithLp.toLp 2 (A *ᵥ star v.ofLp), u⟫_ℂ` for a
  complex symmetric matrix `A`.
- `PaperLib.Matrix.IsSymm.exists_unit_takagi_vec_fin_succ`: single-step Takagi unit vector lemma on
  `Fin (N + 1)` producing `q : EuclideanSpace ℂ (Fin (N + 1))` and `σ ≥ 0` with `‖q‖ = 1` and
  `A *ᵥ star q.ofLp = (σ : ℂ) • q.ofLp`.
- `PaperLib.Matrix.IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin`,
  `PaperLib.Matrix.IsSymm.exists_unitary_mul_diagonal_singularValues_mul_transpose_fin`,
  `PaperLib.Matrix.IsSymm.exists_unitary_mul_diagonal_mul_transpose`: the Autonne–Takagi
  factorization on `Fin n` (with nonincreasing diagonal identified with
  `(toEuclideanLin A).singularValues`) and on an arbitrary finite index type `ι`.
- `PaperLib.Matrix.IsUnitarySymm.exists_unitaryGroup_mul_transpose_self`,
  `PaperLib.Matrix.isUnitarySymm_iff_exists_unitaryGroup_mul_transpose_self`: characterization
  `IsUnitarySymm S ↔ ∃ Q ∈ unitaryGroup ι ℂ, S = Q * Qᵀ`.
- `PaperLib.Matrix.isUnitarySymm_of_orthogonalGroup_mul_diagonal_mul_transpose`,
  `PaperLib.Matrix.exists_unitaryGroup_mul_transpose_self_of_orthogonalGroup_mul_diagonal`,
  `PaperLib.Matrix.IsUnitarySymm.exists_orthogonalGroup_mul_diagonal_mul_transpose`,
  `PaperLib.Matrix.isUnitarySymm_iff_exists_orthogonalGroup_mul_diagonal_mul_transpose`:
  real-orthogonal and unit-modulus diagonal factorization characterization of
  `PaperLib.Matrix.IsUnitarySymm`.
- `PaperLib.Matrix.symmOuterAdd_apply`, `PaperLib.Matrix.transpose_symmOuterAdd`,
  `PaperLib.Matrix.isSymm_symmOuterAdd`,
  `PaperLib.Matrix.conjTranspose_mul_symmOuterAdd_mul_map_star`,
  `PaperLib.Matrix.symmOuterAdd_takagi_transformed_eq_diagonal`,
  `PaperLib.Matrix.symmOuterAdd_takagi_norm_eq`, `PaperLib.Matrix.symmOuterAdd_takagi_sigma_eq`,
  `PaperLib.Matrix.symmOuterAdd_takagi_mul_star_eq`,
  `PaperLib.Matrix.symmOuterAdd_takagi_sum_sigma`,
  `PaperLib.Matrix.symmOuterAdd_takagi_trace_diagonal`,
  `PaperLib.Matrix.symmOuterAdd_takagi_inner_eq_one`,
  `PaperLib.Matrix.symmOuterAdd_takagi_transformed_vec_eq`,
  `PaperLib.Matrix.symmOuterAdd_takagi_mulVec_eq`,
  `PaperLib.Matrix.symmOuterAdd_takagi_inner_mul_transpose_self_eq_one`,
  `PaperLib.Matrix.symmOuterAdd_takagi_dotProduct_mul_transpose_self_eq_one`,
  `PaperLib.Matrix.exists_unitaryGroup_symmOuterAdd_alignment`: symmetrized rank-2 outer-product
  Takagi alignment API.

## References

- T. Takagi, *On an Algebraic Problem Related to an Analytic Theorem of Carathéodory and Fejér and
  on an Allied Theorem of Landau*, Jpn. J. Math. 1 (1924), 83–93, DOI: `10.4099/jjm1924.1.0_83`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI: `10.1017/cbo9780511840371`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Single-Step Takagi Vector Lemma and the Autonne–Takagi Factorization -/

section AutonneTakagi

/-- Fundamental symmetry identity for the antilinear operator `u ↦ A *ᵥ star u` associated with a
complex symmetric matrix `A : Matrix ι ι ℂ` (`Aᵀ = A`):
`⟪WithLp.toLp 2 (A *ᵥ star u.ofLp), v⟫_ℂ = ⟪WithLp.toLp 2 (A *ᵥ star v.ofLp), u⟫_ℂ`. -/
theorem IsSymm.inner_toLp_mulVec_star_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsSymm) (u v : EuclideanSpace ℂ ι) :
    ⟪WithLp.toLp 2 (A *ᵥ star u.ofLp), v⟫_ℂ = ⟪WithLp.toLp 2 (A *ᵥ star v.ofLp), u⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mulVec, dotProduct, Pi.star_apply,
    ← Complex.star_def, star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := hA.apply i j
  rw [hij]
  ring

private lemma IsSymm.conjTranspose_eq_map_star {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsSymm) :
    Aᴴ = A.map star := by
  change (Aᵀ).map star = A.map star
  rw [hA.eq]

private lemma IsSymm.conjTranspose_mulVec_eq_star_mulVec_star {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsSymm) (v : ι → ℂ) :
    Aᴴ *ᵥ v = star (A *ᵥ star v) := by
  rw [IsSymm.conjTranspose_eq_map_star hA]
  ext i
  simp [mulVec, dotProduct]

private lemma conjTranspose_mul_mul_map_star_isSymm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsSymm) (U : Matrix ι ι ℂ) :
    (Uᴴ * A * U.map star).IsSymm := by
  ext i j
  simp only [transpose_apply, _root_.Matrix.mul_apply, conjTranspose_apply, map_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hA.apply k l]
  ring

private lemma map_star_mul_transpose_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    U.map star * Uᵀ = 1 := by
  have h1 : (U * Uᴴ)ᵀ = (1 : Matrix ι ι ℂ)ᵀ :=
    congrArg _root_.Matrix.transpose
      (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU)
  simpa only [transpose_mul, conjTranspose_transpose, transpose_one] using h1

private lemma transpose_mul_map_star_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    Uᵀ * U.map star = 1 := by
  have h1 : (Uᴴ * U)ᵀ = (1 : Matrix ι ι ℂ)ᵀ :=
    congrArg _root_.Matrix.transpose
      (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU)
  simpa only [transpose_mul, conjTranspose_transpose, transpose_one] using h1

/-- Single-step Takagi unit vector lemma on `Fin (N + 1)`: every complex symmetric matrix
`A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ` admits a unit vector
`q : EuclideanSpace ℂ (Fin (N + 1))` and a nonnegative real scalar `σ ≥ 0` such that
`A *ᵥ star q.ofLp = (σ : ℂ) • q.ofLp`. -/
theorem IsSymm.exists_unit_takagi_vec_fin_succ {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hA : A.IsSymm) :
    ∃ (q : EuclideanSpace ℂ (Fin (N + 1))) (σ : ℝ),
      0 ≤ σ ∧ ‖q‖ = 1 ∧ A *ᵥ star q.ofLp = (σ : ℂ) • q.ofLp := by
  have hH : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  let x : EuclideanSpace ℂ (Fin (N + 1)) := hH.eigenvectorBasis 0
  have hx_norm : ‖x‖ = 1 := hH.eigenvectorBasis.orthonormal.1 0
  let lam : ℝ := hH.eigenvalues 0
  have hlam_nonneg : 0 ≤ lam := eigenvalues_self_mul_conjTranspose_nonneg A 0
  have hHx : (A * Aᴴ) *ᵥ x.ofLp = (lam : ℂ) • x.ofLp := by
    ext i
    simpa [x, lam, Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis 0) i
  let σ : ℝ := Real.sqrt lam
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg lam
  have hσ_sq : σ ^ 2 = lam := Real.sq_sqrt hlam_nonneg
  let y : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 (A *ᵥ star x.ofLp)
  have hAy : A *ᵥ star y.ofLp = ((σ ^ 2 : ℝ) : ℂ) • x.ofLp := by
    have hstar : star y.ofLp = Aᴴ *ᵥ x.ofLp :=
      (IsSymm.conjTranspose_mulVec_eq_star_mulVec_star hA x.ofLp).symm
    rw [hstar, mulVec_mulVec, hHx, hσ_sq]
  have hy_norm : ‖y‖ = σ := by
    have hy_inner : ⟪y, y⟫_ℂ = ((σ ^ 2 : ℝ) : ℂ) := by
      have hsymm : ⟪y, y⟫_ℂ = ⟪WithLp.toLp 2 (A *ᵥ star y.ofLp), x⟫_ℂ :=
        IsSymm.inner_toLp_mulVec_star_eq hA x y
      have htoLp : WithLp.toLp 2 (A *ᵥ star y.ofLp) = ((σ ^ 2 : ℝ) : ℂ) • x :=
        congrArg (WithLp.toLp 2) hAy
      have hxx : ⟪x, x⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hx_norm]
        simp
      rw [hsymm, htoLp, inner_smul_left, hxx, mul_one, Complex.conj_ofReal]
    rw [inner_self_eq_norm_sq_to_K] at hy_inner
    have hy_sq : ‖y‖ ^ 2 = σ ^ 2 := Complex.ofReal_injective (by simpa using hy_inner)
    exact (sq_eq_sq₀ (norm_nonneg y) hσ_nonneg).mp hy_sq
  rcases eq_or_lt_of_le hσ_nonneg with hσ0 | hσ_pos
  · have hy0 : y = 0 := norm_eq_zero.mp (by rw [hy_norm, ← hσ0])
    refine ⟨x, 0, le_rfl, hx_norm, ?_⟩
    have hy0_ofLp : A *ᵥ star x.ofLp = 0 := congrArg WithLp.ofLp hy0
    rw [hy0_ofLp]
    simp
  · have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    let w : EuclideanSpace ℂ (Fin (N + 1)) := ((σ⁻¹ : ℝ) : ℂ) • y
    have hAx : A *ᵥ star x.ofLp = (σ : ℂ) • w.ofLp := by
      change y.ofLp = (σ : ℂ) • (((σ⁻¹ : ℝ) : ℂ) • y.ofLp)
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ_ne, Complex.ofReal_one, one_smul]
    have hAw : A *ᵥ star w.ofLp = (σ : ℂ) • x.ofLp := by
      have hstar_w : star w.ofLp = ((σ⁻¹ : ℝ) : ℂ) • star y.ofLp := by
        ext i
        simp [w, Complex.conj_ofReal]
      rw [hstar_w, mulVec_smul, hAy, smul_smul, ← Complex.ofReal_mul]
      have hmul : σ⁻¹ * σ ^ 2 = σ := by
        rw [sq, inv_mul_cancel_left₀ hσ_ne]
      rw [hmul]
    by_cases hxw : x + w = 0
    · let q : EuclideanSpace ℂ (Fin (N + 1)) := Complex.I • x
      have hq_norm : ‖q‖ = 1 := by
        rw [norm_smul, Complex.norm_I, one_mul, hx_norm]
      have hw_eq : w.ofLp = -x.ofLp := by
        have h1 : w = -x := eq_neg_of_add_eq_zero_right hxw
        exact congrArg WithLp.ofLp h1
      refine ⟨q, σ, hσ_nonneg, hq_norm, ?_⟩
      have hstar_q : star q.ofLp = (-Complex.I) • star x.ofLp := by
        ext i
        simp [q]
      rw [hstar_q, mulVec_smul, hAx, hw_eq]
      ext i
      simp [q]
      ring
    · let r : ℝ := ‖x + w‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hxw
      have hr_ne : r ≠ 0 := hr_pos.ne'
      let q : EuclideanSpace ℂ (Fin (N + 1)) := ((r⁻¹ : ℝ) : ℂ) • (x + w)
      have hq_norm : ‖q‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_ne]
      refine ⟨q, σ, hσ_nonneg, hq_norm, ?_⟩
      have hstar_q : star q.ofLp = ((r⁻¹ : ℝ) : ℂ) • (star x.ofLp + star w.ofLp) := by
        ext i
        simp [q, Complex.conj_ofReal, mul_add]
      rw [hstar_q, mulVec_smul, mulVec_add, hAx, hAw, ← smul_add, add_comm w.ofLp x.ofLp,
        smul_comm ((r⁻¹ : ℝ) : ℂ) (σ : ℂ)]
      rfl

/-! #### Block-diagonal lifting helpers on `Fin (N + 1)` -/

private def liftFinSucc {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 :=
  _root_.Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ W i j)))

@[simp]
private lemma liftFinSucc_zero_zero {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) :
    liftFinSucc W 0 0 = 1 :=
  rfl

@[simp]
private lemma liftFinSucc_zero_succ {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) (j : Fin N) :
    liftFinSucc W 0 j.succ = 0 :=
  rfl

@[simp]
private lemma liftFinSucc_succ_zero {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) (i : Fin N) :
    liftFinSucc W i.succ 0 = 0 :=
  rfl

@[simp]
private lemma liftFinSucc_succ_succ {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) (i j : Fin N) :
    liftFinSucc W i.succ j.succ = W i j :=
  rfl

private lemma transpose_liftFinSucc {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) :
    (liftFinSucc W)ᵀ = liftFinSucc Wᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

private lemma conjTranspose_liftFinSucc {N : ℕ} {𝕜 : Type*} [NonAssocSemiring 𝕜] [StarRing 𝕜]
    (W : Matrix (Fin N) (Fin N) 𝕜) :
    (liftFinSucc W)ᴴ = liftFinSucc Wᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

private lemma map_ofReal_liftFinSucc {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    (liftFinSucc W).map Complex.ofReal = liftFinSucc (W.map Complex.ofReal) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

private lemma liftFinSucc_one {N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] :
    liftFinSucc (1 : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [_root_.Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma liftFinSucc_mul {N : ℕ} {𝕜 : Type*} [NonAssocSemiring 𝕜]
    (W₁ W₂ : Matrix (Fin N) (Fin N) 𝕜) :
    liftFinSucc W₁ * liftFinSucc W₂ = liftFinSucc (W₁ * W₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_succ]

private lemma liftFinSucc_mem_unitaryGroup {N : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {W : Matrix (Fin N) (Fin N) 𝕜} (hW : W ∈ unitaryGroup (Fin N) 𝕜) :
    liftFinSucc W ∈ unitaryGroup (Fin (N + 1)) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_liftFinSucc, liftFinSucc_mul]
  have hW1 : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW
  rw [hW1, liftFinSucc_one]

private lemma eq_liftFinSucc_mul_diagonal_mul_transpose {N : ℕ}
    {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} {d' : Fin N → ℂ}
    (hb0 : ∀ i : Fin N, B i.succ 0 = 0)
    (h0b : ∀ j : Fin N, B 0 j.succ = 0)
    (htail : tailBlock B = W * diagonal d' * Wᵀ) :
    B = liftFinSucc W * diagonal (Fin.cases (B 0 0) d') * (liftFinSucc W)ᵀ := by
  rw [transpose_liftFinSucc]
  ext r s
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp [_root_.Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply]
  · rw [h0b j]
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply]
  · rw [hb0 i]
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply]
  · have hij := congrFun (congrFun htail i) j
    rw [tailBlock_apply] at hij
    rw [hij]
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply]

/-- Unsorted Autonne–Takagi factorization on `Fin n`: for every complex symmetric matrix
`A : Matrix (Fin n) (Fin n) ℂ` (`A.IsSymm`), there exist a unitary matrix
`Q ∈ Matrix.unitaryGroup (Fin n) ℂ` and nonnegative real numbers `σ : Fin n → ℝ` (`∀ i, 0 ≤ σ i`)
such that `A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ`. -/
private theorem IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin_raw :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}, A.IsSymm →
      ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (σ : Fin n → ℝ),
        Q ∈ unitaryGroup (Fin n) ℂ ∧ (∀ i, 0 ≤ σ i) ∧
          A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ
  | 0, A, _ => by
      refine ⟨1, Fin.elim0, one_mem _, fun i ↦ i.elim0, ?_⟩
      ext i
      exact i.elim0
  | N + 1, A, hA => by
      obtain ⟨q, σ₀, hσ₀, hq_norm, hAq⟩ := IsSymm.exists_unit_takagi_vec_fin_succ hA
      let e₀ : EuclideanSpace ℂ (Fin (N + 1)) := EuclideanSpace.single 0 1
      have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 0
      obtain ⟨U₁, hU₁, hU₁e⟩ := exists_unitaryGroup_mulVec_eq he₀_norm hq_norm
      let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := U₁ᴴ * A * U₁.map star
      have hU₁_star_mul : U₁ᴴ * U₁ = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU₁
      have hU₁_mul_star : U₁ * U₁ᴴ = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU₁
      have hB_symm : B.IsSymm := conjTranspose_mul_mul_map_star_isSymm hA U₁
      have hBe₀ : B *ᵥ e₀.ofLp = (σ₀ : ℂ) • e₀.ofLp := by
        have hmap_e₀ : U₁.map star *ᵥ e₀.ofLp = star q.ofLp := by
          rw [← hU₁e]
          ext i
          simp [e₀, mulVec, dotProduct, PiLp.ofLp_single]
        calc
          B *ᵥ e₀.ofLp = U₁ᴴ *ᵥ (A *ᵥ (U₁.map star *ᵥ e₀.ofLp)) := by
            dsimp [B]
            rw [mulVec_mulVec, mulVec_mulVec]
          _ = U₁ᴴ *ᵥ ((σ₀ : ℂ) • (U₁ *ᵥ e₀.ofLp)) := by
            rw [hmap_e₀, hAq, hU₁e]
          _ = (σ₀ : ℂ) • ((U₁ᴴ * U₁) *ᵥ e₀.ofLp) := by
            rw [mulVec_smul, mulVec_mulVec]
          _ = (σ₀ : ℂ) • e₀.ofLp := by
            rw [hU₁_star_mul, one_mulVec]
      have hB00 : B 0 0 = (σ₀ : ℂ) := by
        have h0 := congrFun hBe₀ 0
        simpa [e₀, PiLp.ofLp_single, mulVec_single_one] using h0
      have hBi0 (i : Fin N) : B i.succ 0 = 0 := by
        have hi := congrFun hBe₀ i.succ
        simpa [e₀, PiLp.ofLp_single, mulVec_single_one, Fin.succ_ne_zero] using hi
      have hB0j (j : Fin N) : B 0 j.succ = 0 :=
        (hB_symm.apply j.succ 0).trans (hBi0 j)
      have htail_symm : (tailBlock B).IsSymm := hB_symm.submatrix Fin.succ
      obtain ⟨W, σ', hW, hσ', htail_eq⟩ :=
        IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin_raw htail_symm
      let σ : Fin (N + 1) → ℝ := Fin.cases σ₀ σ'
      have hσ_nonneg (i : Fin (N + 1)) : 0 ≤ σ i :=
        Fin.cases hσ₀ hσ' i
      have hdiag_cases :
          Fin.cases (B 0 0) (fun i : Fin N ↦ (σ' i : ℂ)) = fun i : Fin (N + 1) ↦ (σ i : ℂ) := by
        ext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        simp [σ, hB00]
      have hB_decomp : B = liftFinSucc W * diagonal (fun i ↦ (σ i : ℂ)) * (liftFinSucc W)ᵀ := by
        rw [← hdiag_cases]
        exact eq_liftFinSucc_mul_diagonal_mul_transpose hBi0 hB0j htail_eq
      let Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := U₁ * liftFinSucc W
      have hQ : Q ∈ unitaryGroup (Fin (N + 1)) ℂ :=
        mul_mem hU₁ (liftFinSucc_mem_unitaryGroup hW)
      refine ⟨Q, σ, hQ, hσ_nonneg, ?_⟩
      have hU₁_map_star_mul_transpose : U₁.map star * U₁ᵀ = 1 :=
        map_star_mul_transpose_of_mem_unitaryGroup hU₁
      have hA_from_B : A = U₁ * B * U₁ᵀ := by
        calc
          A = (U₁ * U₁ᴴ) * A * (U₁.map star * U₁ᵀ) := by
            rw [hU₁_mul_star, hU₁_map_star_mul_transpose, one_mul, mul_one]
          _ = U₁ * B * U₁ᵀ := by
            simp only [B, _root_.Matrix.mul_assoc]
      calc
        A = U₁ * B * U₁ᵀ := hA_from_B
        _ = U₁ * (liftFinSucc W * diagonal (fun i ↦ (σ i : ℂ)) * (liftFinSucc W)ᵀ) * U₁ᵀ := by
          rw [hB_decomp]
        _ = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ := by
          simp only [Q, transpose_mul, _root_.Matrix.mul_assoc]

/-- **Autonne–Takagi Factorization on `Fin n` with Sorted Singular Values**: every complex symmetric
matrix `A : Matrix (Fin n) (Fin n) ℂ` (`A.IsSymm`) admits a factorization
`A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ` with `Q ∈ Matrix.unitaryGroup (Fin n) ℂ`,
`∀ i, 0 ≤ σ i`, `Antitone σ`, and `∀ i, σ i = (toEuclideanLin A).singularValues i`. -/
theorem IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (σ : Fin n → ℝ),
      Q ∈ unitaryGroup (Fin n) ℂ ∧ (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        (∀ i, σ i = (toEuclideanLin A).singularValues i) ∧
        A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ := by
  obtain ⟨Q₀, σ₀, hQ₀, hσ₀, hA₀⟩ := IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin_raw hA
  let e : Equiv.Perm (Fin n) := Tuple.sortDesc σ₀
  let σ : Fin n → ℝ := σ₀ ∘ e
  let Q : Matrix (Fin n) (Fin n) ℂ := Q₀.submatrix (Equiv.refl (Fin n)) e
  have hQ : Q ∈ unitaryGroup (Fin n) ℂ := submatrix_equiv_mem_unitary.mpr hQ₀
  have hσ_nonneg (i : Fin n) : 0 ≤ σ i := hσ₀ (e i)
  have hσ_anti : Antitone σ := Tuple.antitone_sortDesc σ₀
  have hdiag_sub :
      diagonal (fun i ↦ (σ i : ℂ)) = (diagonal (fun i ↦ (σ₀ i : ℂ))).submatrix e e := by
    ext i j
    simp [σ, diagonal_apply, e.injective.eq_iff]
  have hA_eq : A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ := by
    have hQT : Qᵀ = (Q₀ᵀ).submatrix e (Equiv.refl (Fin n)) := rfl
    rw [hdiag_sub, hQT]
    dsimp [Q]
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    simpa using hA₀
  have hQT_unitary : Qᵀ ∈ unitaryGroup (Fin n) ℂ := transpose_mem_unitaryGroup_iff.mpr hQ
  have hσ_sv (i : Fin n) : σ i = (toEuclideanLin A).singularValues i :=
    (singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      A σ hσ_nonneg hσ_anti ⟨Q, hQ⟩ ⟨Qᵀ, hQT_unitary⟩ hA_eq i).symm
  exact ⟨Q, σ, hQ, hσ_nonneg, hσ_anti, hσ_sv, hA_eq⟩

/-- **Autonne–Takagi Factorization on `Fin n` in Terms of Operator Singular Values**: every complex
symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` (`A.IsSymm`) factors as
`A = Q * diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) * Qᵀ` for some
`Q ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem IsSymm.exists_unitary_mul_diagonal_singularValues_mul_transpose_fin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ Q ∈ unitaryGroup (Fin n) ℂ,
      A = Q * diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) * Qᵀ := by
  obtain ⟨Q, σ, hQ, _, _, hσ_sv, hA_eq⟩ :=
    IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin hA
  refine ⟨Q, hQ, ?_⟩
  have hfun : (fun i : Fin n ↦ (σ i : ℂ)) =
      fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ) := by
    ext i
    rw [hσ_sv i]
  rwa [hfun] at hA_eq

/-- **Autonne–Takagi Factorization on an Arbitrary Finite Index Type**: for every complex symmetric
matrix `A : Matrix ι ι ℂ` (`A.IsSymm`), there exist `Q ∈ Matrix.unitaryGroup ι ℂ` and nonnegative
reals `σ : ι → ℝ` (`∀ i, 0 ≤ σ i`) such that
`A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ`. -/
theorem IsSymm.exists_unitary_mul_diagonal_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsSymm) :
    ∃ (Q : Matrix ι ι ℂ) (σ : ι → ℝ),
      Q ∈ unitaryGroup ι ℂ ∧ (∀ i, 0 ≤ σ i) ∧
        A = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hA_fin : (A.submatrix e.symm e.symm).IsSymm := hA.submatrix e.symm
  obtain ⟨Q₀, σ₀, hQ₀, hσ₀, hA₀⟩ :=
    IsSymm.exists_unitary_mul_diagonal_mul_transpose_fin_raw hA_fin
  let Q : Matrix ι ι ℂ := Q₀.submatrix e e
  let σ : ι → ℝ := σ₀ ∘ e
  have hQ : Q ∈ unitaryGroup ι ℂ := submatrix_equiv_mem_unitary.mpr hQ₀
  have hσ (i : ι) : 0 ≤ σ i := hσ₀ (e i)
  have hdiag :
      diagonal (fun i ↦ (σ i : ℂ)) = (diagonal (fun i ↦ (σ₀ i : ℂ))).submatrix e e := by
    ext i j
    simp [σ, diagonal_apply, e.injective.eq_iff]
  refine ⟨Q, σ, hQ, hσ, ?_⟩
  have hQT : Qᵀ = (Q₀ᵀ).submatrix e e := rfl
  rw [hdiag, hQT]
  dsimp [Q]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← hA₀]
  ext i j
  simp

end AutonneTakagi

/-! ### 2. Factorization Characterizations of `PaperLib.Matrix.IsUnitarySymm` -/

section UnitarySymmFactorizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every complex unitary symmetric matrix `S : Matrix ι ι ℂ` (`IsUnitarySymm S`) factors as
`S = Q * Qᵀ` for some `Q ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem IsUnitarySymm.exists_unitaryGroup_mul_transpose_self {S : Matrix ι ι ℂ}
    (hS : IsUnitarySymm S) :
    ∃ Q ∈ unitaryGroup ι ℂ, S = Q * Qᵀ := by
  obtain ⟨Q, σ, hQ, hσ, hS_eq⟩ := IsSymm.exists_unitary_mul_diagonal_mul_transpose hS.isSymm
  let D : Matrix ι ι ℂ := diagonal (fun i ↦ (σ i : ℂ))
  have hQ_star_mul : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQT_map_star : Qᵀ * Q.map star = 1 :=
    transpose_mul_map_star_of_mem_unitaryGroup hQ
  have hD_eq : D = Qᴴ * S * Q.map star := by
    calc
      D = (Qᴴ * Q) * D * (Qᵀ * Q.map star) := by
        rw [hQ_star_mul, hQT_map_star, one_mul, mul_one]
      _ = Qᴴ * (Q * D * Qᵀ) * Q.map star := by
        simp only [_root_.Matrix.mul_assoc]
      _ = Qᴴ * S * Q.map star := by
        rw [← hS_eq]
  have hD_unitary : D ∈ unitaryGroup ι ℂ := by
    rw [hD_eq]
    have hQh : Qᴴ ∈ unitaryGroup ι ℂ := by
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mem hQ
    exact mul_mem (mul_mem hQh hS.mem_unitaryGroup) (map_star_mem_unitaryGroup_iff.mpr hQ)
  have hD_mul_star : D * Dᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hD_unitary
  have hσ_eq_one (i : ι) : σ i = 1 := by
    have hii := congrFun (congrFun hD_mul_star i) i
    simp only [D, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
      _root_.Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal] at hii
    have hsq : σ i ^ 2 = 1 := by
      have hmul : σ i * σ i = 1 := Complex.ofReal_injective (by simpa using hii)
      simpa [sq] using hmul
    exact (pow_eq_one_iff_of_nonneg (hσ i) two_ne_zero).mp hsq
  have hD_one : D = 1 := by
    ext i j
    simp [D, hσ_eq_one, _root_.Matrix.one_apply]
  refine ⟨Q, hQ, ?_⟩
  change S = Q * D * Qᵀ at hS_eq
  rw [hS_eq, hD_one, mul_one]

/-- Characterization of complex unitary symmetric matrices as symmetric unitary products:
`IsUnitarySymm S ↔ ∃ Q ∈ Matrix.unitaryGroup ι ℂ, S = Q * Qᵀ`. -/
theorem isUnitarySymm_iff_exists_unitaryGroup_mul_transpose_self (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔ ∃ Q ∈ unitaryGroup ι ℂ, S = Q * Qᵀ := by
  refine ⟨IsUnitarySymm.exists_unitaryGroup_mul_transpose_self, ?_⟩
  rintro ⟨_, hQ, rfl⟩
  exact isUnitarySymm_mul_transpose_self hQ

/-! #### Real-orthogonal and unit-modulus diagonal factorization -/

private lemma map_ofReal_mem_unitaryGroup {V : Matrix ι ι ℝ} (hV : V ∈ orthogonalGroup ι ℝ) :
    V.map Complex.ofReal ∈ unitaryGroup ι ℂ := by
  have hVV : V * Vᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hV
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hconj : (V.map Complex.ofReal)ᴴ = (Vᵀ).map Complex.ofReal := by
    ext i j
    simp
  rw [hconj]
  have hmul : V.map Complex.ofReal * (Vᵀ).map Complex.ofReal = (V * Vᵀ).map Complex.ofReal := by
    ext i j
    simp [_root_.Matrix.mul_apply]
  rw [hmul, hVV]
  ext i j
  by_cases hij : i = j <;> simp [_root_.Matrix.one_apply, hij]

private lemma diagonal_mem_unitaryGroup_of_norm_eq_one {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    diagonal d ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hmul : d i * star (d i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd i]
      simp
    simpa [Complex.star_def] using hmul
  · simp [hij]

/-- If `V ∈ Matrix.orthogonalGroup ι ℝ` and `d : ι → ℂ` satisfies `∀ i, ‖d i‖ = 1`, then setting
`Q = V.map Complex.ofReal * diagonal s` with `s i = exp (i arg(d i) / 2)` yields
`Q ∈ Matrix.unitaryGroup ι ℂ` and
`V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ = Q * Qᵀ`. -/
theorem exists_unitaryGroup_mul_transpose_self_of_orthogonalGroup_mul_diagonal
    {V : Matrix ι ι ℝ} (hV : V ∈ orthogonalGroup ι ℝ) {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    ∃ Q ∈ unitaryGroup ι ℂ,
      V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ = Q * Qᵀ := by
  let s : ι → ℂ := fun i ↦ Complex.exp (((Complex.arg (d i) / 2 : ℝ) : ℂ) * Complex.I)
  have hs_norm (i : ι) : ‖s i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs_sq (i : ι) : s i * s i = d i := by
    dsimp [s]
    rw [← Complex.exp_add]
    have hsum : (((Complex.arg (d i) / 2 : ℝ) : ℂ) * Complex.I +
        ((Complex.arg (d i) / 2 : ℝ) : ℂ) * Complex.I) = (Complex.arg (d i) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsum]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (d i)
    rw [hd i, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  let Q : Matrix ι ι ℂ := V.map Complex.ofReal * diagonal s
  have hQ : Q ∈ unitaryGroup ι ℂ :=
    mul_mem (map_ofReal_mem_unitaryGroup hV) (diagonal_mem_unitaryGroup_of_norm_eq_one hs_norm)
  refine ⟨Q, hQ, ?_⟩
  have hdiag_sq : diagonal s * diagonal s = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1
    exact funext hs_sq
  calc
    V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ
        = V.map Complex.ofReal * (diagonal s * diagonal s) * (V.map Complex.ofReal)ᵀ := by
          rw [hdiag_sq]
    _ = Q * Qᵀ := by
          simp only [Q, transpose_mul, diagonal_transpose, _root_.Matrix.mul_assoc]

/-- Any matrix of the form `V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ` with
`V ∈ Matrix.orthogonalGroup ι ℝ` and `∀ i, ‖d i‖ = 1` is unitary symmetric. -/
theorem isUnitarySymm_of_orthogonalGroup_mul_diagonal_mul_transpose
    {V : Matrix ι ι ℝ} (hV : V ∈ orthogonalGroup ι ℝ) {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    IsUnitarySymm (V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ) := by
  obtain ⟨Q, hQ, hEq⟩ :=
    exists_unitaryGroup_mul_transpose_self_of_orthogonalGroup_mul_diagonal hV hd
  rw [hEq]
  exact isUnitarySymm_mul_transpose_self hQ

private lemma exists_orthogonalGroup_mulVec_single_zero {N : ℕ}
    {v : EuclideanSpace ℝ (Fin (N + 1))} (hv : ‖v‖ = 1) :
    ∃ V ∈ orthogonalGroup (Fin (N + 1)) ℝ,
      V *ᵥ (Pi.single 0 (1 : ℝ)) = v.ofLp := by
  let s : Set (Fin (N + 1)) := {0}
  let fv : Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1)) := fun _ ↦ v
  have hfv : Orthonormal ℝ (s.domRestrict fv) := by
    refine ⟨fun _ ↦ hv, fun a b hab ↦ False.elim ?_⟩
    have ha : (a : Fin (N + 1)) = 0 := Set.mem_singleton_iff.mp a.2
    have hb : (b : Fin (N + 1)) = 0 := Set.mem_singleton_iff.mp b.2
    exact hab (Subtype.ext (ha.trans hb.symm))
  obtain ⟨bv, hbv⟩ := hfv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (N + 1)))
  let e := EuclideanSpace.basisFun (Fin (N + 1)) ℝ
  let L : EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    e.equiv bv (Equiv.refl (Fin (N + 1)))
  obtain ⟨⟨V, hV⟩, hVL⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective L
  refine ⟨V, hV, ?_⟩
  have h0 : UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩ (EuclideanSpace.single 0 1) =
      L (EuclideanSpace.single 0 1) := by
    rw [hVL]
  rw [UnitaryGroup.toLinearIsometryEquiv_apply] at h0
  have he0 : EuclideanSpace.single 0 (1 : ℝ) = e 0 := by
    rw [EuclideanSpace.basisFun_apply]
  have hL0 : L (EuclideanSpace.single 0 1) = v := by
    rw [he0]
    simpa [L] using hbv 0 (Set.mem_singleton 0)
  rw [hL0] at h0
  simpa [EuclideanSpace.single, PiLp.ofLp_single] using congrArg WithLp.ofLp h0

/-- Single-step real unit eigenvector lemma for a complex unitary symmetric matrix on
`Fin (N + 1)`: there exist a real unit vector `v : EuclideanSpace ℝ (Fin (N + 1))` (`‖v‖ = 1`)
and a unit-modulus scalar `d : ℂ` (`‖d‖ = 1`) such that
`S *ᵥ (Complex.ofReal ∘ v.ofLp) = d • (Complex.ofReal ∘ v.ofLp)`. -/
private lemma IsUnitarySymm.exists_real_unit_eigenvector_fin_succ {N : ℕ}
    {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hS : IsUnitarySymm S) :
    ∃ (v : EuclideanSpace ℝ (Fin (N + 1))) (d : ℂ),
      ‖v‖ = 1 ∧ ‖d‖ = 1 ∧
        S *ᵥ (Complex.ofReal ∘ v.ofLp) = d • (Complex.ofReal ∘ v.ofLp) := by
  have hdeg : S.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree S.charpoly_monic.ne_zero, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  obtain ⟨d, hd_root⟩ := IsAlgClosed.exists_root S.charpoly hdeg
  have hd_spec : d ∈ spectrum ℂ S.toLin' := by
    rw [spectrum_toLin']
    exact mem_spectrum_of_isRoot_charpoly hd_root
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hd_spec).exists_hasEigenvector
  have hz_ne : z ≠ 0 := hz.2
  have hSz : S *ᵥ z = d • z := hz.apply_eq_smul
  let zLp : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 z
  have hzLp_ne : ‖zLp‖ ≠ 0 := norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hz_ne)
  have hd_norm : ‖d‖ = 1 := by
    have hnorm := hS.norm_toEuclideanLin zLp
    have hlin : toEuclideanLin S zLp = d • zLp := congrArg (WithLp.toLp 2) hSz
    rw [hlin, norm_smul] at hnorm
    exact mul_right_cancel₀ hzLp_ne (hnorm.trans (one_mul ‖zLp‖).symm)
  have hd_mul_star : d * star d = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd_norm]
    simp
  have hS_star_z : S *ᵥ star z = d • star z := by
    have hmap : S.map star *ᵥ (d • z) = z := by
      rw [← hSz, mulVec_mulVec, hS.map_star_mul, one_mulVec]
    rw [mulVec_smul] at hmap
    have hconj := congrArg star hmap
    have hstar_rhs : star (d • (S.map star *ᵥ z)) = star d • (S *ᵥ star z) := by
      ext i
      simp [mulVec, dotProduct]
    rw [hstar_rhs] at hconj
    calc
      S *ᵥ star z = (d * star d) • (S *ᵥ star z) := by rw [hd_mul_star, one_smul]
      _ = d • (star d • (S *ᵥ star z)) := mul_smul d (star d) (S *ᵥ star z)
      _ = d • star z := by rw [hconj]
  let u_re : Fin (N + 1) → ℝ := fun i ↦ (z i).re
  let u_im : Fin (N + 1) → ℝ := fun i ↦ (z i).im
  have h_re_eq : Complex.ofReal ∘ u_re = ((2⁻¹ : ℝ) : ℂ) • (z + star z) := by
    ext i
    apply Complex.ext <;> simp [u_re]; ring
  have h_im_eq : Complex.ofReal ∘ u_im = ((-(2⁻¹ : ℝ) : ℂ) * Complex.I) • (z - star z) := by
    ext i
    apply Complex.ext <;> simp [u_im]; ring
  have hS_re : S *ᵥ (Complex.ofReal ∘ u_re) = d • (Complex.ofReal ∘ u_re) := by
    rw [h_re_eq, mulVec_smul, mulVec_add, hSz, hS_star_z, ← smul_add, smul_comm]
  have hS_im : S *ᵥ (Complex.ofReal ∘ u_im) = d • (Complex.ofReal ∘ u_im) := by
    rw [h_im_eq, mulVec_smul, mulVec_sub, hSz, hS_star_z, ← smul_sub, smul_comm]
  have h_re_or_im : u_re ≠ 0 ∨ u_im ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hz_ne
    ext i
    apply Complex.ext
    · exact congrFun hboth.1 i
    · exact congrFun hboth.2 i
  have h_normalize : ∀ (u : Fin (N + 1) → ℝ), u ≠ 0 →
      S *ᵥ (Complex.ofReal ∘ u) = d • (Complex.ofReal ∘ u) →
      ∃ v : EuclideanSpace ℝ (Fin (N + 1)),
        ‖v‖ = 1 ∧ S *ᵥ (Complex.ofReal ∘ v.ofLp) = d • (Complex.ofReal ∘ v.ofLp) := by
    intro u hu hSu
    let uLp : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 u
    have hu_norm_ne : ‖uLp‖ ≠ 0 := norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hu)
    let v : EuclideanSpace ℝ (Fin (N + 1)) := ‖uLp‖⁻¹ • uLp
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg uLp)),
        inv_mul_cancel₀ hu_norm_ne]
    have hv_comp : Complex.ofReal ∘ v.ofLp = ((‖uLp‖⁻¹ : ℝ) : ℂ) • (Complex.ofReal ∘ u) := by
      ext i
      simp [v, uLp]
    refine ⟨v, hv_norm, ?_⟩
    rw [hv_comp, mulVec_smul, hSu, smul_comm]
  rcases h_re_or_im with hre | him
  · obtain ⟨v, hv_norm, hv_eq⟩ := h_normalize u_re hre hS_re
    exact ⟨v, d, hv_norm, hd_norm, hv_eq⟩
  · obtain ⟨v, hv_norm, hv_eq⟩ := h_normalize u_im him hS_im
    exact ⟨v, d, hv_norm, hd_norm, hv_eq⟩

private lemma IsUnitarySymm.tailBlock_of_offDiag_zero {N : ℕ}
    {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hB : IsUnitarySymm B)
    (hb0 : ∀ i : Fin N, B i.succ 0 = 0) :
    IsUnitarySymm (tailBlock B) := by
  refine ⟨?_, hB.isSymm.submatrix Fin.succ⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hBB : B * Bᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hB.mem_unitaryGroup
  ext i j
  have hij := congrFun (congrFun hBB i.succ) j.succ
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ, hb0 i, zero_mul, zero_add] at hij
  simpa [tailBlock_apply, _root_.Matrix.mul_apply, _root_.Matrix.one_apply] using hij

private theorem IsUnitarySymm.exists_orthogonalGroup_mul_diagonal_mul_transpose_fin :
    ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}, IsUnitarySymm S →
      ∃ (V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℂ),
        V ∈ orthogonalGroup (Fin n) ℝ ∧ (∀ i, ‖d i‖ = 1) ∧
          S = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ
  | 0, S, _ => by
      refine ⟨1, Fin.elim0, one_mem _, fun i ↦ i.elim0, ?_⟩
      ext i
      exact i.elim0
  | N + 1, S, hS => by
      obtain ⟨v, d₀, hv_norm, hd₀_norm, hSv⟩ := hS.exists_real_unit_eigenvector_fin_succ
      obtain ⟨V₁, hV₁, hV₁e⟩ := exists_orthogonalGroup_mulVec_single_zero hv_norm
      let U₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := V₁.map Complex.ofReal
      have hU₁_unitary : U₁ ∈ unitaryGroup (Fin (N + 1)) ℂ := map_ofReal_mem_unitaryGroup hV₁
      have hU₁_conj : U₁ᴴ = U₁ᵀ := by
        ext i j
        simp [U₁]
      have hU₁_transpose_mul : U₁ᵀ * U₁ = 1 := by
        rw [← hU₁_conj]
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU₁_unitary
      have hU₁_mul_transpose : U₁ * U₁ᵀ = 1 := by
        rw [← hU₁_conj]
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU₁_unitary
      let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := U₁ᵀ * S * U₁
      have hB_unitarySymm : IsUnitarySymm B := by
        refine ⟨?_, ?_⟩
        · exact mul_mem (mul_mem (transpose_mem_unitaryGroup_iff.mpr hU₁_unitary)
            hS.mem_unitaryGroup) hU₁_unitary
        · simp [B, transpose_mul, hS.transpose_eq, _root_.Matrix.mul_assoc]
      let e₀ : Fin (N + 1) → ℂ := Pi.single 0 1
      have hU₁e₀ : U₁ *ᵥ e₀ = Complex.ofReal ∘ v.ofLp := by
        rw [← hV₁e]
        ext i
        simp [U₁, e₀, mulVec, dotProduct, Pi.single_apply]
      have hBe₀ : B *ᵥ e₀ = d₀ • e₀ := by
        calc
          B *ᵥ e₀ = U₁ᵀ *ᵥ (S *ᵥ (U₁ *ᵥ e₀)) := by
            dsimp [B]
            rw [mulVec_mulVec, mulVec_mulVec]
          _ = U₁ᵀ *ᵥ (d₀ • (U₁ *ᵥ e₀)) := by
            rw [hU₁e₀, hSv]
          _ = d₀ • ((U₁ᵀ * U₁) *ᵥ e₀) := by
            rw [mulVec_smul, mulVec_mulVec]
          _ = d₀ • e₀ := by
            rw [hU₁_transpose_mul, one_mulVec]
      have hB00 : B 0 0 = d₀ := by
        have h0 := congrFun hBe₀ 0
        simpa [e₀, mulVec_single_one] using h0
      have hBi0 (i : Fin N) : B i.succ 0 = 0 := by
        have hi := congrFun hBe₀ i.succ
        simpa [e₀, mulVec_single_one, Fin.succ_ne_zero] using hi
      have hB0j (j : Fin N) : B 0 j.succ = 0 :=
        (hB_unitarySymm.isSymm.apply j.succ 0).trans (hBi0 j)
      have htail_unitarySymm : IsUnitarySymm (tailBlock B) :=
        hB_unitarySymm.tailBlock_of_offDiag_zero hBi0
      obtain ⟨W, d', hW, hd', htail_eq⟩ :=
        exists_orthogonalGroup_mul_diagonal_mul_transpose_fin htail_unitarySymm
      let d : Fin (N + 1) → ℂ := Fin.cases d₀ d'
      have hd_norm (i : Fin (N + 1)) : ‖d i‖ = 1 :=
        Fin.cases hd₀_norm hd' i
      have hdiag_cases : Fin.cases (B 0 0) d' = d := by
        ext i
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        simp [d, hB00]
      have hB_decomp :
          B = liftFinSucc (W.map Complex.ofReal) * diagonal d *
            (liftFinSucc (W.map Complex.ofReal))ᵀ := by
        rw [← hdiag_cases]
        exact eq_liftFinSucc_mul_diagonal_mul_transpose hBi0 hB0j htail_eq
      let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := V₁ * liftFinSucc W
      have hV : V ∈ orthogonalGroup (Fin (N + 1)) ℝ :=
        mul_mem hV₁ (liftFinSucc_mem_unitaryGroup hW)
      have hV_map : V.map Complex.ofReal = U₁ * liftFinSucc (W.map Complex.ofReal) := by
        have hmul : (V₁ * liftFinSucc W).map Complex.ofReal =
            V₁.map Complex.ofReal * (liftFinSucc W).map Complex.ofReal := by
          ext i j
          simp [_root_.Matrix.mul_apply]
        rw [hmul, map_ofReal_liftFinSucc]
      refine ⟨V, d, hV, hd_norm, ?_⟩
      have hS_from_B : S = U₁ * B * U₁ᵀ := by
        calc
          S = (U₁ * U₁ᵀ) * S * (U₁ * U₁ᵀ) := by
            rw [hU₁_mul_transpose, one_mul, mul_one]
          _ = U₁ * B * U₁ᵀ := by
            simp only [B, _root_.Matrix.mul_assoc]
      calc
        S = U₁ * B * U₁ᵀ := hS_from_B
        _ = U₁ * (liftFinSucc (W.map Complex.ofReal) * diagonal d *
              (liftFinSucc (W.map Complex.ofReal))ᵀ) * U₁ᵀ := by
              rw [hB_decomp]
        _ = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ := by
              simp only [hV_map, transpose_mul, _root_.Matrix.mul_assoc]

/-- Every complex unitary symmetric matrix `S : Matrix ι ι ℂ` (`IsUnitarySymm S`) factors as
`S = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ` for a real orthogonal matrix
`V ∈ Matrix.orthogonalGroup ι ℝ` and a unit-modulus diagonal `d : ι → ℂ` (`∀ i, ‖d i‖ = 1`). -/
theorem IsUnitarySymm.exists_orthogonalGroup_mul_diagonal_mul_transpose {S : Matrix ι ι ℂ}
    (hS : IsUnitarySymm S) :
    ∃ (V : Matrix ι ι ℝ) (d : ι → ℂ),
      V ∈ orthogonalGroup ι ℝ ∧ (∀ i, ‖d i‖ = 1) ∧
        S = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hS_fin : IsUnitarySymm (S.submatrix e.symm e.symm) := hS.submatrix_equiv e.symm
  obtain ⟨V₀, d₀, hV₀, hd₀, hS₀⟩ :=
    hS_fin.exists_orthogonalGroup_mul_diagonal_mul_transpose_fin
  let V : Matrix ι ι ℝ := V₀.submatrix e e
  let d : ι → ℂ := d₀ ∘ e
  have hV : V ∈ orthogonalGroup ι ℝ := submatrix_equiv_mem_unitary.mpr hV₀
  have hd (i : ι) : ‖d i‖ = 1 := hd₀ (e i)
  have hdiag : diagonal d = (diagonal d₀).submatrix e e := by
    ext i j
    simp [d, diagonal_apply, e.injective.eq_iff]
  have hV_map : V.map Complex.ofReal = (V₀.map Complex.ofReal).submatrix e e := rfl
  have hVT_map : (V.map Complex.ofReal)ᵀ = ((V₀.map Complex.ofReal)ᵀ).submatrix e e := rfl
  refine ⟨V, d, hV, hd, ?_⟩
  rw [hVT_map, hV_map, hdiag, submatrix_mul_equiv, submatrix_mul_equiv, ← hS₀]
  ext i j
  simp

/-- Characterization of complex unitary symmetric matrices via real-orthogonal and unit-modulus
diagonal factorization:
`IsUnitarySymm S ↔ ∃ (V : Matrix ι ι ℝ) (d : ι → ℂ), V ∈ orthogonalGroup ι ℝ ∧ (∀ i, ‖d i‖ = 1) ∧
S = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ`. -/
theorem isUnitarySymm_iff_exists_orthogonalGroup_mul_diagonal_mul_transpose (S : Matrix ι ι ℂ) :
    IsUnitarySymm S ↔
      ∃ (V : Matrix ι ι ℝ) (d : ι → ℂ),
        V ∈ orthogonalGroup ι ℝ ∧ (∀ i, ‖d i‖ = 1) ∧
          S = V.map Complex.ofReal * diagonal d * (V.map Complex.ofReal)ᵀ := by
  refine ⟨IsUnitarySymm.exists_orthogonalGroup_mul_diagonal_mul_transpose, ?_⟩
  rintro ⟨_, _, hV, hd, rfl⟩
  exact isUnitarySymm_of_orthogonalGroup_mul_diagonal_mul_transpose hV hd

end UnitarySymmFactorizations

/-! ### 3. Symmetrized Rank-2 Outer-Product Takagi Alignment -/

section SymmOuterAdd

variable {ι : Type*}

/-- The symmetrized rank-2 outer-product matrix
`u v^* + (u v^*)ᵀ = vecMulVec u (star v) + (vecMulVec u (star v))ᵀ` associated with two vectors
`u, v : ι → ℂ`. -/
@[expose]
def symmOuterAdd (u v : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec u (star v) + (vecMulVec u (star v))ᵀ

/-- Entrywise evaluation of `PaperLib.Matrix.symmOuterAdd`:
`symmOuterAdd u v i j = u i * star (v j) + u j * star (v i)`. -/
@[simp, grind =]
theorem symmOuterAdd_apply (u v : ι → ℂ) (i j : ι) :
    symmOuterAdd u v i j = u i * star (v j) + u j * star (v i) := by
  simp [symmOuterAdd, vecMulVec_apply, mul_comm]

/-- `PaperLib.Matrix.symmOuterAdd u v` equals its own transpose. -/
@[simp, grind =]
theorem transpose_symmOuterAdd (u v : ι → ℂ) :
    (symmOuterAdd u v)ᵀ = symmOuterAdd u v := by
  ext i j
  rw [transpose_apply, symmOuterAdd_apply, symmOuterAdd_apply, add_comm]

/-- `PaperLib.Matrix.symmOuterAdd u v` is complex symmetric (`Matrix.IsSymm`). -/
theorem isSymm_symmOuterAdd (u v : ι → ℂ) :
    (symmOuterAdd u v).IsSymm :=
  transpose_symmOuterAdd u v

private lemma symmOuterAdd_diagonal_mul_star_self [DecidableEq ι] {u v : ι → ℂ} {σ : ι → ℝ}
    (hdiag : symmOuterAdd u v = diagonal (fun i ↦ (σ i : ℂ))) (i : ι) :
    u i * star (v i) = ((σ i / 2 : ℝ) : ℂ) := by
  have hii := congrFun (congrFun hdiag i) i
  simp only [symmOuterAdd_apply, diagonal_apply_eq] at hii
  have htwo : (2 : ℂ) * (u i * star (v i)) = (σ i : ℂ) := by
    linear_combination hii
  calc
    u i * star (v i) = ((2 : ℂ) * (u i * star (v i))) / 2 := by ring
    _ = (σ i : ℂ) / 2 := by rw [htwo]
    _ = ((σ i / 2 : ℝ) : ℂ) := by push_cast; rfl

private lemma symmOuterAdd_diagonal_norm_mul_comm [DecidableEq ι] {u v : ι → ℂ} {σ : ι → ℝ}
    (hdiag : symmOuterAdd u v = diagonal (fun i ↦ (σ i : ℂ))) (i j : ι) :
    ‖u i‖ * ‖v j‖ = ‖u j‖ * ‖v i‖ := by
  by_cases hij : i = j
  · subst hij
    rfl
  · have h_entry := congrFun (congrFun hdiag i) j
    simp only [symmOuterAdd_apply, diagonal_apply_ne _ hij] at h_entry
    have hneg : u i * star (v j) = -(u j * star (v i)) :=
      eq_neg_of_add_eq_zero_left h_entry
    have hnorm := congrArg norm hneg
    simpa [norm_mul, norm_neg, norm_star] using hnorm

variable [Fintype ι]

/-- Symmetric Takagi congruence transformation of `PaperLib.Matrix.symmOuterAdd`:
`Qᴴ * symmOuterAdd u v * Q.map star = symmOuterAdd (Qᴴ *ᵥ u) (Qᵀ *ᵥ v)`. -/
theorem conjTranspose_mul_symmOuterAdd_mul_map_star (Q : Matrix ι ι ℂ) (u v : ι → ℂ) :
    Qᴴ * symmOuterAdd u v * Q.map star = symmOuterAdd (Qᴴ *ᵥ u) (Qᵀ *ᵥ v) := by
  ext i j
  simp only [_root_.Matrix.mul_apply, conjTranspose_apply, symmOuterAdd_apply, map_apply, mulVec,
    dotProduct, transpose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum,
    mul_add, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

variable [DecidableEq ι]

/-- If `Q ∈ Matrix.unitaryGroup ι ℂ` Takagi-diagonalizes `symmOuterAdd u_R u_T` as
`symmOuterAdd u_R u_T = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ`, then
`symmOuterAdd (Qᴴ *ᵥ u_R) (Qᵀ *ᵥ u_T) = diagonal (fun i ↦ (σ i : ℂ))`. -/
theorem symmOuterAdd_takagi_transformed_eq_diagonal {u_R u_T : ι → ℂ} {Q : Matrix ι ι ℂ}
    {σ : ι → ℝ} (hQ : Q ∈ unitaryGroup ι ℂ)
    (hTakagi : symmOuterAdd u_R u_T = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ) :
    symmOuterAdd (Qᴴ *ᵥ u_R) (Qᵀ *ᵥ u_T) = diagonal (fun i ↦ (σ i : ℂ)) := by
  rw [← conjTranspose_mul_symmOuterAdd_mul_map_star, hTakagi]
  have hQ_star_mul : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQT_map_star : Qᵀ * Q.map star = 1 :=
    transpose_mul_map_star_of_mem_unitaryGroup hQ
  calc
    Qᴴ * (Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ) * Q.map star
        = (Qᴴ * Q) * diagonal (fun i ↦ (σ i : ℂ)) * (Qᵀ * Q.map star) := by
          simp only [_root_.Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (σ i : ℂ)) := by
          rw [hQ_star_mul, hQT_map_star, one_mul, mul_one]

/-- Coordinate norm equality `‖g_R i‖ = ‖g_T i‖` whenever unit vectors
`g_R, g_T : EuclideanSpace ℂ ι` satisfy
`symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))`. -/
theorem symmOuterAdd_takagi_norm_eq {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) (i : ι) :
    ‖g_R i‖ = ‖g_T i‖ := by
  have hcross (j : ι) : ‖g_R i‖ ^ 2 * ‖g_T j‖ ^ 2 = ‖g_R j‖ ^ 2 * ‖g_T i‖ ^ 2 := by
    have h1 := symmOuterAdd_diagonal_norm_mul_comm hdiag i j
    calc
      ‖g_R i‖ ^ 2 * ‖g_T j‖ ^ 2 = (‖g_R i‖ * ‖g_T j‖) ^ 2 := by ring
      _ = (‖g_R j‖ * ‖g_T i‖) ^ 2 := by rw [h1]
      _ = ‖g_R j‖ ^ 2 * ‖g_T i‖ ^ 2 := by ring
  have hsum : ∑ j : ι, ‖g_R i‖ ^ 2 * ‖g_T j‖ ^ 2 = ∑ j : ι, ‖g_R j‖ ^ 2 * ‖g_T i‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ hcross j
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq g_T,
    ← EuclideanSpace.norm_sq_eq g_R, hg_T, hg_R, one_pow, mul_one, one_mul] at hsum
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsum

/-- Diagonal formula `σ i = 2 * ‖g_R i‖ ^ 2` whenever unit vectors
`g_R, g_T : EuclideanSpace ℂ ι` and `σ : ι → ℝ` (`∀ i, 0 ≤ σ i`) satisfy
`symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))`. -/
theorem symmOuterAdd_takagi_sigma_eq {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) (i : ι) :
    σ i = 2 * ‖g_R i‖ ^ 2 := by
  have hmul := symmOuterAdd_diagonal_mul_star_self hdiag i
  have hnorm := congrArg norm hmul
  have hhalf_nonneg : 0 ≤ σ i / 2 := div_nonneg (hσ i) zero_le_two
  rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hhalf_nonneg] at hnorm
  have hnorm_eq := symmOuterAdd_takagi_norm_eq hg_R hg_T hdiag i
  change ‖g_R i‖ * ‖g_T i‖ = σ i / 2 at hnorm
  rw [← hnorm_eq] at hnorm
  linarith [sq (‖g_R i‖)]

/-- Coordinate product formula `g_R i * star (g_T i) = (‖g_R i‖ ^ 2 : ℂ)` whenever unit vectors
`g_R, g_T : EuclideanSpace ℂ ι` and `σ : ι → ℝ` (`∀ i, 0 ≤ σ i`) satisfy
`symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))`. -/
theorem symmOuterAdd_takagi_mul_star_eq {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) (i : ι) :
    g_R i * star (g_T i) = ((‖g_R i‖ ^ 2 : ℝ) : ℂ) := by
  rw [symmOuterAdd_diagonal_mul_star_self hdiag i,
    symmOuterAdd_takagi_sigma_eq hg_R hg_T hσ hdiag i,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Total Takagi singular-value sum `∑ i : ι, σ i = 2` for a symmetrized outer product of unit
vectors. -/
theorem symmOuterAdd_takagi_sum_sigma {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) :
    ∑ i : ι, σ i = 2 := by
  have hsum : ∑ i : ι, σ i = ∑ i : ι, 2 * ‖g_R i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ symmOuterAdd_takagi_sigma_eq hg_R hg_T hσ hdiag i
  rw [hsum, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq g_R, hg_R, one_pow, mul_one]

/-- Trace of the Takagi diagonal matrix `(diagonal (fun i ↦ (σ i : ℂ))).trace = 2` for a
symmetrized outer product of unit vectors. -/
theorem symmOuterAdd_takagi_trace_diagonal {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) :
    (diagonal (fun i ↦ (σ i : ℂ))).trace = 2 := by
  rw [trace_diagonal, ← Complex.ofReal_sum, symmOuterAdd_takagi_sum_sigma hg_R hg_T hσ hdiag,
    Complex.ofReal_ofNat]

/-- Inner product identity `⟪g_T, g_R⟫_ℂ = 1` and `⟪g_R, g_T⟫_ℂ = 1` for the Takagi-transformed
unit vectors of a symmetrized outer product. -/
theorem symmOuterAdd_takagi_inner_eq_one {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) :
    ⟪g_T, g_R⟫_ℂ = 1 ∧ ⟪g_R, g_T⟫_ℂ = 1 := by
  have hTR : ⟪g_T, g_R⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    have hsum : ∑ i : ι, g_R i * star (g_T i) = ∑ i : ι, ((‖g_R i‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ symmOuterAdd_takagi_mul_star_eq hg_R hg_T hσ hdiag i
    simpa only [RCLike.inner_apply, ← Complex.star_def, ← Complex.ofReal_sum,
      ← EuclideanSpace.norm_sq_eq g_R, hg_R, one_pow, Complex.ofReal_one] using hsum
  refine ⟨hTR, ?_⟩
  rw [← inner_conj_symm (𝕜 := ℂ) g_R g_T, hTR, map_one]

/-- Equality of the Takagi-transformed unit vectors `g_R = g_T` whenever
`symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))` with `∀ i, 0 ≤ σ i`. -/
theorem symmOuterAdd_takagi_transformed_vec_eq {g_R g_T : EuclideanSpace ℂ ι} {σ : ι → ℝ}
    (hg_R : ‖g_R‖ = 1) (hg_T : ‖g_T‖ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ))) :
    g_R = g_T := by
  ext i
  by_cases hTi : g_T i = 0
  · have hnorm_eq := symmOuterAdd_takagi_norm_eq hg_R hg_T hdiag i
    rw [hTi, norm_zero] at hnorm_eq
    rw [norm_eq_zero.mp hnorm_eq, hTi]
  · have hmul := symmOuterAdd_takagi_mul_star_eq hg_R hg_T hσ hdiag i
    have hnorm_eq := symmOuterAdd_takagi_norm_eq hg_R hg_T hdiag i
    have hself : g_T i * star (g_T i) = ((‖g_R i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact mul_right_cancel₀ (star_ne_zero.mpr hTi) (hmul.trans hself.symm)

private lemma norm_toLp_unitary_mulVec {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (u : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (U *ᵥ u.ofLp)‖ = ‖u‖ := by
  rw [← UnitaryGroup.toLinearIsometryEquiv_apply ⟨U, hU⟩ u]
  exact (UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩).norm_map u

/-- **Symmetrized Outer-Product Takagi Vector Alignment**: if `u_R, u_T : EuclideanSpace ℂ ι` are
unit vectors (`‖u_R‖ = 1`, `‖u_T‖ = 1`) and `Q ∈ Matrix.unitaryGroup ι ℂ`, `σ : ι → ℝ`
(`∀ i, 0 ≤ σ i`) satisfy the Autonne–Takagi factorization
`symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ`, then
`Qᴴ *ᵥ u_R.ofLp = Qᵀ *ᵥ u_T.ofLp` and the unitary symmetric matrix `Q * Qᵀ` maps `u_T` to `u_R`:
`(Q * Qᵀ) *ᵥ u_T.ofLp = u_R.ofLp`. -/
theorem symmOuterAdd_takagi_mulVec_eq {u_R u_T : EuclideanSpace ℂ ι} {Q : Matrix ι ι ℂ}
    {σ : ι → ℝ} (hu_R : ‖u_R‖ = 1) (hu_T : ‖u_T‖ = 1) (hQ : Q ∈ unitaryGroup ι ℂ)
    (hσ : ∀ i, 0 ≤ σ i)
    (hTakagi : symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ) :
    Qᴴ *ᵥ u_R.ofLp = Qᵀ *ᵥ u_T.ofLp ∧ (Q * Qᵀ) *ᵥ u_T.ofLp = u_R.ofLp := by
  let g_R : EuclideanSpace ℂ ι := WithLp.toLp 2 (Qᴴ *ᵥ u_R.ofLp)
  let g_T : EuclideanSpace ℂ ι := WithLp.toLp 2 (Qᵀ *ᵥ u_T.ofLp)
  have hQh : Qᴴ ∈ unitaryGroup ι ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hQ
  have hQT : Qᵀ ∈ unitaryGroup ι ℂ := transpose_mem_unitaryGroup_iff.mpr hQ
  have hg_R : ‖g_R‖ = 1 := (norm_toLp_unitary_mulVec hQh u_R).trans hu_R
  have hg_T : ‖g_T‖ = 1 := (norm_toLp_unitary_mulVec hQT u_T).trans hu_T
  have hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ)) :=
    symmOuterAdd_takagi_transformed_eq_diagonal hQ hTakagi
  have hg_eq : g_R = g_T := symmOuterAdd_takagi_transformed_vec_eq hg_R hg_T hσ hdiag
  have hvec_eq : Qᴴ *ᵥ u_R.ofLp = Qᵀ *ᵥ u_T.ofLp := congrArg WithLp.ofLp hg_eq
  refine ⟨hvec_eq, ?_⟩
  have hQ_mul_star : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  calc
    (Q * Qᵀ) *ᵥ u_T.ofLp = Q *ᵥ (Qᵀ *ᵥ u_T.ofLp) := (mulVec_mulVec u_T.ofLp Q Qᵀ).symm
    _ = Q *ᵥ (Qᴴ *ᵥ u_R.ofLp) := by rw [← hvec_eq]
    _ = (Q * Qᴴ) *ᵥ u_R.ofLp := mulVec_mulVec u_R.ofLp Q Qᴴ
    _ = u_R.ofLp := by rw [hQ_mul_star, one_mulVec]

/-- Under the hypotheses of `PaperLib.Matrix.symmOuterAdd_takagi_mulVec_eq`, the Euclidean inner
product `⟪u_R, toEuclideanLin (Q * Qᵀ) u_T⟫_ℂ` achieves its unit upper bound `1`. -/
theorem symmOuterAdd_takagi_inner_mul_transpose_self_eq_one {u_R u_T : EuclideanSpace ℂ ι}
    {Q : Matrix ι ι ℂ} {σ : ι → ℝ} (hu_R : ‖u_R‖ = 1) (hu_T : ‖u_T‖ = 1)
    (hQ : Q ∈ unitaryGroup ι ℂ) (hσ : ∀ i, 0 ≤ σ i)
    (hTakagi : symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ) :
    ⟪u_R, toEuclideanLin (Q * Qᵀ) u_T⟫_ℂ = 1 := by
  have hmulVec := (symmOuterAdd_takagi_mulVec_eq hu_R hu_T hQ hσ hTakagi).2
  have hlin : toEuclideanLin (Q * Qᵀ) u_T = u_R := congrArg (WithLp.toLp 2) hmulVec
  rw [hlin, inner_self_eq_norm_sq_to_K, hu_R]
  simp

/-- Under the hypotheses of `PaperLib.Matrix.symmOuterAdd_takagi_mulVec_eq`, the bilinear pairing
`star u_R.ofLp ⬝ᵥ ((Q * Qᵀ) *ᵥ u_T.ofLp)` equals `1`. -/
theorem symmOuterAdd_takagi_dotProduct_mul_transpose_self_eq_one {u_R u_T : EuclideanSpace ℂ ι}
    {Q : Matrix ι ι ℂ} {σ : ι → ℝ} (hu_R : ‖u_R‖ = 1) (hu_T : ‖u_T‖ = 1)
    (hQ : Q ∈ unitaryGroup ι ℂ) (hσ : ∀ i, 0 ≤ σ i)
    (hTakagi : symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ) :
    star u_R.ofLp ⬝ᵥ ((Q * Qᵀ) *ᵥ u_T.ofLp) = 1 := by
  have hmulVec := (symmOuterAdd_takagi_mulVec_eq hu_R hu_T hQ hσ hTakagi).2
  rw [hmulVec]
  have hinner : star u_R.ofLp ⬝ᵥ u_R.ofLp = ⟪u_R, u_R⟫_ℂ := by
    simp only [dotProduct, PiLp.inner_apply, Pi.star_apply, RCLike.inner_apply,
      ← Complex.star_def, mul_comm]
  rw [hinner, inner_self_eq_norm_sq_to_K, hu_R]
  simp

/-- Complete existence and alignment package via the Autonne–Takagi factorization of
`symmOuterAdd u_R.ofLp u_T.ofLp`: for any unit vectors `u_R, u_T : EuclideanSpace ℂ ι`, there
exist `Q ∈ Matrix.unitaryGroup ι ℂ` and `σ : ι → ℝ` (`∀ i, 0 ≤ σ i`) such that
`symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ`, `∑ i, σ i = 2`,
`Qᴴ *ᵥ u_R.ofLp = Qᵀ *ᵥ u_T.ofLp`, `IsUnitarySymm (Q * Qᵀ)`, `(Q * Qᵀ) *ᵥ u_T.ofLp = u_R.ofLp`,
and `star u_R.ofLp ⬝ᵥ ((Q * Qᵀ) *ᵥ u_T.ofLp) = 1`. -/
theorem exists_unitaryGroup_symmOuterAdd_alignment {u_R u_T : EuclideanSpace ℂ ι}
    (hu_R : ‖u_R‖ = 1) (hu_T : ‖u_T‖ = 1) :
    ∃ (Q : Matrix ι ι ℂ) (σ : ι → ℝ),
      Q ∈ unitaryGroup ι ℂ ∧
        (∀ i, 0 ≤ σ i) ∧
        symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ ∧
        ∑ i : ι, σ i = 2 ∧
        Qᴴ *ᵥ u_R.ofLp = Qᵀ *ᵥ u_T.ofLp ∧
        IsUnitarySymm (Q * Qᵀ) ∧
        (Q * Qᵀ) *ᵥ u_T.ofLp = u_R.ofLp ∧
        star u_R.ofLp ⬝ᵥ ((Q * Qᵀ) *ᵥ u_T.ofLp) = 1 := by
  obtain ⟨Q, σ, hQ, hσ, hTakagi⟩ :=
    IsSymm.exists_unitary_mul_diagonal_mul_transpose (isSymm_symmOuterAdd u_R.ofLp u_T.ofLp)
  let g_R : EuclideanSpace ℂ ι := WithLp.toLp 2 (Qᴴ *ᵥ u_R.ofLp)
  let g_T : EuclideanSpace ℂ ι := WithLp.toLp 2 (Qᵀ *ᵥ u_T.ofLp)
  have hQh : Qᴴ ∈ unitaryGroup ι ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hQ
  have hQT : Qᵀ ∈ unitaryGroup ι ℂ := transpose_mem_unitaryGroup_iff.mpr hQ
  have hg_R : ‖g_R‖ = 1 := (norm_toLp_unitary_mulVec hQh u_R).trans hu_R
  have hg_T : ‖g_T‖ = 1 := (norm_toLp_unitary_mulVec hQT u_T).trans hu_T
  have hdiag : symmOuterAdd g_R.ofLp g_T.ofLp = diagonal (fun i ↦ (σ i : ℂ)) :=
    symmOuterAdd_takagi_transformed_eq_diagonal hQ hTakagi
  have hsum : ∑ i : ι, σ i = 2 := symmOuterAdd_takagi_sum_sigma hg_R hg_T hσ hdiag
  have halign := symmOuterAdd_takagi_mulVec_eq hu_R hu_T hQ hσ hTakagi
  have hdot := symmOuterAdd_takagi_dotProduct_mul_transpose_self_eq_one hu_R hu_T hQ hσ hTakagi
  exact ⟨Q, σ, hQ, hσ, hTakagi, hsum, halign.1, isUnitarySymm_mul_transpose_self hQ,
    halign.2, hdot⟩

end SymmOuterAdd

/-! ### 4. Concrete `Fin 2` Witness for the Autonne–Takagi Factorization and Alignment -/

section FinTwoWitness

/-- Concrete `Fin 2` non-vacuity witness: for the orthogonal unit vectors `e₀, e₁` in
`EuclideanSpace ℂ (Fin 2)`, the symmetrized rank-2 outer product
`symmOuterAdd e₀.ofLp e₁.ofLp = !![0, 1; 1, 0]` is non-diagonal and complex symmetric, and admits
an explicit Autonne–Takagi factorization `Q * diagonal (fun _ ↦ 1) * Qᵀ` with
`Q ∈ Matrix.unitaryGroup (Fin 2) ℂ`, total singular-value sum `2`, and unitary symmetric factor
`Q * Qᵀ = !![0, 1; 1, 0]` mapping `e₁` to `e₀`. -/
private theorem exists_takagi_and_symmOuterAdd_witness_fin_two :
    ∃ (u_R u_T : EuclideanSpace ℂ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℝ),
      ‖u_R‖ = 1 ∧ ‖u_T‖ = 1 ∧ u_R ≠ u_T ∧
        symmOuterAdd u_R.ofLp u_T.ofLp 0 1 ≠ 0 ∧
        Q ∈ unitaryGroup (Fin 2) ℂ ∧
        (∀ i, 0 ≤ σ i) ∧
        symmOuterAdd u_R.ofLp u_T.ofLp = Q * diagonal (fun i ↦ (σ i : ℂ)) * Qᵀ ∧
        ∑ i : Fin 2, σ i = 2 ∧
        IsUnitarySymm (Q * Qᵀ) ∧
        (Q * Qᵀ) *ᵥ u_T.ofLp = u_R.ofLp := by
  let u_R : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let u_T : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hu_R : ‖u_R‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 0
  have hu_T : ‖u_T‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 1
  have hne : u_R ≠ u_T := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [u_R, u_T] at h0
  have hoff : symmOuterAdd u_R.ofLp u_T.ofLp 0 1 ≠ 0 := by
    simp [u_R, u_T, symmOuterAdd_apply, PiLp.ofLp_single]
  obtain ⟨Q, σ, hQ, hσ, hTakagi, hsum, _, hUS, hmulVec, _⟩ :=
    exists_unitaryGroup_symmOuterAdd_alignment hu_R hu_T
  exact ⟨u_R, u_T, Q, σ, hu_R, hu_T, hne, hoff, hQ, hσ, hTakagi, hsum, hUS, hmulVec⟩

end FinTwoWitness

end PaperLib.Matrix
