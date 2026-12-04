module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Matrix Real Parts, Euclidean Bridge, $\rho^*$ Support Functional, and Support Mappings

Hermitian real parts on complex C⋆-matrices, the isometric $\star$-algebra isomorphism
`CStarMatrix m m ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m)` (`toEuclideanCLM`,
`ofEuclideanCLM`), Winkler's support functional $\rho^*(A) = \inf\{t \ge 0 \mid \Re(A) \le t I\}$,
the attaining eigenspace $M_0(A)$, and abstract support mappings `OperatorSpace.IsSupportMapping`.

## Main declarations

- `CStarMatrix.rePart`: Hermitian real part $\Re(A) = \frac{1}{2}(A + A^*)$.
- `CStarMatrix.toEuclideanCLM`, `CStarMatrix.toEuclideanCLMStarAlgEquiv`,
  `CStarMatrix.ofEuclideanCLM`, `CStarMatrix.ofEuclideanCLM_apply_entry`,
  `CStarMatrix.inner_toEuclideanCLM_single`: isometric $\star$-algebra bridge between
  `CStarMatrix m m ℂ` and `EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m`.
- `CStarMatrix.rhoStar`, `CStarMatrix.re_inner_le_rhoStar`,
  `CStarMatrix.norm_rePart_le_of_rhoStar_le`, `CStarMatrix.rhoStar_eq_max_zero_sSup_inner`:
  Winkler's support functional $\rho^*$.
- `CStarMatrix.attainingEigenspace`, `CStarMatrix.mem_attainingEigenspace_iff_apply_eq_norm`,
  `CStarMatrix.nonempty_attainingEigenspace_of_rhoStar_eq_norm`: the attaining eigenspace
  $M_0(A)$ and its nonemptiness whenever $\rho^*(A) = \|A\|$ over a nonempty index type.
- `OperatorSpace.IsSupportMapping`, `OperatorSpace.norm_rePart_block_eq_of_isSupportMapping`:
  support mappings on abstract complex operator spaces.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology

/-! ### Section 1: Real Part, Euclidean Bridge, $\rho^*$, and $M_0$ on `CStarMatrix` -/

namespace CStarMatrix

section RePart

/-- The Hermitian real part $\Re(A) = \frac{1}{2}(A + A^*)$ of a complex C⋆-matrix
`A : CStarMatrix m m ℂ`. -/
def rePart {m : Type*} (A : CStarMatrix m m ℂ) : CStarMatrix m m ℂ :=
  (1 / 2 : ℂ) • (A + star A)

/-- Definitional unfolding of `CStarMatrix.rePart`. -/
theorem rePart_def {m : Type*} (A : CStarMatrix m m ℂ) :
    rePart A = (1 / 2 : ℂ) • (A + star A) := rfl

/-- Entrywise evaluation of `CStarMatrix.rePart`. -/
@[simp, grind =]
theorem rePart_apply {m : Type*} (A : CStarMatrix m m ℂ) (i j : m) :
    rePart A i j = (1 / 2 : ℂ) * (A i j + star (A j i)) := by
  simp [rePart, star_apply]

/-- `CStarMatrix.rePart A` is always self-adjoint. -/
theorem isSelfAdjoint_rePart {m : Type*} (A : CStarMatrix m m ℂ) : IsSelfAdjoint (rePart A) := by
  rw [IsSelfAdjoint, rePart, star_smul, star_add, star_star, add_comm]; norm_num

/-- Real part of the zero matrix is zero. -/
@[simp]
theorem rePart_zero {m : Type*} : rePart (0 : CStarMatrix m m ℂ) = 0 := by simp [rePart]

/-- Real part of the identity matrix is the identity matrix. -/
@[simp]
theorem rePart_one {m : Type*} [DecidableEq m] : rePart (1 : CStarMatrix m m ℂ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [rePart_apply, CStarMatrix.one_apply, hij, ne_comm]; norm_num

/-- `CStarMatrix.rePart` is additive. -/
theorem rePart_add {m : Type*} (A B : CStarMatrix m m ℂ) :
    rePart (A + B) = rePart A + rePart B := by
  simp only [rePart, star_add, smul_add]; abel

/-- `CStarMatrix.rePart` commutes with negation. -/
theorem rePart_neg {m : Type*} (A : CStarMatrix m m ℂ) : rePart (-A) = -rePart A := by
  simp only [rePart, star_neg, ← neg_add, smul_neg]

/-- `CStarMatrix.rePart` commutes with subtraction. -/
theorem rePart_sub {m : Type*} (A B : CStarMatrix m m ℂ) :
    rePart (A - B) = rePart A - rePart B := by
  rw [sub_eq_add_neg, rePart_add, rePart_neg, ← sub_eq_add_neg]

/-- `CStarMatrix.rePart` is `ℝ`-homogeneous. -/
theorem rePart_real_smul {m : Type*} (r : ℝ) (A : CStarMatrix m m ℂ) :
    rePart (r • A) = r • rePart A := by
  ext i j
  simp only [rePart_apply, smul_apply, Complex.real_smul, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  ring

/-- For a self-adjoint matrix, `CStarMatrix.rePart` is the identity. -/
theorem rePart_of_isSelfAdjoint {m : Type*} {A : CStarMatrix m m ℂ} (hA : IsSelfAdjoint A) :
    rePart A = A := by
  rw [rePart, hA.star_eq, ← two_smul ℂ A, smul_smul]; norm_num

/-- Norm of `CStarMatrix.rePart A` is at most `‖A‖`. -/
theorem norm_rePart_le {m : Type*} [Fintype m] (A : CStarMatrix m m ℂ) : ‖rePart A‖ ≤ ‖A‖ := by
  rw [rePart, norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hadd : ‖A + star A‖ ≤ 2 * ‖A‖ :=
    (norm_add_le A (star A)).trans (by rw [norm_star, two_mul])
  rw [hhalf]; linarith

/-- Compatibility of `CStarMatrix.rePart` with block flattening `blockNonUnitalStarAlgEquiv`. -/
theorem rePart_blockNonUnitalStarAlgEquiv {k m : Type*} [Fintype k] [Fintype m]
    (X : CStarMatrix k k (CStarMatrix m m ℂ)) :
    rePart (blockNonUnitalStarAlgEquiv X) =
      blockNonUnitalStarAlgEquiv ((1 / 2 : ℂ) • (X + star X)) := by
  simp only [rePart, map_smul, map_add, map_star]

end RePart

section EuclideanBridge

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Continuous linear map on `EuclideanSpace ℂ m` represented by `A : CStarMatrix m m ℂ`. -/
def toEuclideanCLM (A : CStarMatrix m m ℂ) :
    EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
  Matrix.toEuclideanRectCLM (CStarMatrix.ofMatrix.symm A)

/-- Definitional unfolding of `CStarMatrix.toEuclideanCLM`. -/
theorem toEuclideanCLM_def (A : CStarMatrix m m ℂ) :
    toEuclideanCLM A = Matrix.toEuclideanRectCLM (CStarMatrix.ofMatrix.symm A) := rfl

/-- `CStarMatrix.toEuclideanCLM A` agrees with `Matrix.toEuclideanCLM (ofMatrix.symm A)`. -/
theorem toEuclideanCLM_eq_matrix_toEuclideanCLM (A : CStarMatrix m m ℂ) :
    A.toEuclideanCLM = Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A) := by
  ext v i; rfl

/-- Canonical `⋆`-algebra equivalence `CStarMatrix m m ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ m →L[ℂ] ...)`. -/
def toEuclideanCLMStarAlgEquiv :
    CStarMatrix m m ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := m) (A := ℂ)).symm.trans (Matrix.toEuclideanCLM)

/-- Underlying function of `CStarMatrix.toEuclideanCLMStarAlgEquiv` is `CStarMatrix.toEuclideanCLM`.
-/
@[simp, grind =]
theorem toEuclideanCLMStarAlgEquiv_apply (A : CStarMatrix m m ℂ) :
    toEuclideanCLMStarAlgEquiv A = A.toEuclideanCLM :=
  (A.toEuclideanCLM_eq_matrix_toEuclideanCLM).symm

/-- Inverse $\star$-algebra isomorphism from `EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m` to
`CStarMatrix m m ℂ`. -/
def ofEuclideanCLM (T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) : CStarMatrix m m ℂ :=
  toEuclideanCLMStarAlgEquiv.symm T

/-- Definitional unfolding of `CStarMatrix.ofEuclideanCLM`. -/
theorem ofEuclideanCLM_def (T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :
    ofEuclideanCLM T = toEuclideanCLMStarAlgEquiv.symm T := rfl

/-- Round-trip `(ofEuclideanCLM T).toEuclideanCLM = T`. -/
@[simp] theorem toEuclideanCLM_ofEuclideanCLM (T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :
    (ofEuclideanCLM T).toEuclideanCLM = T := by
  rw [← toEuclideanCLMStarAlgEquiv_apply, ofEuclideanCLM_def, StarAlgEquiv.apply_symm_apply]

/-- Round-trip `ofEuclideanCLM A.toEuclideanCLM = A`. -/
@[simp] theorem ofEuclideanCLM_toEuclideanCLM (A : CStarMatrix m m ℂ) :
    ofEuclideanCLM A.toEuclideanCLM = A := by
  rw [ofEuclideanCLM_def, ← toEuclideanCLMStarAlgEquiv_apply, StarAlgEquiv.symm_apply_apply]

/-- `CStarMatrix.toEuclideanCLM` preserves the identity. -/
@[simp] theorem toEuclideanCLM_one : (1 : CStarMatrix m m ℂ).toEuclideanCLM = 1 := by
  rw [← toEuclideanCLMStarAlgEquiv_apply, map_one]

/-- `CStarMatrix.toEuclideanCLM` preserves zero. -/
@[simp] theorem toEuclideanCLM_zero : (0 : CStarMatrix m m ℂ).toEuclideanCLM = 0 := by
  rw [← toEuclideanCLMStarAlgEquiv_apply, map_zero]

/-- `CStarMatrix.toEuclideanCLM` preserves addition. -/
theorem toEuclideanCLM_add (A B : CStarMatrix m m ℂ) :
    (A + B).toEuclideanCLM = A.toEuclideanCLM + B.toEuclideanCLM := by
  simp only [← toEuclideanCLMStarAlgEquiv_apply, map_add]

/-- `CStarMatrix.toEuclideanCLM` preserves negation. -/
theorem toEuclideanCLM_neg (A : CStarMatrix m m ℂ) :
    (-A).toEuclideanCLM = -A.toEuclideanCLM := by
  simp only [← toEuclideanCLMStarAlgEquiv_apply, map_neg]

/-- `CStarMatrix.toEuclideanCLM` preserves subtraction. -/
theorem toEuclideanCLM_sub (A B : CStarMatrix m m ℂ) :
    (A - B).toEuclideanCLM = A.toEuclideanCLM - B.toEuclideanCLM := by
  simp only [← toEuclideanCLMStarAlgEquiv_apply, map_sub]

/-- `CStarMatrix.toEuclideanCLM` preserves complex scalar multiplication. -/
theorem toEuclideanCLM_smul (c : ℂ) (A : CStarMatrix m m ℂ) :
    (c • A).toEuclideanCLM = c • A.toEuclideanCLM := by
  simp only [← toEuclideanCLMStarAlgEquiv_apply, map_smul]

/-- `CStarMatrix.toEuclideanCLM` preserves real scalar multiplication. -/
theorem toEuclideanCLM_real_smul (r : ℝ) (A : CStarMatrix m m ℂ) :
    (r • A).toEuclideanCLM = r • A.toEuclideanCLM := by
  have h1 : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
  have h2 : r • A.toEuclideanCLM = (r : ℂ) • A.toEuclideanCLM := by
    ext v i; simp [Complex.real_smul]
  rw [h1, h2, toEuclideanCLM_smul]

/-- `CStarMatrix.toEuclideanCLM` preserves matrix multiplication. -/
theorem toEuclideanCLM_mul (A B : CStarMatrix m m ℂ) :
    (A * B).toEuclideanCLM = A.toEuclideanCLM * B.toEuclideanCLM := by
  simp only [← toEuclideanCLMStarAlgEquiv_apply, map_mul]

/-- `CStarMatrix.toEuclideanCLM` sends `star` to `ContinuousLinearMap.adjoint`. -/
theorem toEuclideanCLM_star (A : CStarMatrix m m ℂ) :
    (star A).toEuclideanCLM = A.toEuclideanCLM.adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← toEuclideanCLMStarAlgEquiv_apply, map_star,
    toEuclideanCLMStarAlgEquiv_apply]

/-- `CStarMatrix.toEuclideanCLM` is isometric for the operator norm. -/
@[simp] theorem norm_toEuclideanCLM (A : CStarMatrix m m ℂ) : ‖A.toEuclideanCLM‖ = ‖A‖ := by
  rw [← toEuclideanCLMStarAlgEquiv_apply]
  exact StarAlgEquiv.norm_map toEuclideanCLMStarAlgEquiv A

/-- `CStarMatrix.toEuclideanCLM` preserves and reflects the spectral order. -/
theorem toEuclideanCLM_le_iff (A B : CStarMatrix m m ℂ) :
    A.toEuclideanCLM ≤ B.toEuclideanCLM ↔ A ≤ B := by
  rw [← toEuclideanCLMStarAlgEquiv_apply, ← toEuclideanCLMStarAlgEquiv_apply]
  exact map_le_map_iff (toEuclideanCLMStarAlgEquiv (m := m))

/-- `CStarMatrix.toEuclideanCLM` preserves and reflects positivity. -/
@[simp] theorem toEuclideanCLM_nonneg_iff (A : CStarMatrix m m ℂ) :
    0 ≤ A.toEuclideanCLM ↔ 0 ≤ A := by
  simpa only [toEuclideanCLM_zero] using toEuclideanCLM_le_iff 0 A

/-- Quadratic-form entrywise formula for `A.toEuclideanCLM`. -/
theorem inner_toEuclideanCLM_apply (A : CStarMatrix m m ℂ) (η ξ : EuclideanSpace ℂ m) :
    ⟪η, A.toEuclideanCLM ξ⟫_ℂ = ∑ i : m, ∑ j : m, star (η.ofLp i) * A i j * ξ.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAi : (A.toEuclideanCLM ξ).ofLp i = ∑ j : m, A i j * ξ.ofLp j := by
    rw [toEuclideanCLM_eq_matrix_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct]
    rfl
  rw [Pi.star_apply, hAi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix-entry recovery from standard basis vectors:
`⟪e_i, A.toEuclideanCLM e_j⟫_ℂ = A i j`. -/
@[simp] theorem inner_toEuclideanCLM_single (A : CStarMatrix m m ℂ) (i j : m) :
    ⟪PiLp.single 2 i (1 : ℂ), A.toEuclideanCLM (PiLp.single 2 j (1 : ℂ))⟫_ℂ = A i j := by
  rw [inner_toEuclideanCLM_apply]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- Entrywise formula for `CStarMatrix.ofEuclideanCLM`:
`ofEuclideanCLM T i j = ⟪e_i, T e_j⟫_ℂ`. -/
@[simp, grind =] theorem ofEuclideanCLM_apply_entry
    (T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) (i j : m) :
    ofEuclideanCLM T i j = ⟪PiLp.single 2 i (1 : ℂ), T (PiLp.single 2 j (1 : ℂ))⟫_ℂ := by
  have h := inner_toEuclideanCLM_single (ofEuclideanCLM T) i j
  rw [toEuclideanCLM_ofEuclideanCLM] at h
  exact h.symm

/-- `rePart A` as a continuous linear map is `(1 / 2 : ℂ) • (A.toEuclideanCLM + adjoint)`. -/
theorem toEuclideanCLM_rePart (A : CStarMatrix m m ℂ) :
    (rePart A).toEuclideanCLM = (1 / 2 : ℂ) • (A.toEuclideanCLM + A.toEuclideanCLM.adjoint) := by
  rw [rePart_def, toEuclideanCLM_smul, toEuclideanCLM_add, toEuclideanCLM_star]

/-- The real part of the quadratic form of `rePart A` equals that of `A`. -/
@[simp] theorem re_inner_rePart_toEuclideanCLM (A : CStarMatrix m m ℂ) (η : EuclideanSpace ℂ m) :
    (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re = (⟪η, A.toEuclideanCLM η⟫_ℂ).re := by
  rw [toEuclideanCLM_rePart, _root_.smul_apply, _root_.add_apply,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm η (A.toEuclideanCLM η)]
  simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat,
    Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.add_re,
    Complex.conj_re, Complex.add_im, Complex.conj_im, zero_mul, sub_zero]
  ring

end EuclideanBridge

section RhoStar

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Winkler's support functional $\rho^*(A) = \inf \{t \ge 0 \mid \Re(A) \le t I\}$ on
`CStarMatrix m m ℂ`. -/
def rhoStar (A : CStarMatrix m m ℂ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) }

/-- Definitional unfolding of `CStarMatrix.rhoStar`. -/
theorem rhoStar_def (A : CStarMatrix m m ℂ) :
    rhoStar A = sInf { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) } := rfl

private lemma rhoStar_set_bddBelow (A : CStarMatrix m m ℂ) :
    BddBelow { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) } :=
  ⟨0, fun _ ht ↦ ht.1⟩

private lemma norm_rePart_mem_rhoStar_set (A : CStarMatrix m m ℂ) :
    ‖rePart A‖ ∈ { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) } := by
  refine ⟨norm_nonneg _, ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (isSelfAdjoint_rePart A).le_algebraMap_norm_self

private lemma rhoStar_set_closed (A : CStarMatrix m m ℂ) :
    IsClosed { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) } := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • (1 : CStarMatrix m m ℂ) - rePart A) :=
    Continuous.sub (Continuous.smul Complex.continuous_ofReal continuous_const) continuous_const
  have hpre : { t : ℝ | rePart A ≤ t • (1 : CStarMatrix m m ℂ) } =
      (fun t : ℝ ↦ (t : ℂ) • (1 : CStarMatrix m m ℂ) - rePart A) ⁻¹' { x | 0 ≤ x } := by
    ext t
    have hsm : t • (1 : CStarMatrix m m ℂ) = (t : ℂ) • 1 := by ext i j; simp [Complex.real_smul]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_nonneg, hsm]
  rw [show { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) } =
      Set.Ici (0 : ℝ) ∩ { t : ℝ | rePart A ≤ t • (1 : CStarMatrix m m ℂ) } from rfl, hpre]
  exact isClosed_Ici.inter (CStarAlgebra.isClosed_nonneg.preimage hcont)

private lemma rhoStar_mem_rhoStar_set (A : CStarMatrix m m ℂ) :
    rhoStar A ∈ { t : ℝ | 0 ≤ t ∧ rePart A ≤ t • (1 : CStarMatrix m m ℂ) } :=
  (rhoStar_set_closed A).csInf_mem ⟨‖rePart A‖, norm_rePart_mem_rhoStar_set A⟩
    (rhoStar_set_bddBelow A)

/-- `CStarMatrix.rhoStar A` is always nonnegative. -/
theorem rhoStar_nonneg (A : CStarMatrix m m ℂ) : 0 ≤ rhoStar A := (rhoStar_mem_rhoStar_set A).1

/-- The infimum in `CStarMatrix.rhoStar` is attained: `rePart A ≤ rhoStar A • 1`. -/
theorem rePart_le_rhoStar_smul_one (A : CStarMatrix m m ℂ) :
    rePart A ≤ rhoStar A • (1 : CStarMatrix m m ℂ) := (rhoStar_mem_rhoStar_set A).2

/-- Threshold characterization of `CStarMatrix.rhoStar A ≤ t` for `0 ≤ t`. -/
theorem rhoStar_le_iff {A : CStarMatrix m m ℂ} {t : ℝ} (ht : 0 ≤ t) :
    rhoStar A ≤ t ↔ rePart A ≤ t • (1 : CStarMatrix m m ℂ) := by
  refine ⟨fun hle ↦ (rePart_le_rhoStar_smul_one A).trans ?_, fun hle ↦ ?_⟩
  · rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hle) zero_le_one
  · exact csInf_le (rhoStar_set_bddBelow A) ⟨ht, hle⟩

/-- `CStarMatrix.rhoStar A` is at most `‖rePart A‖`. -/
theorem rhoStar_le_norm_rePart (A : CStarMatrix m m ℂ) : rhoStar A ≤ ‖rePart A‖ :=
  csInf_le (rhoStar_set_bddBelow A) (norm_rePart_mem_rhoStar_set A)

/-- `CStarMatrix.rhoStar A` is at most `‖A‖`. -/
theorem rhoStar_le_norm (A : CStarMatrix m m ℂ) : rhoStar A ≤ ‖A‖ :=
  (rhoStar_le_norm_rePart A).trans (norm_rePart_le A)

/-- `CStarMatrix.rhoStar` of the zero matrix is `0`. -/
@[simp] theorem rhoStar_zero : rhoStar (0 : CStarMatrix m m ℂ) = 0 :=
  le_antisymm (by simpa using rhoStar_le_norm (0 : CStarMatrix m m ℂ)) (rhoStar_nonneg _)

/-- Subadditivity of `CStarMatrix.rhoStar`. -/
theorem rhoStar_add_le (A B : CStarMatrix m m ℂ) :
    rhoStar (A + B) ≤ rhoStar A + rhoStar B := by
  refine (rhoStar_le_iff (add_nonneg (rhoStar_nonneg A) (rhoStar_nonneg B))).mpr ?_
  rw [rePart_add, add_smul]
  exact add_le_add (rePart_le_rhoStar_smul_one A) (rePart_le_rhoStar_smul_one B)

/-- Positive homogeneity of `CStarMatrix.rhoStar` for `0 ≤ c : ℝ`. -/
theorem rhoStar_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (A : CStarMatrix m m ℂ) :
    rhoStar (c • A) = c * rhoStar A := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  refine le_antisymm ?_ ?_
  · rw [rhoStar_le_iff (mul_nonneg hc (rhoStar_nonneg A)), rePart_real_smul, ← smul_smul]
    exact smul_le_smul_of_nonneg_left (rePart_le_rhoStar_smul_one A) hc
  · rw [← le_div_iff₀' hcpos, rhoStar_le_iff (div_nonneg (rhoStar_nonneg _) hc)]
    have h := smul_le_smul_of_nonneg_left (rePart_le_rhoStar_smul_one (c • A))
      (inv_nonneg.mpr hc)
    rw [rePart_real_smul, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul, smul_smul,
      inv_mul_eq_div] at h
    exact h

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Quadratic-form upper bound from `CStarMatrix.rhoStar`:
`(⟪η, A.toEuclideanCLM η⟫_ℂ).re ≤ rhoStar A * ‖η‖ ^ 2` for every vector `η`. -/
theorem re_inner_le_rhoStar (A : CStarMatrix m m ℂ) (η : EuclideanSpace ℂ m) :
    (⟪η, A.toEuclideanCLM η⟫_ℂ).re ≤ rhoStar A * ‖η‖ ^ 2 := by
  have hle : 0 ≤ (rhoStar A • (1 : CStarMatrix m m ℂ) - rePart A).toEuclideanCLM :=
    (toEuclideanCLM_nonneg_iff _).mpr (sub_nonneg.mpr (rePart_le_rhoStar_smul_one A))
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hle
  have hre := hle.re_inner_nonneg_right η
  rw [toEuclideanCLM_sub, toEuclideanCLM_real_smul, toEuclideanCLM_one,
    _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right] at hre
  have hsm : A.rhoStar • η = (A.rhoStar : ℂ) • η := by ext i; simp [Complex.real_smul]
  rw [hsm, inner_smul_right, inner_self_eq_ofReal_norm_sq (v := η), RCLike.re_to_complex,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, re_inner_rePart_toEuclideanCLM, sub_nonneg] at hre
  exact hre

/-- Sufficient unit-vector Rayleigh-quotient condition for `CStarMatrix.rhoStar A ≤ t`. -/
theorem rhoStar_le_of_forall_re_inner_le {A : CStarMatrix m m ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ η : EuclideanSpace ℂ m, ‖η‖ = 1 → (⟪η, A.toEuclideanCLM η⟫_ℂ).re ≤ t) :
    rhoStar A ≤ t := by
  refine (rhoStar_le_iff ht).mpr ((toEuclideanCLM_le_iff _ _).mp ?_)
  rw [← sub_nonneg, ← toEuclideanCLM_sub, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro η
  have hsa : IsSelfAdjoint (t • (1 : CStarMatrix m m ℂ) - rePart A) := by
    have h1 : IsSelfAdjoint (t • (1 : CStarMatrix m m ℂ)) := by
      rw [IsSelfAdjoint]; ext i j
      by_cases hij : i = j <;> simp [star_apply, Complex.real_smul, hij, eq_comm]
    exact h1.sub (isSelfAdjoint_rePart A)
  have hflip : ⟪(t • (1 : CStarMatrix m m ℂ) - rePart A).toEuclideanCLM η, η⟫_ℂ =
      ⟪η, (t • (1 : CStarMatrix m m ℂ) - rePart A).toEuclideanCLM η⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← toEuclideanCLM_star, hsa.star_eq]
  have him : (⟪η, (t • (1 : CStarMatrix m m ℂ) - rePart A).toEuclideanCLM η⟫_ℂ).im = 0 := by
    have hsym :=
      (inner_conj_symm (𝕜 := ℂ) η ((t • (1 : CStarMatrix m m ℂ) - rePart A).toEuclideanCLM η)).symm
    rw [hflip] at hsym
    have hconj := congrArg Complex.im hsym; simp only [Complex.conj_im] at hconj; linarith
  have hre : 0 ≤ (⟪η, (t • (1 : CStarMatrix m m ℂ) - rePart A).toEuclideanCLM η⟫_ℂ).re := by
    rw [toEuclideanCLM_sub, toEuclideanCLM_real_smul, toEuclideanCLM_one,
      _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right]
    have hsm : t • η = (t : ℂ) • η := by ext i; simp [Complex.real_smul]
    rw [hsm, inner_smul_right, inner_self_eq_ofReal_norm_sq (v := η), Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re, re_inner_rePart_toEuclideanCLM, sub_nonneg]
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    · have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
      let u : EuclideanSpace ℂ m := ((‖η‖⁻¹ : ℝ) : ℂ) • η
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu_le := h u hu
      have hquad :
          (⟪u, A.toEuclideanCLM u⟫_ℂ).re = (‖η‖ ^ 2)⁻¹ * (⟪η, A.toEuclideanCLM η⟫_ℂ).re := by
        simp only [u, inner_smul_left, inner_smul_right, map_smul, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, ← inv_pow, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hquad, inv_mul_le_iff₀ (sq_pos_of_pos hnorm_pos)] at hu_le
      simpa [mul_comm] using hu_le
  rw [hflip]
  exact ⟨Complex.ext rfl him.symm, hre⟩

/-- If `rhoStar A ≤ r` and `rhoStar (-A) ≤ r`, then `‖rePart A‖ ≤ r`. -/
theorem norm_rePart_le_of_rhoStar_le {A : CStarMatrix m m ℂ} {r : ℝ}
    (h1 : rhoStar A ≤ r) (h2 : rhoStar (-A) ≤ r) : ‖rePart A‖ ≤ r := by
  have hr : 0 ≤ r := (rhoStar_nonneg A).trans h1
  rw [← norm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun y ↦ ?_
  by_cases hy : (rePart A).toEuclideanCLM y = 0
  · rw [hy, norm_zero]; exact mul_nonneg hr (norm_nonneg y)
  have hinner_bound (z : EuclideanSpace ℂ m) :
      ‖⟪z, (rePart A).toEuclideanCLM z⟫_ℂ‖ ≤ r * ‖z‖ ^ 2 := by
    have him : (⟪z, (rePart A).toEuclideanCLM z⟫_ℂ).im = 0 := by
      have hsym : ⟪z, (rePart A).toEuclideanCLM z⟫_ℂ =
          starRingEnd ℂ ⟪z, (rePart A).toEuclideanCLM z⟫_ℂ := by
        calc ⟪z, (rePart A).toEuclideanCLM z⟫_ℂ
            = ⟪(rePart A).toEuclideanCLM.adjoint z, z⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = ⟪(rePart A).toEuclideanCLM z, z⟫_ℂ := by
              rw [← toEuclideanCLM_star, (isSelfAdjoint_rePart A).star_eq]
          _ = starRingEnd ℂ ⟪z, (rePart A).toEuclideanCLM z⟫_ℂ := (inner_conj_symm _ _).symm
      have h := congrArg Complex.im hsym; simp only [Complex.conj_im] at h; linarith
    have hre_pos : (⟪z, (rePart A).toEuclideanCLM z⟫_ℂ).re ≤ r * ‖z‖ ^ 2 := by
      rw [re_inner_rePart_toEuclideanCLM]
      exact (re_inner_le_rhoStar A z).trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    have hre_neg : -(⟪z, (rePart A).toEuclideanCLM z⟫_ℂ).re ≤ r * ‖z‖ ^ 2 := by
      have hneg := re_inner_le_rhoStar (-A) z
      rw [toEuclideanCLM_neg, _root_.neg_apply, inner_neg_right, Complex.neg_re,
        ← re_inner_rePart_toEuclideanCLM] at hneg
      exact hneg.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    rw [show ⟪z, (rePart A).toEuclideanCLM z⟫_ℂ =
        ((⟪z, (rePart A).toEuclideanCLM z⟫_ℂ).re : ℂ) from Complex.ext rfl him,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, hre_pos⟩
  have hpol (x z : EuclideanSpace ℂ m) :
      (⟪x, (rePart A).toEuclideanCLM z⟫_ℂ).re ≤ (r / 2) * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
    have hre_eq : (⟪x, (rePart A).toEuclideanCLM z⟫_ℂ).re =
        (1 / 4 : ℝ) * ((⟪x + z, (rePart A).toEuclideanCLM (x + z)⟫_ℂ).re -
          (⟪x - z, (rePart A).toEuclideanCLM (x - z)⟫_ℂ).re) := by
      have hsym : (⟪z, (rePart A).toEuclideanCLM x⟫_ℂ).re =
          (⟪x, (rePart A).toEuclideanCLM z⟫_ℂ).re := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← toEuclideanCLM_star,
          (isSelfAdjoint_rePart A).star_eq, ← inner_conj_symm, Complex.conj_re]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        Complex.add_re, Complex.sub_re, hsym]; ring
    have hb1 := (Complex.re_le_norm _).trans (hinner_bound (x + z))
    have hb2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hinner_bound (x - z)))
    have hpar := parallelogram_law_with_norm ℂ x z
    calc (⟪x, (rePart A).toEuclideanCLM z⟫_ℂ).re
        = (1 / 4 : ℝ) * ((⟪x + z, (rePart A).toEuclideanCLM (x + z)⟫_ℂ).re -
            (⟪x - z, (rePart A).toEuclideanCLM (x - z)⟫_ℂ).re) := hre_eq
      _ ≤ (1 / 4 : ℝ) * (r * ‖x + z‖ ^ 2 + r * ‖x - z‖ ^ 2) := by linarith
      _ = (r / 2) * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by rw [show r * ‖x + z‖ ^ 2 + r * ‖x - z‖ ^ 2 =
          r * (‖x + z‖ ^ 2 + ‖x - z‖ ^ 2) by ring, hpar]; ring
  let w := (rePart A).toEuclideanCLM y
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hy
  let x : EuclideanSpace ℂ m := (‖y‖ / ‖w‖ : ℂ) • w
  have hxnorm : ‖x‖ = ‖y‖ := by
    rw [norm_smul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hwnorm.le,
      div_mul_cancel₀ _ hwnorm.ne']
  have hxy := hpol x y
  rw [hxnorm] at hxy
  have hinner_val : (⟪x, w⟫_ℂ).re = ‖y‖ * ‖w‖ := by
    rw [show x = ((‖y‖ / ‖w‖ : ℝ) : ℂ) • w by simp [x], inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq (v := w), Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
    field_simp [hwnorm.ne']
  rw [show (rePart A).toEuclideanCLM y = w from rfl, hinner_val] at hxy
  have hypos : 0 < ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero] at hy; exact absurd rfl hy
    · exact norm_pos_iff.mpr hy0
  nlinarith

/-- Variational Rayleigh-quotient characterization of `CStarMatrix.rhoStar` when `[Nonempty m]`. -/
theorem rhoStar_eq_max_zero_sSup_inner [Nonempty m] (A : CStarMatrix m m ℂ) :
    rhoStar A = max 0 (sSup { x : ℝ | ∃ η : EuclideanSpace ℂ m, ‖η‖ = 1 ∧
      x = (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re }) := by
  let S := { x : ℝ | ∃ η : EuclideanSpace ℂ m, ‖η‖ = 1 ∧
    x = (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re }
  have hSne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty m›; exact ⟨_, PiLp.single 2 i₀ 1, by simp, rfl⟩
  have hSbdd : BddAbove S := ⟨‖rePart A‖, by
    rintro _ ⟨η, hη, rfl⟩
    calc (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re
        ≤ ‖⟪η, (rePart A).toEuclideanCLM η⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖η‖ * ‖(rePart A).toEuclideanCLM η‖ := norm_inner_le_norm _ _
      _ ≤ ‖η‖ * (‖(rePart A).toEuclideanCLM‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left ((rePart A).toEuclideanCLM.le_opNorm η) (norm_nonneg _)
      _ = ‖rePart A‖ := by rw [hη, norm_toEuclideanCLM]; ring⟩
  refine le_antisymm ?_ (max_le (rhoStar_nonneg A) (csSup_le hSne ?_))
  · refine rhoStar_le_of_forall_re_inner_le (le_max_left 0 (sSup S)) fun η hη ↦ ?_
    rw [← re_inner_rePart_toEuclideanCLM]
    exact (le_csSup hSbdd ⟨η, hη, rfl⟩).trans (le_max_right 0 (sSup S))
  · rintro _ ⟨η, hη, rfl⟩
    rw [re_inner_rePart_toEuclideanCLM]
    simpa [hη] using re_inner_le_rhoStar A η

end RhoStar

section AttainingEigenspace

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The set $M_0(A) = \{\eta \in \mathbb{C}^m \mid \|\eta\| = 1 \text{ and }
\langle \eta, \Re(A)\eta \rangle = \|A\|\}$ of norm-one vectors attaining $\|A\|$ on $\Re(A)$. -/
def attainingEigenspace (A : CStarMatrix m m ℂ) : Set (EuclideanSpace ℂ m) :=
  { η | ‖η‖ = 1 ∧ (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re = ‖A‖ }

/-- Definitional unfolding of `CStarMatrix.attainingEigenspace`. -/
theorem attainingEigenspace_def (A : CStarMatrix m m ℂ) :
    attainingEigenspace A =
      { η | ‖η‖ = 1 ∧ (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re = ‖A‖ } := rfl

/-- Membership criterion for `CStarMatrix.attainingEigenspace`. -/
@[simp, grind =]
theorem mem_attainingEigenspace_iff (A : CStarMatrix m m ℂ) (η : EuclideanSpace ℂ m) :
    η ∈ attainingEigenspace A ↔
      ‖η‖ = 1 ∧ (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re = ‖A‖ := Iff.rfl

/-- For any unit vector `η` and any matrix `A` (including `A = 0`), attaining `‖A‖` on `rePart A`
is equivalent to being an eigenvector `A η = ‖A‖ η`. -/
theorem mem_attainingEigenspace_iff_apply_eq_norm (A : CStarMatrix m m ℂ)
    {η : EuclideanSpace ℂ m} (hη : ‖η‖ = 1) :
    (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re = ‖A‖ ↔
      A.toEuclideanCLM η = (‖A‖ : ℂ) • η := by
  refine ⟨fun hre ↦ ?_, fun heig ↦ ?_⟩
  · rw [re_inner_rePart_toEuclideanCLM] at hre
    have hle_norm : ‖A.toEuclideanCLM η‖ ≤ ‖A‖ := by
      have h := A.toEuclideanCLM.le_opNorm η
      rwa [hη, mul_one, norm_toEuclideanCLM] at h
    have hexp : ‖A.toEuclideanCLM η - (‖A‖ : ℂ) • η‖ ^ 2 =
        ‖A.toEuclideanCLM η‖ ^ 2 - 2 * ‖A‖ * (⟪η, A.toEuclideanCLM η⟫_ℂ).re +
          ‖A‖ ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_eq_ofReal_norm_sq (v := A.toEuclideanCLM η),
        inner_self_eq_ofReal_norm_sq (v := η), ← inner_conj_symm η (A.toEuclideanCLM η)]
      simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        zero_mul, sub_zero]
      ring
    have hsq_le : ‖A.toEuclideanCLM η‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
    have hle0 : ‖A.toEuclideanCLM η - (‖A‖ : ℂ) • η‖ ^ 2 ≤ 0 := by
      rw [hexp, hre, hη, one_pow, mul_one]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))))
  · rw [re_inner_rePart_toEuclideanCLM, heig, inner_smul_right,
      inner_self_eq_ofReal_norm_sq (v := η), hη]
    simp

/-- Characterization of `CStarMatrix.attainingEigenspace` as unit eigenvectors with eigenvalue
`‖A‖`. -/
theorem mem_attainingEigenspace_iff_norm_one_and_apply_eq_norm (A : CStarMatrix m m ℂ)
    (η : EuclideanSpace ℂ m) :
    η ∈ attainingEigenspace A ↔ ‖η‖ = 1 ∧ A.toEuclideanCLM η = (‖A‖ : ℂ) • η :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (mem_attainingEigenspace_iff_apply_eq_norm A h1).mp h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, (mem_attainingEigenspace_iff_apply_eq_norm A h1).mpr h2⟩⟩

/-- Whenever `[Nonempty m]` and `rhoStar A = ‖A‖`, the attaining eigenspace `attainingEigenspace A`
is nonempty. -/
theorem nonempty_attainingEigenspace_of_rhoStar_eq_norm [Nonempty m] {A : CStarMatrix m m ℂ}
    (hrho : rhoStar A = ‖A‖) : (attainingEigenspace A).Nonempty := by
  by_cases hA : A = 0
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    refine ⟨PiLp.single 2 i₀ 1, by simp, ?_⟩
    rw [hA, rePart_zero, toEuclideanCLM_zero, _root_.zero_apply, inner_zero_right,
      Complex.zero_re, norm_zero]
  · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    let S := Metric.sphere (0 : EuclideanSpace ℂ m) 1
    have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hSc : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℂ m) 1
    let f : EuclideanSpace ℂ m → ℝ := fun η ↦ (⟪η, (rePart A).toEuclideanCLM η⟫_ℂ).re
    have hf_cont : Continuous f :=
      Complex.continuous_re.comp
        (Continuous.inner continuous_id (rePart A).toEuclideanCLM.continuous)
    obtain ⟨η₀, hη₀_mem, hη₀_max⟩ := hSc.exists_isMaxOn hSne hf_cont.continuousOn
    have hη₀_norm : ‖η₀‖ = 1 := by simpa [S] using hη₀_mem
    have hf_eq : f η₀ = sSup { x : ℝ | ∃ η : EuclideanSpace ℂ m, ‖η‖ = 1 ∧ x = f η } := by
      refine le_antisymm (le_csSup ⟨‖rePart A‖, by
        rintro _ ⟨η, hη, rfl⟩
        calc f η ≤ ‖⟪η, (rePart A).toEuclideanCLM η⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖η‖ * ‖(rePart A).toEuclideanCLM η‖ := norm_inner_le_norm _ _
          _ ≤ ‖η‖ * (‖(rePart A).toEuclideanCLM‖ * ‖η‖) :=
              mul_le_mul_of_nonneg_left ((rePart A).toEuclideanCLM.le_opNorm η) (norm_nonneg _)
          _ = ‖rePart A‖ := by rw [hη, norm_toEuclideanCLM]; ring⟩ ⟨η₀, hη₀_norm, rfl⟩)
        (csSup_le ⟨f η₀, η₀, hη₀_norm, rfl⟩ fun _ ⟨η, hη, h⟩ ↦ h ▸ hη₀_max (by simpa [S] using hη))
    have hmax := rhoStar_eq_max_zero_sSup_inner A
    rw [hrho, ← hf_eq] at hmax
    rcases le_or_gt (f η₀) 0 with hf0 | hf0
    · rw [max_eq_left hf0] at hmax; linarith
    · rw [max_eq_right hf0.le] at hmax; exact ⟨η₀, hη₀_norm, hmax.symm⟩

/-- For a self-adjoint matrix over a nonempty index type, `rhoStar A = ‖A‖` implies nonemptiness of
`attainingEigenspace A`. -/
theorem nonempty_attainingEigenspace_of_isSelfAdjoint_of_rhoStar_eq_norm [Nonempty m]
    {A : CStarMatrix m m ℂ} (_hA : IsSelfAdjoint A) (hrho : rhoStar A = ‖A‖) :
    (attainingEigenspace A).Nonempty :=
  nonempty_attainingEigenspace_of_rhoStar_eq_norm hrho

end AttainingEigenspace

end CStarMatrix

/-! ### Section 2: Support Mappings on Abstract Operator Spaces -/

namespace OperatorSpace

section SupportMapping

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [OperatorSpace ℂ V]

/-- A continuous linear map `φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` is a **support mapping**
for `v : Matrix (Fin n) (Fin n) V` if $\rho^*(\varphi_k(w)) \le \|w\|_k$ for all $k \in \mathbb{N}$
and $w \in M_k(V)$, and $\rho^*(\varphi_n(v)) = \|v\|_n$. -/
def IsSupportMapping (n : ℕ) (v : Matrix (Fin n) (Fin n) V)
    (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ (k : ℕ) (w : Matrix (Fin k) (Fin k) V),
    CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (w.map φ))) ≤
      OperatorSpace.matrixNorm ℂ k k w) ∧
    CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (v.map φ))) =
      OperatorSpace.matrixNorm ℂ n n v

/-- Definitional unfolding of `OperatorSpace.IsSupportMapping`. -/
theorem isSupportMapping_def (n : ℕ) (v : Matrix (Fin n) (Fin n) V)
    (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    IsSupportMapping n v φ ↔
      (∀ (k : ℕ) (w : Matrix (Fin k) (Fin k) V),
        CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (w.map φ))) ≤ OperatorSpace.matrixNorm ℂ k k w) ∧
        CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (v.map φ))) = OperatorSpace.matrixNorm ℂ n n v := Iff.rfl

/-- Characterization of `OperatorSpace.IsSupportMapping`. -/
@[simp, grind =]
theorem isSupportMapping_iff (n : ℕ) (v : Matrix (Fin n) (Fin n) V)
    (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    IsSupportMapping n v φ ↔
      (∀ (k : ℕ) (w : Matrix (Fin k) (Fin k) V),
        CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (w.map φ))) ≤ OperatorSpace.matrixNorm ℂ k k w) ∧
        CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (v.map φ))) = OperatorSpace.matrixNorm ℂ n n v := Iff.rfl

/-- For any support mapping `φ` and any `k × k` matrix `w`,
`‖rePart (block (w.map φ))‖ ≤ matrixNorm ℂ k k w`. -/
theorem norm_rePart_block_le_of_isSupportMapping {n : ℕ} {v : Matrix (Fin n) (Fin n) V}
    {φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ} (hφ : IsSupportMapping n v φ)
    (k : ℕ) (w : Matrix (Fin k) (Fin k) V) :
    ‖CStarMatrix.rePart (CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (w.map φ)))‖ ≤ OperatorSpace.matrixNorm ℂ k k w := by
  have hneg_block :
      -CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (w.map φ)) =
        CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix ((-w).map φ)) := by
    rw [← map_neg]; congr 1; ext i j a b; simp [Matrix.map_apply]
  have h1 := hφ.1 k w
  have h2 := hφ.1 k (-w)
  rw [OperatorSpace.matrixNorm_neg, ← hneg_block] at h2
  exact CStarMatrix.norm_rePart_le_of_rhoStar_le h1 h2

/-- At the supported matrix `v`, `‖rePart (block (v.map φ))‖ = matrixNorm ℂ n n v`. -/
theorem norm_rePart_block_eq_of_isSupportMapping {n : ℕ} {v : Matrix (Fin n) (Fin n) V}
    {φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ} (hφ : IsSupportMapping n v φ) :
    ‖CStarMatrix.rePart (CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (v.map φ)))‖ = OperatorSpace.matrixNorm ℂ n n v := by
  refine le_antisymm (norm_rePart_block_le_of_isSupportMapping hφ n v) ?_
  rw [← hφ.2]
  exact CStarMatrix.rhoStar_le_norm_rePart _

end SupportMapping

end OperatorSpace

end
