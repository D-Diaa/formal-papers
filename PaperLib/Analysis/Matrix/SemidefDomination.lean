module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.PrimaryMatrixFunction.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Semidefinite Domination and Generalized Pencil Eigenvalues

For real symmetric positive-semidefinite matrices $H, G \in M_n(\mathbb{R})$, this module
establishes the semidefinite domination criterion
$(\exists c \ge 0,\; H \le c\,G) \iff \ker G \le \ker H$, identifies the least domination
constant `Matrix.semidefDomConst H G` via the generalized Rayleigh quotient supremum, and proves
that on any basis matrix $Y$ of $(\ker G)^\perp$ with $G \ne 0$, the reduced pencil
$(Y^\top H Y, Y^\top G Y)$ is symmetric positive-semidefinite/positive-definite and attains
`Matrix.semidefDomConst H G` as its largest generalized eigenvalue (equivalently, the largest
eigenvalue of $(Y^\top G Y)^{-1/2} (Y^\top H Y) (Y^\top G Y)^{-1/2}$).

## Main declarations

- `Matrix.semidefDomConst`, `Matrix.semidefDomConst_def`, `Matrix.semidefDomConst_of_ne_zero`,
  `Matrix.semidefDomConst_zero_left`, `Matrix.semidefDomConst_zero_right`,
  `Matrix.semidefDomConst_nonneg`: generalized Rayleigh domination constant `c_*(H, G)`.
- `Matrix.PosSemidef.transpose_mul_mul_same`,
  `Matrix.PosSemidef.isSymm_transpose_mul_mul_same`,
  `Matrix.PosSemidef.exists_orthonormal_orthogKer_basis`,
  `Matrix.PosSemidef.posDef_orthogKer_basis`,
  `Matrix.nonempty_of_range_toEuclideanLin_eq_orthogKer`: orthonormal basis of `(ker G)⊥` and
  positivity/nonemptiness of the reduced pencil `(Yᵀ * H * Y, Yᵀ * G * Y)`.
- `Matrix.PosSemidef.semidefDomConst_eq_sSup_reduced`,
  `Matrix.PosSemidef.semidefDomConst_eq_maxEigenvalue`,
  `Matrix.PosSemidef.exists_isPencilEigenpair_semidefDomConst`,
  `Matrix.PosSemidef.semidefDomConst_eq_sSup_range_of_isPencilEigenbasis`: generalized Rayleigh
  and spectral characterizations on `(ker G)⊥`.
- `Matrix.PosSemidef.le_semidefDomConst_smul`, `Matrix.PosSemidef.isLeast_semidefDomConst`,
  `Matrix.PosSemidef.exists_le_smul_iff_ker_le`,
  `Matrix.PosSemidef.semidefDomConst_eq_zero_of_eq_zero`: semidefinite domination criterion and
  extremality of `Matrix.semidefDomConst`.
- `Matrix.semidefDomConst_fin_two_pos_witness`, `Matrix.semidefDomConst_fin_two_neg_witness`:
  concrete `Fin 2` positive and negative kernel-inclusion sharpness witnesses.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis IsPencilEigenpair isPencilEigenbasis_iff
  isPencilEigenpair_iff)

/-! ### 1. Semidefinite Domination Constant -/

section SemidefDomConst

variable {n : Type*} [Fintype n]

/-- The **semidefinite domination constant** `c_*(H, G)` for real matrices `H, G : Matrix n n ℝ`,
defined as `0` when `G = 0` and otherwise as the supremum of the generalized Rayleigh quotient
`(v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (G *ᵥ v))` over all vectors `v` with `G *ᵥ v ≠ 0`. -/
noncomputable def semidefDomConst (H G : Matrix n n ℝ) : ℝ :=
  by classical
  exact (if G = 0 then 0 else
    sSup ({ r : ℝ | ∃ v : n → ℝ, G *ᵥ v ≠ 0 ∧ r = (v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (G *ᵥ v)) }))

/-- Definitional unfolding of `Matrix.semidefDomConst`. -/
theorem semidefDomConst_def (H G : Matrix n n ℝ) :
    semidefDomConst H G =
      (by classical exact (if G = 0 then 0 else
        sSup ({ r : ℝ | ∃ v : n → ℝ,
          G *ᵥ v ≠ 0 ∧ r = (v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (G *ᵥ v)) }))) :=
  rfl

/-- Unfolding `Matrix.semidefDomConst` when `G ≠ 0`. -/
theorem semidefDomConst_of_ne_zero (H : Matrix n n ℝ) {G : Matrix n n ℝ} (hG : G ≠ 0) :
    semidefDomConst H G =
      sSup { r : ℝ | ∃ v : n → ℝ, G *ᵥ v ≠ 0 ∧ r = (v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (G *ᵥ v)) } := by
  classical
  simp [semidefDomConst_def, hG]

private lemma exists_mulVec_ne_zero_of_ne_zero {G : Matrix n n ℝ} (hG : G ≠ 0) :
    ∃ v : n → ℝ, G *ᵥ v ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hG
  ext i j
  have hv := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using hv

/-- `Matrix.semidefDomConst` vanishes when the dominated matrix `H` is `0`. -/
@[simp, grind =]
theorem semidefDomConst_zero_left (G : Matrix n n ℝ) :
    semidefDomConst (0 : Matrix n n ℝ) G = 0 := by
  classical
  by_cases hG : G = 0
  · simp [semidefDomConst_def, hG]
  · rw [semidefDomConst_of_ne_zero _ hG]
    obtain ⟨v₀, hv₀⟩ := exists_mulVec_ne_zero_of_ne_zero hG
    have hset :
        { r : ℝ | ∃ v : n → ℝ, G *ᵥ v ≠ 0 ∧
          r = (v ⬝ᵥ ((0 : Matrix n n ℝ) *ᵥ v)) / (v ⬝ᵥ (G *ᵥ v)) } = {0} := by
      ext r
      simp only [zero_mulVec, dotProduct_zero, zero_div, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨v₀, hv₀, hr⟩⟩
    rw [hset, csSup_singleton]

/-- `Matrix.semidefDomConst` vanishes when the dominating matrix `G` is `0`. -/
@[simp, grind =]
theorem semidefDomConst_zero_right (H : Matrix n n ℝ) :
    semidefDomConst H (0 : Matrix n n ℝ) = 0 := by
  classical
  simp [semidefDomConst_def]

/-- For positive-semidefinite matrices `H` and `G`, `0 ≤ semidefDomConst H G`. -/
theorem semidefDomConst_nonneg {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ semidefDomConst H G := by
  by_cases hG0 : G = 0
  · simp [hG0]
  · rw [semidefDomConst_of_ne_zero H hG0]
    set S : Set ℝ :=
      { r : ℝ | ∃ v : n → ℝ, G *ᵥ v ≠ 0 ∧ r = (v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ (G *ᵥ v)) }
    by_cases hbdd : BddAbove S
    · obtain ⟨v₀, hv₀⟩ := exists_mulVec_ne_zero_of_ne_zero hG0
      have hH_nn : 0 ≤ v₀ ⬝ᵥ (H *ᵥ v₀) := by
        simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg v₀
      have hG_nn : 0 ≤ v₀ ⬝ᵥ (G *ᵥ v₀) := by
        simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg v₀
      exact (div_nonneg hH_nn hG_nn).trans (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

end SemidefDomConst

/-! ### 2. Orthogonal Kernel Complement Basis and Generalized Pencil Characterization -/

section PencilCharacterization

/-- Right real congruence `Yᵀ * H * Y` preserves positive semidefiniteness for any rectangular
matrix `Y`. -/
theorem PosSemidef.transpose_mul_mul_same {n k : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (Y : Matrix n k ℝ) :
    (Yᵀ * H * Y).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same Y

/-- Right real congruence `Yᵀ * H * Y` of a positive-semidefinite matrix is symmetric. -/
theorem PosSemidef.isSymm_transpose_mul_mul_same {n k : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (Y : Matrix n k ℝ) :
    (Yᵀ * H * Y).IsSymm :=
  (hH.transpose_mul_mul_same Y).isHermitian.isSymm

private lemma mem_ker_toEuclideanLin_iff {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    x ∈ LinearMap.ker G.toEuclideanLin ↔ x.ofLp ∈ LinearMap.ker G.mulVecLin := by
  simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, mulVecLin_apply]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- Every real positive-semidefinite matrix `G` admits a finite orthonormal basis matrix
`Y : Matrix n (Fin r) ℝ` spanning `(ker G)⊥`, satisfying injectivity of `Y.mulVec`,
`range Y.toEuclideanLin = (ker G.toEuclideanLin)ᗮ`, and `Yᵀ * Y = 1`. -/
theorem PosSemidef.exists_orthonormal_orthogKer_basis {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    ∃ (r : ℕ) (Y : Matrix n (Fin r) ℝ),
      Function.Injective Y.mulVec ∧
      LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ ∧
      Yᵀ * Y = 1 := by
  let S : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range G.toEuclideanLin
  have hS_eq : S = (LinearMap.ker G.toEuclideanLin)ᗮ := by
    dsimp [S]
    rw [LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint, hG.isHermitian.eq]
  let r : ℕ := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin r) ℝ S := stdOrthonormalBasis ℝ S
  let Y : Matrix n (Fin r) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ n) i
  have hY_apply : ∀ v : EuclideanSpace ℝ (Fin r),
      Y.toEuclideanLin v = S.subtype (b.repr.symm v) := by
    intro v
    ext i
    simp only [toEuclideanLin, toLpLin_apply, mulVec_apply_eq_sum, Y, Matrix.of_apply,
      Submodule.coe_subtype, ← b.sum_repr_symm v, Submodule.coe_sum, WithLp.ofLp_sum,
      Finset.sum_apply, SetLike.val_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hY_inj : Function.Injective Y.mulVec := by
    intro v₁ v₂ hv
    have hlin : Y.toEuclideanLin (WithLp.toLp 2 v₁) = Y.toEuclideanLin (WithLp.toLp 2 v₂) :=
      WithLp.ofLp_injective 2 hv
    rw [hY_apply, hY_apply] at hlin
    exact congrArg WithLp.ofLp (b.repr.symm.injective (Submodule.subtype_injective S hlin))
  have hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ := by
    rw [← hS_eq]
    ext x
    simp only [LinearMap.mem_range, hY_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact (b.repr.symm v).2
    · intro hx
      exact ⟨b.repr ⟨x, hx⟩, by simp⟩
  have hY_orth : Yᵀ * Y = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner :
        (∑ i : n, Yᵀ j i * Y i k) = ⟪b j, b k⟫_ℝ := by
      simp only [Y, transpose_apply, Matrix.of_apply, Submodule.coe_inner,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal j k]
  exact ⟨r, Y, hY_inj, hY_range, hY_orth⟩

private lemma dotProduct_mulVec_transpose_mul_mul {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (Y : Matrix n k ℝ) (y : k → ℝ) :
    y ⬝ᵥ ((Yᵀ * A * Y) *ᵥ y) = (Y *ᵥ y) ⬝ᵥ (A *ᵥ (Y *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

/-- Restricting a positive-semidefinite matrix `G` to an injective basis matrix `Y` of
`(ker G)⊥` yields a positive-definite matrix `Yᵀ * G * Y`. -/
theorem PosSemidef.posDef_orthogKer_basis {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {G : Matrix n n ℝ} (hG : G.PosSemidef) {Y : Matrix n k ℝ}
    (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ) :
    (Yᵀ * G * Y).PosDef := by
  have hpsd : (Yᵀ * G * Y).PosSemidef := hG.transpose_mul_mul_same Y
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun y hy ↦ ?_
  rw [star_trivial]
  have hnn : 0 ≤ y ⬝ᵥ ((Yᵀ * G * Y) *ᵥ y) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
  refine lt_of_le_of_ne' hnn fun hzero ↦ hy ?_
  have hquad : star (Y *ᵥ y) ⬝ᵥ (G *ᵥ (Y *ᵥ y)) = 0 := by
    rw [star_trivial, ← dotProduct_mulVec_transpose_mul_mul, hzero]
  have hGmul : G *ᵥ (Y *ᵥ y) = 0 := hG.dotProduct_mulVec_zero_iff.mp hquad
  let v : EuclideanSpace ℝ n := Y.toEuclideanLin (WithLp.toLp 2 y)
  have hv_mem_ker : v ∈ LinearMap.ker G.toEuclideanLin := by
    rw [mem_ker_toEuclideanLin_iff]
    simpa [v, toEuclideanLin, toLpLin_apply] using hGmul
  have hv_mem_orth : v ∈ (LinearMap.ker G.toEuclideanLin)ᗮ := by
    rw [← hY_range]
    exact ⟨WithLp.toLp 2 y, rfl⟩
  have hv_zero : v = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hv_mem_ker hv_mem_orth)
  have hYy : Y *ᵥ y = 0 := by
    simpa [v, toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp hv_zero
  exact hY_inj (hYy.trans Y.mulVec_zero.symm)

/-- When `G ≠ 0`, any index type `k` parameterizing a basis `Y : Matrix n k ℝ` of
`(ker G)⊥` is nonempty. -/
theorem nonempty_of_range_toEuclideanLin_eq_orthogKer {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {G : Matrix n n ℝ} (hG0 : G ≠ 0) {Y : Matrix n k ℝ}
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ) :
    Nonempty k := by
  by_contra hne
  have : IsEmpty k := not_nonempty_iff.mp hne
  have hrange : LinearMap.range Y.toEuclideanLin = ⊥ := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
    · rintro rfl
      exact ⟨0, map_zero _⟩
  have horth : (LinearMap.ker G.toEuclideanLin)ᗮ = ⊥ := hY_range.symm.trans hrange
  have hker_top : LinearMap.ker G.toEuclideanLin = ⊤ := by
    have h := congrArg (Submodule.orthogonal ·) horth
    simpa only [Submodule.orthogonal_orthogonal, Submodule.bot_orthogonal_eq_top] using h
  apply hG0
  ext i j
  have hx : G.mulVecLin (Pi.single j 1) = 0 := by
    have hmem : WithLp.toLp 2 (Pi.single j (1 : ℝ)) ∈ LinearMap.ker G.toEuclideanLin := by
      rw [hker_top]; trivial
    rw [mem_ker_toEuclideanLin_iff, LinearMap.mem_ker] at hmem
    exact hmem
  simpa [mulVec_single_one] using congrFun hx i

private lemma rayleigh_reduction_of_ker_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef)
    (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) {Y : Matrix n k ℝ}
    (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ) :
    (∀ v : n → ℝ, ∃ y : k → ℝ,
      v ⬝ᵥ (G *ᵥ v) = y ⬝ᵥ ((Yᵀ * G * Y) *ᵥ y) ∧
      v ⬝ᵥ (H *ᵥ v) = y ⬝ᵥ ((Yᵀ * H * Y) *ᵥ y) ∧
      (G *ᵥ v ≠ 0 ↔ y ≠ 0)) ∧
    (∀ y : k → ℝ,
      (Y *ᵥ y) ⬝ᵥ (G *ᵥ (Y *ᵥ y)) = y ⬝ᵥ ((Yᵀ * G * Y) *ᵥ y) ∧
      (Y *ᵥ y) ⬝ᵥ (H *ᵥ (Y *ᵥ y)) = y ⬝ᵥ ((Yᵀ * H * Y) *ᵥ y) ∧
      (G *ᵥ (Y *ᵥ y) ≠ 0 ↔ y ≠ 0)) := by
  have hB : (Yᵀ * G * Y).PosDef := hG.posDef_orthogKer_basis hY_inj hY_range
  have hG_symm : G.IsSymm := hG.isHermitian.isSymm
  have hH_symm : H.IsSymm := hH.isHermitian.isSymm
  have h_quad_add : ∀ {A : Matrix n n ℝ}, A.IsSymm → ∀ {v₀ w : n → ℝ},
      A *ᵥ v₀ = 0 → (v₀ + w) ⬝ᵥ (A *ᵥ (v₀ + w)) = w ⬝ᵥ (A *ᵥ w) := by
    intro A hA v₀ w hAv₀
    have hv₀_dot : ∀ u : n → ℝ, v₀ ⬝ᵥ (A *ᵥ u) = 0 := fun u ↦ by
      rw [hA.dotProduct_mulVec_comm, hAv₀, dotProduct_zero]
    rw [mulVec_add, hAv₀, zero_add, add_dotProduct, hv₀_dot]
    ring
  have h_ne_iff : ∀ y : k → ℝ, G *ᵥ (Y *ᵥ y) ≠ 0 ↔ y ≠ 0 := by
    intro y
    constructor
    · intro hne hy
      apply hne
      simp [hy]
    · intro hy hzero
      have hq : y ⬝ᵥ ((Yᵀ * G * Y) *ᵥ y) = 0 := by
        rw [dotProduct_mulVec_transpose_mul_mul, hzero, dotProduct_zero]
      have hpos : 0 < y ⬝ᵥ ((Yᵀ * G * Y) *ᵥ y) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hy
      exact hpos.ne' hq
  refine ⟨fun v ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x₀, hx₀, x₁, hx₁, hsum⟩ :=
      (LinearMap.ker G.toEuclideanLin).exists_add_mem_mem_orthogonal (WithLp.toLp 2 v)
    rw [← hY_range, LinearMap.mem_range] at hx₁
    obtain ⟨y', hy'⟩ := hx₁
    have hv_eq : v = x₀.ofLp + Y *ᵥ y'.ofLp := by
      have h1 : WithLp.toLp 2 v = x₀ + Y.toEuclideanLin y' := by rw [hy', hsum]
      simpa [toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp h1
    have hGx₀ : G *ᵥ x₀.ofLp = 0 := by
      rw [mem_ker_toEuclideanLin_iff, LinearMap.mem_ker, mulVecLin_apply] at hx₀
      exact hx₀
    have hHx₀ : H *ᵥ x₀.ofLp = 0 := by
      rw [mem_ker_toEuclideanLin_iff] at hx₀
      exact hker hx₀
    refine ⟨y'.ofLp, ?_, ?_, ?_⟩
    · rw [hv_eq, h_quad_add hG_symm hGx₀, dotProduct_mulVec_transpose_mul_mul]
    · rw [hv_eq, h_quad_add hH_symm hHx₀, dotProduct_mulVec_transpose_mul_mul]
    · rw [hv_eq, mulVec_add, hGx₀, zero_add]
      exact h_ne_iff y'.ofLp
  · exact ⟨(dotProduct_mulVec_transpose_mul_mul G Y y).symm,
      (dotProduct_mulVec_transpose_mul_mul H Y y).symm, h_ne_iff y⟩

private lemma le_smul_iff_orthogKer_basis {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef)
    (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) {Y : Matrix n k ℝ}
    (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ)
    (c : ℝ) :
    H ≤ c • G ↔ Yᵀ * H * Y ≤ c • (Yᵀ * G * Y) := by
  have hred := rayleigh_reduction_of_ker_le hH hG hker hY_inj hY_range
  constructor
  · intro hle
    have hpsd : (c • G - H).PosSemidef := Matrix.le_iff.mp hle
    have hcongr := hpsd.transpose_mul_mul_same Y
    have heq : Yᵀ * (c • G - H) * Y = c • (Yᵀ * G * Y) - Yᵀ * H * Y := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [heq] at hcongr
    exact Matrix.le_iff.mpr hcongr
  · intro hle
    have hpsd : (c • (Yᵀ * G * Y) - Yᵀ * H * Y).PosSemidef := Matrix.le_iff.mp hle
    have hherm : (c • G - H).IsHermitian :=
      (hG.isHermitian.smul (star_trivial c)).sub hH.isHermitian
    refine Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_)
    obtain ⟨y, hyG, hyH, -⟩ := hred.1 v
    have hyn : 0 ≤ y ⬝ᵥ ((c • (Yᵀ * G * Y) - Yᵀ * H * Y) *ᵥ y) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← hyG, ← hyH]
      at hyn
    simpa only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] using hyn

/-- On any basis matrix `Y` of `(ker G)⊥`, `semidefDomConst H G` equals the supremum of the
reduced generalized Rayleigh quotient over `y : k → ℝ` (`y ≠ 0`), when `ker G ≤ ker H`. -/
theorem PosSemidef.semidefDomConst_eq_sSup_reduced {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef)
    (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) {Y : Matrix n k ℝ}
    (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ) :
    semidefDomConst H G =
      sSup { r : ℝ | ∃ y : k → ℝ, y ≠ 0 ∧
        r = (y ⬝ᵥ ((Yᵀ * H * Y) *ᵥ y)) / (y ⬝ᵥ ((Yᵀ * G * Y) *ᵥ y)) } := by
  by_cases hG0 : G = 0
  · subst hG0
    have h_empty_k : IsEmpty k := by
      by_contra hne
      obtain ⟨y₀⟩ := not_isEmpty_iff.mp hne
      have hy₀_zero : Y.toEuclideanLin (EuclideanSpace.single y₀ (1 : ℝ)) = 0 := by
        have hmem : Y.toEuclideanLin (EuclideanSpace.single y₀ (1 : ℝ)) ∈
            (LinearMap.ker (0 : Matrix n n ℝ).toEuclideanLin)ᗮ := by
          rw [← hY_range]
          exact ⟨_, rfl⟩
        have hker_top : LinearMap.ker (0 : Matrix n n ℝ).toEuclideanLin = ⊤ := by
          ext x
          simp
        rw [hker_top, Submodule.top_orthogonal_eq_bot] at hmem
        exact hmem
      have h0 : Y *ᵥ (EuclideanSpace.single y₀ (1 : ℝ)).ofLp = 0 := by
        simpa [toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp hy₀_zero
      have hsingle : (EuclideanSpace.single y₀ (1 : ℝ)).ofLp = 0 :=
        hY_inj (h0.trans Y.mulVec_zero.symm)
      have h1 : (1 : ℝ) = 0 := by
        simpa using congrFun hsingle y₀
      exact one_ne_zero h1
    have hset_empty :
        { r : ℝ | ∃ y : k → ℝ, y ≠ 0 ∧
          r = (y ⬝ᵥ ((Yᵀ * H * Y) *ᵥ y)) /
            (y ⬝ᵥ ((Yᵀ * (0 : Matrix n n ℝ) * Y) *ᵥ y)) } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y hy
      exact absurd (Subsingleton.elim y 0) hy
    rw [semidefDomConst_zero_right, hset_empty, Real.sSup_empty]
  · rw [semidefDomConst_of_ne_zero H hG0]
    congr 1
    ext r
    have hred := rayleigh_reduction_of_ker_le hH hG hker hY_inj hY_range
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hyG, hyH, hyne⟩ := hred.1 v
      exact ⟨y, hyne.mp hv, by rw [hyG, hyH]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyG, hyH, hyne⟩ := hred.2 y
      exact ⟨Y *ᵥ y, hyne.mpr hy, by rw [hyG, hyH]⟩

private lemma maxEigenvalue_reduced_bridge {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {A B : Matrix k k ℝ} (hA : A.PosSemidef) (hB : B.PosDef) :
    let M : Matrix k k ℝ := (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹
    let hM : M.IsSymm :=
      (PaperLib.Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt B hA.isHermitian).isSymm
    (∀ y : k → ℝ, y ⬝ᵥ (A *ᵥ y) ≤ hM.maxEigenvalue * (y ⬝ᵥ (B *ᵥ y))) ∧
    sSup { r : ℝ | ∃ y : k → ℝ, y ≠ 0 ∧ r = (y ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (B *ᵥ y)) } =
      hM.maxEigenvalue ∧
    ∃ y : k → ℝ, IsPencilEigenpair A B hM.maxEigenvalue y := by
  intro M hM
  let R : Matrix k k ℝ := CFC.sqrt B
  have hR_unit : IsUnit R := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR_unit
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hR_tr : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR_herm.eq
  have hRinv_tr : (R⁻¹)ᵀ = R⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR_herm.inv.eq
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hR_mul_inv : R * R⁻¹ = 1 := mul_nonsing_inv R hR_det
  have hRinv_mul : R⁻¹ * R = 1 := nonsing_inv_mul R hR_det
  have hquad_A : ∀ y : k → ℝ, y ⬝ᵥ (A *ᵥ y) = (R *ᵥ y) ⬝ᵥ (M *ᵥ (R *ᵥ y)) := by
    intro y
    have hRy : R⁻¹ *ᵥ (R *ᵥ y) = y := by
      rw [mulVec_mulVec, hRinv_mul, one_mulVec]
    calc
      y ⬝ᵥ (A *ᵥ y)
        = (R⁻¹ *ᵥ (R *ᵥ y)) ⬝ᵥ (A *ᵥ (R⁻¹ *ᵥ (R *ᵥ y))) := by rw [hRy]
      _ = ((R *ᵥ y) ᵥ* R⁻¹) ⬝ᵥ (A *ᵥ (R⁻¹ *ᵥ (R *ᵥ y))) := by
            rw [← vecMul_transpose, hRinv_tr]
      _ = (R *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (A *ᵥ (R⁻¹ *ᵥ (R *ᵥ y)))) := by
            rw [← dotProduct_mulVec]
      _ = (R *ᵥ y) ⬝ᵥ (M *ᵥ (R *ᵥ y)) := by
            dsimp [M]
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hquad_B : ∀ y : k → ℝ, y ⬝ᵥ (B *ᵥ y) = (R *ᵥ y) ⬝ᵥ (R *ᵥ y) := by
    intro y
    calc
      y ⬝ᵥ (B *ᵥ y)
        = y ⬝ᵥ ((Rᵀ * R) *ᵥ y) := by rw [hR_tr, hR_sq]
      _ = (R *ᵥ y) ⬝ᵥ (R *ᵥ y) := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hle_all : ∀ y : k → ℝ, y ⬝ᵥ (A *ᵥ y) ≤ hM.maxEigenvalue * (y ⬝ᵥ (B *ᵥ y)) := by
    intro y
    rw [hquad_A y, hquad_B y]
    exact hM.dotProduct_mulVec_le_maxEigenvalue_mul (R *ᵥ y)
  obtain ⟨z₀, hz₀_norm, hz₀_eig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  let y₀ : k → ℝ := R⁻¹ *ᵥ z₀
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have hRz : R *ᵥ y₀ = z₀ := by
      dsimp [y₀]
      rw [mulVec_mulVec, hR_mul_inv, one_mulVec]
    rw [h0, mulVec_zero] at hRz
    rw [← hRz, dotProduct_zero] at hz₀_norm
    exact zero_ne_one hz₀_norm
  have hy₀_eig : IsPencilEigenpair A B hM.maxEigenvalue y₀ := by
    rw [isPencilEigenpair_iff]
    refine ⟨hy₀_ne, ?_⟩
    have h1 : A *ᵥ y₀ = R *ᵥ (M *ᵥ z₀) := by
      dsimp [y₀, M]
      rw [mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, ← Matrix.mul_assoc R R⁻¹ _,
        hR_mul_inv, Matrix.one_mul, ← mulVec_mulVec]
    have h2 : B *ᵥ y₀ = R *ᵥ z₀ := by
      dsimp [y₀]
      rw [← hR_sq, mulVec_mulVec, Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
    rw [h1, hz₀_eig, mulVec_smul, h2]
  have hsSup_eq :
      sSup { r : ℝ | ∃ y : k → ℝ, y ≠ 0 ∧ r = (y ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (B *ᵥ y)) } =
        hM.maxEigenvalue := by
    have hmem :
        hM.maxEigenvalue ∈
          { r : ℝ | ∃ y : k → ℝ, y ≠ 0 ∧ r = (y ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ (B *ᵥ y)) } := by
      refine ⟨y₀, hy₀_ne, ?_⟩
      exact hy₀_eig.eq_rayleigh_div_of_posDef hB
    refine le_antisymm ?_ (le_csSup ?_ hmem)
    · refine csSup_le ⟨hM.maxEigenvalue, hmem⟩ ?_
      rintro r ⟨y, hy, rfl⟩
      have hpos : 0 < y ⬝ᵥ (B *ᵥ y) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hy
      exact (div_le_iff₀ hpos).mpr (hle_all y)
    · refine ⟨hM.maxEigenvalue, ?_⟩
      rintro r ⟨y, hy, rfl⟩
      have hpos : 0 < y ⬝ᵥ (B *ᵥ y) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hy
      exact (div_le_iff₀ hpos).mpr (hle_all y)
  exact ⟨hle_all, hsSup_eq, y₀, hy₀_eig⟩

/-- When `G ≠ 0` and `ker G ≤ ker H`, `semidefDomConst H G` equals the largest eigenvalue
`IsSymm.maxEigenvalue` of the normalized reduced matrix
`(CFC.sqrt (Yᵀ * G * Y))⁻¹ * (Yᵀ * H * Y) * (CFC.sqrt (Yᵀ * G * Y))⁻¹`. -/
theorem PosSemidef.semidefDomConst_eq_maxEigenvalue {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef)
    (hG0 : G ≠ 0) (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin)
    {Y : Matrix n k ℝ} (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ) :
    semidefDomConst H G =
      ((PaperLib.Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt (Yᵀ * G * Y)
        (hH.transpose_mul_mul_same Y).isHermitian).isSymm).maxEigenvalue := by
  have : Nonempty k := nonempty_of_range_toEuclideanLin_eq_orthogKer hG0 hY_range
  have hB : (Yᵀ * G * Y).PosDef := hG.posDef_orthogKer_basis hY_inj hY_range
  have hA : (Yᵀ * H * Y).PosSemidef := hH.transpose_mul_mul_same Y
  rw [hH.semidefDomConst_eq_sSup_reduced hG hker hY_inj hY_range]
  exact (maxEigenvalue_reduced_bridge hA hB).2.1

/-- When `G ≠ 0` and `ker G ≤ ker H`, `semidefDomConst H G` is attained as a generalized
eigenvalue of the reduced pencil `(Yᵀ * H * Y, Yᵀ * G * Y)`, and bounds every generalized
eigenvalue of that pencil from above. -/
theorem PosSemidef.exists_isPencilEigenpair_semidefDomConst {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef) (hG0 : G ≠ 0)
    (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin)
    {Y : Matrix n k ℝ} (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ) :
    ∃ y : k → ℝ, IsPencilEigenpair (Yᵀ * H * Y) (Yᵀ * G * Y) (semidefDomConst H G) y ∧
      ∀ (μ : ℝ) (z : k → ℝ), IsPencilEigenpair (Yᵀ * H * Y) (Yᵀ * G * Y) μ z →
        μ ≤ semidefDomConst H G := by
  have : Nonempty k := nonempty_of_range_toEuclideanLin_eq_orthogKer hG0 hY_range
  have hB : (Yᵀ * G * Y).PosDef := hG.posDef_orthogKer_basis hY_inj hY_range
  have hA : (Yᵀ * H * Y).PosSemidef := hH.transpose_mul_mul_same Y
  obtain ⟨hle_all, -, y, hy⟩ := maxEigenvalue_reduced_bridge hA hB
  rw [← hH.semidefDomConst_eq_maxEigenvalue hG hG0 hker hY_inj hY_range] at hle_all hy
  refine ⟨y, hy, fun μ z hz ↦ ?_⟩
  have hpos : 0 < z ⬝ᵥ ((Yᵀ * G * Y) *ᵥ z) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hz.ne_zero
  rw [hz.eq_rayleigh_div_of_posDef hB]
  exact (div_le_iff₀ hpos).mpr (hle_all z)

/-- For any `(Yᵀ * G * Y)`-orthonormal pencil eigenbasis `V` with diagonal eigenvalues `d`
of `(Yᵀ * H * Y, Yᵀ * G * Y)` (guaranteed by
`PaperLib.Matrix.PosDef.exists_isPencilEigenbasis`), when `G ≠ 0` and `ker G ≤ ker H`,
`semidefDomConst H G` equals `sSup (Set.range d)` and is attained by some eigenvalue `d j`. -/
theorem PosSemidef.semidefDomConst_eq_sSup_range_of_isPencilEigenbasis {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {H G : Matrix n n ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef) (hG0 : G ≠ 0)
    (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin)
    {Y : Matrix n k ℝ} (hY_inj : Function.Injective Y.mulVec)
    (hY_range : LinearMap.range Y.toEuclideanLin = (LinearMap.ker G.toEuclideanLin)ᗮ)
    {V : Matrix k k ℝ} {d : k → ℝ}
    (hVd : IsPencilEigenbasis (Yᵀ * H * Y) (Yᵀ * G * Y) V d) :
    semidefDomConst H G = sSup (Set.range d) ∧ ∃ j : k, d j = semidefDomConst H G := by
  have : Nonempty k := nonempty_of_range_toEuclideanLin_eq_orthogKer hG0 hY_range
  obtain ⟨y, hy, hmax⟩ :=
    hH.exists_isPencilEigenpair_semidefDomConst hG hG0 hker hY_inj hY_range
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hVd.isUnit
  let c : k → ℝ := V⁻¹ *ᵥ y
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hy.ne_zero
    calc
      y = (V * V⁻¹) *ᵥ y := by rw [mul_nonsing_inv V hV_det, one_mulVec]
      _ = V *ᵥ c := (mulVec_mulVec y V V⁻¹).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hVc : V *ᵥ c = y := by
    dsimp [c]
    rw [mulVec_mulVec, mul_nonsing_inv V hV_det, one_mulVec]
  have heig_c : diagonal d *ᵥ c = semidefDomConst H G • c := by
    have hVd' := isPencilEigenbasis_iff.mp hVd
    calc
      diagonal d *ᵥ c
        = (Vᵀ * (Yᵀ * H * Y) * V) *ᵥ c := by rw [hVd'.2]
      _ = Vᵀ *ᵥ ((Yᵀ * H * Y) *ᵥ (V *ᵥ c)) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = Vᵀ *ᵥ (semidefDomConst H G • ((Yᵀ * G * Y) *ᵥ (V *ᵥ c))) := by
            rw [hVc, hy.mulVec_eq]
      _ = semidefDomConst H G • ((Vᵀ * (Yᵀ * G * Y) * V) *ᵥ c) := by
            rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec]
      _ = semidefDomConst H G • c := by rw [hVd'.1, one_mulVec]
  have hex : ∃ j : k, d j = semidefDomConst H G := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc_ne
    refine ⟨j, ?_⟩
    have hj_eq := congrFun heig_c j
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj_eq
    exact mul_right_cancel₀ hj hj_eq
  refine ⟨le_antisymm ?_ ?_, hex⟩
  · obtain ⟨j, hj⟩ := hex
    rw [← hj]
    exact le_csSup (Set.finite_range d).bddAbove ⟨j, rfl⟩
  · refine csSup_le (Set.range_nonempty d) ?_
    rintro _ ⟨j, rfl⟩
    exact hmax (d j) (fun i ↦ V i j) (hVd.isPencilEigenpair j)

end PencilCharacterization

/-! ### 3. Semidefinite Domination Criterion and Extremality -/

section DominationCriterion

variable {n : Type*} [Fintype n]

/-- If `H` and `G` are positive semidefinite and `ker G ≤ ker H`, then
`H ≤ (semidefDomConst H G) • G` in the Loewner order. -/
theorem PosSemidef.le_semidefDomConst_smul {H G : Matrix n n ℝ} (hH : H.PosSemidef)
    (hG : G.PosSemidef) (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) :
    H ≤ semidefDomConst H G • G := by
  classical
  by_cases hG0 : G = 0
  · have hH0 : H = 0 := by
      ext i j
      have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker G.mulVecLin := by
        simp [hG0]
      have hHv : H *ᵥ Pi.single j 1 = 0 := hker hmem
      simpa [mulVec_single_one] using congrFun hHv i
    rw [hG0, hH0, smul_zero]
  · obtain ⟨r, Y, hY_inj, hY_range, -⟩ := hG.exists_orthonormal_orthogKer_basis
    have : Nonempty (Fin r) := nonempty_of_range_toEuclideanLin_eq_orthogKer hG0 hY_range
    have hB : (Yᵀ * G * Y).PosDef := hG.posDef_orthogKer_basis hY_inj hY_range
    have hA : (Yᵀ * H * Y).PosSemidef := hH.transpose_mul_mul_same Y
    obtain ⟨hle_all, -, -⟩ := maxEigenvalue_reduced_bridge hA hB
    rw [← hH.semidefDomConst_eq_maxEigenvalue hG hG0 hker hY_inj hY_range] at hle_all
    refine (le_smul_iff_orthogKer_basis hH hG hker hY_inj hY_range (semidefDomConst H G)).mpr ?_
    have hherm : (semidefDomConst H G • (Yᵀ * G * Y) - Yᵀ * H * Y).IsHermitian :=
      (hB.isHermitian.smul (star_trivial (semidefDomConst H G))).sub hA.isHermitian
    refine Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg hherm fun y ↦ ?_)
    have hyn := sub_nonneg.mpr (hle_all y)
    simpa only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] using hyn

/-- Under `H.PosSemidef`, `G.PosSemidef`, and `ker G ≤ ker H`, `semidefDomConst H G` is the
least nonnegative constant `c` satisfying `H ≤ c • G`. -/
theorem PosSemidef.isLeast_semidefDomConst {H G : Matrix n n ℝ} (hH : H.PosSemidef)
    (hG : G.PosSemidef) (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) :
    IsLeast { c : ℝ | 0 ≤ c ∧ H ≤ c • G } (semidefDomConst H G) := by
  refine ⟨⟨semidefDomConst_nonneg hH hG, hH.le_semidefDomConst_smul hG hker⟩, ?_⟩
  rintro c ⟨hc0, hle⟩
  by_cases hG0 : G = 0
  · rwa [hG0, semidefDomConst_zero_right]
  · rw [semidefDomConst_of_ne_zero H hG0]
    obtain ⟨v₀, hv₀⟩ := exists_mulVec_ne_zero_of_ne_zero hG0
    refine csSup_le ⟨(v₀ ⬝ᵥ (H *ᵥ v₀)) / (v₀ ⬝ᵥ (G *ᵥ v₀)), v₀, hv₀, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    have hG_pos : 0 < v ⬝ᵥ (G *ᵥ v) := by
      have hnn : 0 ≤ v ⬝ᵥ (G *ᵥ v) := by
        simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg v
      refine lt_of_le_of_ne' hnn fun hzero ↦ hv ?_
      simpa only [star_trivial] using hG.dotProduct_mulVec_zero_iff.mp hzero
    have hpsd : (c • G - H).PosSemidef := Matrix.le_iff.mp hle
    have hnonneg : 0 ≤ v ⬝ᵥ ((c • G - H) *ᵥ v) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      at hnonneg
    exact (div_le_iff₀ hG_pos).mpr hnonneg

/-- **Semidefinite domination criterion**: for positive-semidefinite real matrices `H` and `G`,
there exists `c ≥ 0` with `H ≤ c • G` if and only if `ker G.mulVecLin ≤ ker H.mulVecLin`. -/
theorem PosSemidef.exists_le_smul_iff_ker_le {H G : Matrix n n ℝ} (hH : H.PosSemidef)
    (hG : G.PosSemidef) :
    (∃ c : ℝ, 0 ≤ c ∧ H ≤ c • G) ↔ LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin := by
  refine ⟨fun ⟨c, _, hle⟩ v hv ↦ ?_, fun hker ↦ ?_⟩
  · have hGv : G *ᵥ v = 0 := hv
    have hpsd : (c • G - H).PosSemidef := Matrix.le_iff.mp hle
    have hsub_nn : 0 ≤ v ⬝ᵥ ((c • G - H) *ᵥ v) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    rw [sub_mulVec, smul_mulVec, hGv, smul_zero, zero_sub, dotProduct_neg, neg_nonneg]
      at hsub_nn
    have hH_nn : 0 ≤ v ⬝ᵥ (H *ᵥ v) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg v
    have hH_zero : v ⬝ᵥ (H *ᵥ v) = 0 := le_antisymm hsub_nn hH_nn
    simpa only [LinearMap.mem_ker, mulVecLin_apply, star_trivial] using
      hH.dotProduct_mulVec_zero_iff.mp hH_zero
  · exact ⟨semidefDomConst H G, semidefDomConst_nonneg hH hG,
      hH.le_semidefDomConst_smul hG hker⟩

/-- When `G = 0` and `ker G ≤ ker H`, both `semidefDomConst H G` and `H` vanish. -/
theorem PosSemidef.semidefDomConst_eq_zero_of_eq_zero {H G : Matrix n n ℝ} (hH : H.PosSemidef)
    (hG0 : G = 0) (hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) :
    semidefDomConst H G = 0 ∧ H = 0 := by
  have hconst : semidefDomConst H G = 0 := hG0 ▸ semidefDomConst_zero_right H
  have hle : H ≤ 0 := by
    have h := hH.le_semidefDomConst_smul (hG0 ▸ PosSemidef.zero) hker
    rwa [hconst, zero_smul] at h
  exact ⟨hconst, le_antisymm hle hH.nonneg⟩

end DominationCriterion

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Positive `Fin 2` witness for `Matrix.semidefDomConst`,
`Matrix.PosSemidef.le_semidefDomConst_smul`, and `Matrix.PosSemidef.isLeast_semidefDomConst`: for
`H = diagonal ![2, 0]` and `G = diagonal ![1, 0]`, `ker G ≤ ker H`, `semidefDomConst H G = 2`,
`H ≤ 2 • G`, and `¬ (H ≤ 1 • G)`. -/
theorem semidefDomConst_fin_two_pos_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    H.PosSemidef ∧ G.PosSemidef ∧
      LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin ∧
      semidefDomConst H G = 2 ∧
      H ≤ (2 : ℝ) • G ∧
      ¬ (H ≤ (1 : ℝ) • G) := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  set G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hH : H.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG : G.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hker : LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin := by
    intro v hv
    have hv0 : v 0 = 0 := by
      have h0 := congrFun hv 0
      simpa [G, mulVec_diagonal] using h0
    ext i
    fin_cases i <;> simp [H, mulVec_diagonal, hv0]
  have hle2 : H ≤ (2 : ℝ) • G := by
    have hdiff : (2 : ℝ) • G - H = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, G]
    rw [Matrix.le_iff, hdiff]
    exact PosSemidef.zero
  have hconst_le : semidefDomConst H G ≤ 2 :=
    (hH.isLeast_semidefDomConst hG hker).2 ⟨by norm_num, hle2⟩
  have hconst_ge : 2 ≤ semidefDomConst H G := by
    have hdiag := (Matrix.le_iff.mp (hH.le_semidefDomConst_smul hG hker)).diag_nonneg (i := 0)
    change 0 ≤ (semidefDomConst H G • G - H) 0 0 at hdiag
    simp [H, G] at hdiag
    linarith
  have hnot_le1 : ¬ (H ≤ (1 : ℝ) • G) := by
    intro hle1
    have hdiag := (Matrix.le_iff.mp hle1).diag_nonneg (i := 0)
    simp [H, G] at hdiag
  exact ⟨hH, hG, hker, le_antisymm hconst_le hconst_ge, hle2, hnot_le1⟩

/-- Negative `Fin 2` witness for `Matrix.PosSemidef.exists_le_smul_iff_ker_le`: for
`H = diagonal ![0, 1]` and `G = diagonal ![1, 0]`, `ker G ≤ ker H` fails and no `c ≥ 0`
satisfies `H ≤ c • G`. -/
theorem semidefDomConst_fin_two_neg_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    H.PosSemidef ∧ G.PosSemidef ∧
      ¬ (LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) ∧
      ¬ (∃ c : ℝ, 0 ≤ c ∧ H ≤ c • G) := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  set G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hH : H.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG : G.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnker : ¬ (LinearMap.ker G.mulVecLin ≤ LinearMap.ker H.mulVecLin) := by
    intro hker
    have hmem : (![0, 1] : Fin 2 → ℝ) ∈ LinearMap.ker G.mulVecLin := by
      ext i
      fin_cases i <;> simp [G, mulVec_diagonal]
    have h1 := congrFun (hker hmem) 1
    simp [H, mulVec_diagonal] at h1
  exact ⟨hH, hG, hnker, mt (hH.exists_le_smul_iff_ker_le hG).mp hnker⟩

end Witnesses

end Matrix
