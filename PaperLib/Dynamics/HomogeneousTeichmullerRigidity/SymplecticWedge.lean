module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticTransvection
public import PaperLib.Dynamics.Teichmuller.HodgeNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Exterior Powers and Symplectic SVD for `Sp(2g, ℝ)`

This module develops the concrete exterior-power representation `wedgeOp g k` of `Sp(2g, ℝ)` on
`WedgeSpace g k := EuclideanSpace ℝ {s : Finset (Fin (2 * g)) // s.card = k}` via `k × k` minor
determinants (`wedgeMat g k A`), proving:

- **Cauchy–Binet functoriality** (`wedgeMat_mul`, `wedgeMat_one`, `wedgeMat_transpose`,
  `wedgeMat_diagonal`, `wedgeMat_isOrtho`) and polynomiality of every matrix entry
  (`evalMat_wedgeEntryPoly`).
- **Symplectic Singular Value Decomposition** (`exists_symplectic_svd`): every `A ∈ Sp(2g, ℝ)`
  factors as `A = U * Matrix.diagonal d * V` with `U, V ∈ O(2g) ∩ Sp(2g, ℝ)`, `d` positive,
  antitone, reciprocal (`d i.rev = (d i)⁻¹`), and matching the singular values of `A`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace BigOperators
open Matrix Module

namespace Dynamics

/-! ### 1. Concrete exterior powers via minor determinants -/

section ExteriorPower

/-- Index type for `k`-element subsets of `Fin (2 * g)`, indexing a basis of `⋀^k (ℝ^{2g})`. -/
abbrev WedgeIdx (g k : ℕ) := {s : Finset (Fin (2 * g)) // s.card = k}

/-- Concrete Euclidean space model for `⋀^k (ℝ^{2g})`. -/
abbrev WedgeSpace (g k : ℕ) := EuclideanSpace ℝ (WedgeIdx g k)

/-- Standard orthonormal basis of `WedgeSpace g k`. -/
noncomputable def wedgeBasis (g k : ℕ) :
    OrthonormalBasis (WedgeIdx g k) ℝ (WedgeSpace g k) :=
  EuclideanSpace.basisFun (WedgeIdx g k) ℝ

lemma wedgeBasis_def (g k : ℕ) :
    wedgeBasis g k = EuclideanSpace.basisFun (WedgeIdx g k) ℝ := rfl

/-- Ordered embedding `Fin k ↪o Fin (2 * g)` enumerating the elements of `I : WedgeIdx g k`. -/
def wedgeEmb {g k : ℕ} (I : WedgeIdx g k) : Fin k ↪o Fin (2 * g) :=
  I.1.orderEmbOfFin I.2

lemma wedgeEmb_def {g k : ℕ} (I : WedgeIdx g k) :
    wedgeEmb I = I.1.orderEmbOfFin I.2 := rfl

lemma wedgeEmb_mem {g k : ℕ} (I : WedgeIdx g k) (r : Fin k) :
    wedgeEmb I r ∈ I.1 :=
  Finset.orderEmbOfFin_mem I.1 I.2 r

lemma range_wedgeEmb {g k : ℕ} (I : WedgeIdx g k) :
    Set.range (wedgeEmb I) = (I.1 : Set (Fin (2 * g))) :=
  Finset.range_orderEmbOfFin I.1 I.2

/-- The `k`-th exterior power matrix `⋀^k A`, whose `(I, J)` entry is the `k × k` minor
`det (A_{I, J})`. -/
def wedgeMat (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    Matrix (WedgeIdx g k) (WedgeIdx g k) ℝ :=
  Matrix.of fun I J ↦ (A.submatrix (wedgeEmb I) (wedgeEmb J)).det

lemma wedgeMat_def (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    wedgeMat g k A = Matrix.of fun I J ↦ (A.submatrix (wedgeEmb I) (wedgeEmb J)).det := rfl

@[simp] lemma wedgeMat_apply (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (I J : WedgeIdx g k) :
    wedgeMat g k A I J = (A.submatrix (wedgeEmb I) (wedgeEmb J)).det := rfl

/-- Polynomial in matrix entries evaluating to `(wedgeMat g k A) I J`. -/
noncomputable def wedgeEntryPoly (g k : ℕ) (I J : WedgeIdx g k) : SympPoly g :=
  ((genericMat g).submatrix (wedgeEmb I) (wedgeEmb J)).det

lemma wedgeEntryPoly_def (g k : ℕ) (I J : WedgeIdx g k) :
    wedgeEntryPoly g k I J = ((genericMat g).submatrix (wedgeEmb I) (wedgeEmb J)).det := rfl

lemma evalMat_wedgeEntryPoly (g k : ℕ) (I J : WedgeIdx g k)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (wedgeEntryPoly g k I J) A = wedgeMat g k A I J := by
  rw [wedgeEntryPoly_def, evalMat_def, RingHom.map_det, wedgeMat_apply]
  congr 1
  ext r s
  change MvPolynomial.eval (fun p ↦ A p.1 p.2)
      (MvPolynomial.X (wedgeEmb I r, wedgeEmb J s)) = A (wedgeEmb I r) (wedgeEmb J s)
  exact MvPolynomial.eval_X _

lemma wedgeMat_transpose (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    (wedgeMat g k A)ᵀ = wedgeMat g k Aᵀ := by
  ext I J
  rw [Matrix.transpose_apply, wedgeMat_apply, wedgeMat_apply, ← Matrix.det_transpose]
  rfl

lemma wedgeMat_diagonal (g k : ℕ) (d : Fin (2 * g) → ℝ) :
    wedgeMat g k (Matrix.diagonal d) =
      Matrix.diagonal (fun I : WedgeIdx g k ↦ ∏ i ∈ I.1, d i) := by
  ext I J
  rw [wedgeMat_apply, Matrix.diagonal_apply]
  split_ifs with hIJ
  · subst hIJ
    have hsub : (Matrix.diagonal d).submatrix (wedgeEmb I) (wedgeEmb I) =
        Matrix.diagonal (fun r : Fin k ↦ d (wedgeEmb I r)) := by
      ext r s
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, (wedgeEmb I).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
    have himg : Finset.univ.image (wedgeEmb I) = I.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hx := Set.ext_iff.mp (range_wedgeEmb I) x
      simpa using hx
    rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ (wedgeEmb I).injective hab)]
  · have hne : I.1 ≠ J.1 := fun h ↦ hIJ (Subtype.ext h)
    have hex : ∃ i ∈ I.1, i ∉ J.1 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_of_subset_of_card_le hall (by rw [I.2, J.2]))
    obtain ⟨i, hiI, hiJ⟩ := hex
    have hmem : i ∈ Set.range (wedgeEmb I) := by rw [range_wedgeEmb]; exact hiI
    obtain ⟨r, hr⟩ := hmem
    refine Matrix.det_eq_zero_of_row_eq_zero r fun s ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, hr]
    split_ifs with h
    · exact (hiJ (h ▸ wedgeEmb_mem J s)).elim
    · rfl

lemma wedgeMat_one (g k : ℕ) : wedgeMat g k 1 = 1 := by
  have h1 : (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) =
      Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, wedgeMat_diagonal]
  ext I J
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Bijection between `WedgeIdx g k × Perm (Fin k)` and injective functions
`Fin k → Fin (2 * g)` sending `(K, τ)` to `wedgeEmb K ∘ τ`. -/
private noncomputable def wedgePairEquivInj (g k : ℕ) :
    (WedgeIdx g k × Equiv.Perm (Fin k)) ≃
      {φ : Fin k → Fin (2 * g) // Function.Injective φ} := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨fun r ↦ wedgeEmb p.1 (p.2 r),
      (wedgeEmb p.1).injective.comp p.2.injective⟩) ⟨?_, ?_⟩
  · rintro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ h
    have hfn : ∀ r, wedgeEmb K₁ (τ₁ r) = wedgeEmb K₂ (τ₂ r) :=
      fun r ↦ congrFun (congrArg Subtype.val h) r
    have hK : K₁ = K₂ := by
      apply Subtype.ext
      ext x
      have h1 : x ∈ K₁.1 ↔ ∃ r, wedgeEmb K₁ r = x := by
        simpa [Set.mem_range] using (Set.ext_iff.mp (range_wedgeEmb K₁) x).symm
      have h2 : x ∈ K₂.1 ↔ ∃ r, wedgeEmb K₂ r = x := by
        simpa [Set.mem_range] using (Set.ext_iff.mp (range_wedgeEmb K₂) x).symm
      rw [h1, h2]
      exact ⟨fun ⟨r, hr⟩ ↦
          ⟨τ₂ (τ₁.symm r), by rw [← hfn (τ₁.symm r), τ₁.apply_symm_apply, hr]⟩,
        fun ⟨r, hr⟩ ↦
          ⟨τ₁ (τ₂.symm r), by rw [hfn (τ₂.symm r), τ₂.apply_symm_apply, hr]⟩⟩
    subst hK
    have hτ : τ₁ = τ₂ := Equiv.ext fun r ↦ (wedgeEmb K₁).injective (hfn r)
    rw [hτ]
  · rintro ⟨φ, hφ⟩
    let K : WedgeIdx g k := ⟨Finset.univ.image φ, by
      rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]⟩
    have hmem : ∀ r, ∃ s : Fin k, wedgeEmb K s = φ r := fun r ↦ by
      have hr : φ r ∈ Set.range (wedgeEmb K) := by
        rw [range_wedgeEmb]
        exact Finset.mem_image_of_mem φ (Finset.mem_univ r)
      exact hr
    choose f hf using hmem
    have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦
      hφ (by rw [← hf r₁, ← hf r₂, heq])
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    exact ⟨(K, τ), Subtype.ext (funext hf)⟩

private lemma wedgePairEquivInj_val (g k : ℕ) (K : WedgeIdx g k) (τ : Equiv.Perm (Fin k)) :
    (wedgePairEquivInj g k (K, τ)).1 = fun r ↦ wedgeEmb K (τ r) := rfl

/-- **Cauchy–Binet Formula**: `wedgeMat g k (A * B) = wedgeMat g k A * wedgeMat g k B`. -/
theorem wedgeMat_mul (g k : ℕ) (A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    wedgeMat g k (A * B) = wedgeMat g k A * wedgeMat g k B := by
  classical
  ext I J
  rw [wedgeMat_apply, Matrix.mul_apply]
  have hstep1 : ((A * B).submatrix (wedgeEmb I) (wedgeEmb J)).det =
      ∑ φ : Fin k → Fin (2 * g),
        (∏ r : Fin k, A (wedgeEmb I r) (φ r)) * (B.submatrix φ (wedgeEmb J)).det := by
    symm
    calc ∑ φ : Fin k → Fin (2 * g),
          (∏ r : Fin k, A (wedgeEmb I r) (φ r)) * (B.submatrix φ (wedgeEmb J)).det
        = ∑ φ : Fin k → Fin (2 * g),
          ∑ σ : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (∏ r : Fin k, A (wedgeEmb I r) (φ r)) *
              (∏ r : Fin k, B (φ (σ r)) (wedgeEmb J r)) := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [Matrix.det_apply', Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ by
            simp only [Matrix.submatrix_apply]; ring
      _ = ∑ σ : Equiv.Perm (Fin k),
          ∑ φ : Fin k → Fin (2 * g),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (∏ r : Fin k, A (wedgeEmb I r) (φ r)) *
              (∏ r : Fin k, B (φ (σ r)) (wedgeEmb J r)) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin k),
          ∑ ψ : Fin k → Fin (2 * g),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ r : Fin k, (A (wedgeEmb I (σ r)) (ψ r) * B (ψ r) (wedgeEmb J r)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin (2 * g)))) _ _
            fun φ ↦ ?_
          have h1 : ∏ r : Fin k, A (wedgeEmb I (σ r)) (φ (σ r)) =
              ∏ r : Fin k, A (wedgeEmb I r) (φ r) :=
            Fintype.prod_equiv σ _ _ fun _ ↦ rfl
          have h2 : ∀ r : Fin k,
              Equiv.arrowCongr σ.symm (Equiv.refl (Fin (2 * g))) φ r = φ (σ r) := fun r ↦ by
            simp [Equiv.arrowCongr_apply]
          simp only [h2, Finset.prod_mul_distrib, h1, mul_assoc]
      _ = ((A * B).submatrix (wedgeEmb I) (wedgeEmb J)).det := by
          rw [Matrix.det_apply']
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
          exact (Fintype.prod_sum fun r c ↦ A (wedgeEmb I (σ r)) c * B c (wedgeEmb J r)).symm
  rw [hstep1]
  have hfilt : ∑ φ : Fin k → Fin (2 * g),
        (∏ r : Fin k, A (wedgeEmb I r) (φ r)) * (B.submatrix φ (wedgeEmb J)).det =
      ∑ φ : {φ : Fin k → Fin (2 * g) // Function.Injective φ},
        (∏ r : Fin k, A (wedgeEmb I r) (φ.1 r)) * (B.submatrix φ.1 (wedgeEmb J)).det := by
    let s := Finset.univ.filter fun φ : Fin k → Fin (2 * g) ↦ Function.Injective φ
    have hsub : ∑ φ : Fin k → Fin (2 * g),
          (∏ r : Fin k, A (wedgeEmb I r) (φ r)) * (B.submatrix φ (wedgeEmb J)).det =
        ∑ φ ∈ s, (∏ r : Fin k, A (wedgeEmb I r) (φ r)) *
          (B.submatrix φ (wedgeEmb J)).det := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hnot ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨r₁, r₂, heq, hne⟩ := hnot
      have hdet0 : (B.submatrix φ (wedgeEmb J)).det = 0 :=
        Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [Matrix.submatrix_apply, heq])
      rw [hdet0, mul_zero]
    rw [hsub]
    exact Finset.sum_subtype s (p := Function.Injective) (fun φ ↦ by simp [s])
      (fun φ ↦ (∏ r : Fin k, A (wedgeEmb I r) (φ r)) * (B.submatrix φ (wedgeEmb J)).det)
  rw [hfilt]
  rw [← Fintype.sum_equiv (wedgePairEquivInj g k) _ _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (B.submatrix (fun r ↦ wedgeEmb K (τ r)) (wedgeEmb J)).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * wedgeMat g k B K J := fun τ ↦ by
    have hsub : B.submatrix (fun r ↦ wedgeEmb K (τ r)) (wedgeEmb J) =
        (B.submatrix (wedgeEmb K) (wedgeEmb J)).submatrix τ id := rfl
    rw [hsub, Matrix.det_permute, wedgeMat_apply]
  have hdetA : wedgeMat g k A I K =
      ∑ τ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ r : Fin k, A (wedgeEmb I r) (wedgeEmb K (τ r)) := by
    rw [wedgeMat_apply, ← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [hdetA, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [wedgePairEquivInj_val, hperm]; ring

lemma wedgeMat_isOrtho {g k : ℕ} {U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hU : Uᵀ * U = 1) : (wedgeMat g k U)ᵀ * wedgeMat g k U = 1 := by
  rw [wedgeMat_transpose, ← wedgeMat_mul, hU, wedgeMat_one]

lemma wedgeMat_sympMatInv {g k : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : wedgeMat g k (sympMatInv A) * wedgeMat g k A = 1 := by
  rw [← wedgeMat_mul, sympMatInv_mul hA, wedgeMat_one]

/-- Exterior power linear operator `⋀^k A` on `WedgeSpace g k`. -/
noncomputable def wedgeOp (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    WedgeSpace g k →ₗ[ℝ] WedgeSpace g k :=
  Matrix.toLin (wedgeBasis g k).toBasis (wedgeBasis g k).toBasis (wedgeMat g k A)

lemma wedgeOp_def (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    wedgeOp g k A =
      Matrix.toLin (wedgeBasis g k).toBasis (wedgeBasis g k).toBasis (wedgeMat g k A) := rfl

lemma wedgeOp_one (g k : ℕ) : wedgeOp g k 1 = LinearMap.id := by
  rw [wedgeOp_def, wedgeMat_one, Matrix.toLin_one]

lemma wedgeOp_mul (g k : ℕ) (A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    wedgeOp g k (A * B) = wedgeOp g k A ∘ₗ wedgeOp g k B := by
  rw [wedgeOp_def, wedgeOp_def, wedgeOp_def, wedgeMat_mul,
    Matrix.toLin_mul (v₂ := (wedgeBasis g k).toBasis)]

lemma wedgeOp_adjoint (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    LinearMap.adjoint (wedgeOp g k A) = wedgeOp g k Aᵀ := by
  rw [wedgeOp_def, wedgeOp_def, ← Matrix.toLin_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, wedgeMat_transpose]

lemma wedgeOp_apply_basis (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (J : WedgeIdx g k) :
    wedgeOp g k A (wedgeBasis g k J) =
      ∑ I : WedgeIdx g k, wedgeMat g k A I J • wedgeBasis g k I := by
  rw [wedgeOp_def, ← OrthonormalBasis.coe_toBasis, Matrix.toLin_self]

lemma wedgeOp_apply_coord (g k : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (v : WedgeSpace g k) (I : WedgeIdx g k) :
    (wedgeOp g k A v) I = ∑ J : WedgeIdx g k, wedgeMat g k A I J * v J := by
  have hv : v = ∑ J : WedgeIdx g k, v J • wedgeBasis g k J := by
    have h := ((wedgeBasis g k).sum_repr' v).symm
    simpa only [wedgeBasis_def, EuclideanSpace.basisFun_inner] using h
  have hcoord : ∀ x : WedgeSpace g k, x I = ⟪wedgeBasis g k I, x⟫_ℝ := fun x ↦ by
    simp only [wedgeBasis_def, EuclideanSpace.basisFun_inner]
  rw [hcoord]
  conv_lhs => rw [hv]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_smul, real_inner_smul_right, wedgeOp_apply_basis, inner_sum, Finset.sum_eq_single I]
  · rw [real_inner_smul_right, orthonormal_iff_ite.mp (wedgeBasis g k).orthonormal]
    simp [mul_comm]
  · intro K _ hKI
    rw [real_inner_smul_right, orthonormal_iff_ite.mp (wedgeBasis g k).orthonormal]
    simp [Ne.symm hKI]
  · intro h; exact (h (Finset.mem_univ I)).elim

lemma wedgeOp_diagonal_apply_basis (g k : ℕ) (d : Fin (2 * g) → ℝ) (I : WedgeIdx g k) :
    wedgeOp g k (Matrix.diagonal d) (wedgeBasis g k I) =
      (∏ i ∈ I.1, d i) • wedgeBasis g k I := by
  rw [wedgeOp_def, wedgeMat_diagonal, Matrix.toLin_diagonal_apply_self]

lemma wedgeOp_inner_of_ortho {g k : ℕ} {U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hU : Uᵀ * U = 1) (x y : WedgeSpace g k) :
    ⟪wedgeOp g k U x, wedgeOp g k U y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, wedgeOp_adjoint, ← LinearMap.comp_apply,
    ← wedgeOp_mul, hU, wedgeOp_one, LinearMap.id_apply]

lemma wedgeOp_norm_of_ortho {g k : ℕ} {U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hU : Uᵀ * U = 1) (x : WedgeSpace g k) :
    ‖wedgeOp g k U x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, wedgeOp_inner_of_ortho hU]

end ExteriorPower

/-! ### 2. Symplectic Singular Value Decomposition -/

section SymplecticSVD

/-- Standard orthonormal basis of `EuclideanSpace ℝ (Fin (2 * g))`. -/
noncomputable def euclidBasis (g : ℕ) :
    OrthonormalBasis (Fin (2 * g)) ℝ (EuclideanSpace ℝ (Fin (2 * g))) :=
  EuclideanSpace.basisFun (Fin (2 * g)) ℝ

lemma euclidBasis_def (g : ℕ) :
    euclidBasis g = EuclideanSpace.basisFun (Fin (2 * g)) ℝ := rfl

/-- Linear operator on `EuclideanSpace ℝ (Fin (2 * g))` represented by matrix `A`. -/
noncomputable def euclidOp (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    EuclideanSpace ℝ (Fin (2 * g)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * g)) :=
  Matrix.toLin (euclidBasis g).toBasis (euclidBasis g).toBasis A

lemma euclidOp_def (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    euclidOp g A =
      Matrix.toLin (euclidBasis g).toBasis (euclidBasis g).toBasis A := rfl

lemma euclidOp_one (g : ℕ) : euclidOp g 1 = LinearMap.id := by
  rw [euclidOp_def, Matrix.toLin_one]

lemma euclidOp_mul (g : ℕ) (A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    euclidOp g (A * B) = euclidOp g A ∘ₗ euclidOp g B := by
  rw [euclidOp_def, euclidOp_def, euclidOp_def,
    Matrix.toLin_mul (v₂ := (euclidBasis g).toBasis)]

lemma euclidOp_adjoint (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    LinearMap.adjoint (euclidOp g A) = euclidOp g Aᵀ := by
  rw [euclidOp_def, euclidOp_def, ← Matrix.toLin_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

lemma euclidOp_apply_basis (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (j : Fin (2 * g)) :
    euclidOp g A (euclidBasis g j) = ∑ i : Fin (2 * g), A i j • euclidBasis g i := by
  rw [euclidOp_def, ← OrthonormalBasis.coe_toBasis, Matrix.toLin_self]

lemma euclidOp_apply_coord (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * g))) (i : Fin (2 * g)) :
    (euclidOp g A v) i = (A *ᵥ v.ofLp) i := by
  have hv : v = ∑ j : Fin (2 * g), v j • euclidBasis g j := by
    have h := ((euclidBasis g).sum_repr' v).symm
    simpa only [euclidBasis_def, EuclideanSpace.basisFun_inner] using h
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin (2 * g)), x i = ⟪euclidBasis g i, x⟫_ℝ :=
    fun x ↦ by simp only [euclidBasis_def, EuclideanSpace.basisFun_inner]
  rw [hcoord]
  conv_lhs => rw [hv]
  rw [map_sum, inner_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_right, euclidOp_apply_basis, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, orthonormal_iff_ite.mp (euclidBasis g).orthonormal]
    simp [mul_comm]
  · intro k _ hki
    rw [real_inner_smul_right, orthonormal_iff_ite.mp (euclidBasis g).orthonormal]
    simp [Ne.symm hki]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma euclidOp_inner_eq_dotProduct (g : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * g))) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

lemma isSympMat_diagonal_reciprocal {g : ℕ} {d : Fin (2 * g) → ℝ}
    (hd : ∀ i : Fin (2 * g), d i * d i.rev = 1) :
    IsSympMat g (Matrix.diagonal d) := by
  rw [isSympMat_def]
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, stdSympMat_apply]
  split_ifs with hij
  · subst hij
    have h1 : d i * stdSympSign g i * d i.rev = (d i * d i.rev) * stdSympSign g i := by ring
    rw [h1, hd i, one_mul]
  · ring

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin (2 * g))` from an orthogonal matrix. -/
noncomputable def euclidOrthoEquiv {g : ℕ} {U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hU : Uᵀ * U = 1) :
    EuclideanSpace ℝ (Fin (2 * g)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * g)) where
  toLinearEquiv := LinearEquiv.ofLinearMap (euclidOp g U) (euclidOp g Uᵀ)
    (by rw [← euclidOp_mul, mul_eq_one_comm.mp hU, euclidOp_one])
    (by rw [← euclidOp_mul, hU, euclidOp_one])
  norm_map' x := by
    change ‖euclidOp g U x‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    rw [← LinearMap.adjoint_inner_left, euclidOp_adjoint, ← LinearMap.comp_apply,
      ← euclidOp_mul, hU, euclidOp_one, LinearMap.id_apply]

/-- Inductive construction of a symplectic orthonormal eigenbasis for a symmetric positive-definite
symplectic operator `S` on an even-dimensional `S`- and `J`-invariant subspace `E`. -/
private lemma exists_symp_ortho_eigenbasis {g : ℕ}
    {S : EuclideanSpace ℝ (Fin (2 * g)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * g))}
    (hS_sym : S.IsSymmetric)
    (hS_pos : ∀ x, x ≠ 0 → 0 < ⟪x, S x⟫_ℝ)
    (hS_symp : ∀ x, S (euclidOp g (-stdSympMat g) (S x)) = euclidOp g (-stdSympMat g) x) :
    ∀ (m : ℕ) (E : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g)))),
      Module.finrank ℝ E = 2 * m →
      (∀ x ∈ E, S x ∈ E) →
      (∀ x ∈ E, euclidOp g (-stdSympMat g) x ∈ E) →
      ∃ (v : Fin m → EuclideanSpace ℝ (Fin (2 * g))) (μ : Fin m → ℝ),
        (∀ i, v i ∈ E) ∧ Antitone μ ∧ (∀ i, 1 ≤ μ i) ∧
        (∀ i, S (v i) = μ i • v i) ∧
        (∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0) ∧
        (∀ i j, ⟪v i, euclidOp g (-stdSympMat g) (v j)⟫_ℝ = 0) := by
  let Jop := euclidOp g (-stdSympMat g)
  have hJ_adj : LinearMap.adjoint Jop = -Jop := by
    change LinearMap.adjoint (euclidOp g (-stdSympMat g)) = -euclidOp g (-stdSympMat g)
    rw [euclidOp_adjoint, Matrix.transpose_neg, stdSympMat_transpose, neg_neg]
    rw [euclidOp_def, euclidOp_def, ← map_neg, neg_neg]
  have hJ_sq : ∀ x, Jop (Jop x) = -x := fun x ↦ by
    change (euclidOp g (-stdSympMat g) ∘ₗ euclidOp g (-stdSympMat g)) x = -x
    rw [← euclidOp_mul, neg_mul_neg, stdSympMat_mul_self, euclidOp_def, map_neg,
      Matrix.toLin_one, LinearMap.neg_apply, LinearMap.id_apply]
  have hJ_inner : ∀ x y, ⟪Jop x, Jop y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, hJ_adj, LinearMap.neg_apply, inner_neg_left,
      hJ_sq, inner_neg_left, neg_neg]
  have hJ_skew : ∀ x y, ⟪x, Jop y⟫_ℝ = -⟪Jop x, y⟫_ℝ := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, hJ_adj, LinearMap.neg_apply, inner_neg_left]
  have hJ_orth : ∀ x, ⟪x, Jop x⟫_ℝ = 0 := fun x ↦ by
    have h := hJ_skew x x
    have hcomm : ⟪Jop x, x⟫_ℝ = ⟪x, Jop x⟫_ℝ := real_inner_comm _ _
    linarith
  intro m
  induction m with
  | zero =>
    intro E _ _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro E hdim hSE hJE
    let SE : E →ₗ[ℝ] E := S.restrict hSE
    have hSE_sym : SE.IsSymmetric := fun x y ↦ hS_sym x.1 y.1
    let bE := hSE_sym.eigenvectorBasis hdim
    let μE := hSE_sym.eigenvalues hdim
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let v0 : EuclideanSpace ℝ (Fin (2 * g)) := (bE i0).1
    let lam0 : ℝ := μE i0
    have hv0_mem : v0 ∈ E := (bE i0).2
    have hv0_norm : ‖v0‖ = 1 := bE.orthonormal.1 i0
    have hv0_inner : ⟪v0, v0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv0_norm, one_pow]
    have hSv0 : S v0 = lam0 • v0 := by
      have h := hSE_sym.apply_eigenvectorBasis hdim i0
      exact congrArg Subtype.val h
    have hlam0_max : ∀ u : E, ⟪u.1, S u.1⟫_ℝ ≤ lam0 * ⟪u.1, u.1⟫_ℝ := fun u ↦ by
      let c : Fin (2 * (m + 1)) → ℝ := fun k ↦ ⟪bE k, u⟫_ℝ
      have hu : u = ∑ k : Fin (2 * (m + 1)), c k • bE k := (bE.sum_repr' u).symm
      have hSu : SE u = ∑ k : Fin (2 * (m + 1)), (μE k * c k) • bE k := by
        conv_lhs => rw [hu]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, hSE_sym.apply_eigenvectorBasis hdim k, smul_smul]
        congr 1; simp only [RCLike.ofReal_real_eq_id, id_eq, μE]; ring
      have hlhs : ⟪u.1, S u.1⟫_ℝ = ∑ k : Fin (2 * (m + 1)), μE k * c k ^ 2 := by
        change ⟪u, SE u⟫_ℝ = _
        rw [hSu, hu, sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [real_inner_smul_left, real_inner_smul_right,
            orthonormal_iff_ite.mp bE.orthonormal k k]
          simp only [↓reduceIte, mul_one]; ring
        · intro j _ hjk
          rw [real_inner_smul_left, real_inner_smul_right,
            orthonormal_iff_ite.mp bE.orthonormal k j]
          simp [Ne.symm hjk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hrhs : ⟪u.1, u.1⟫_ℝ = ∑ k : Fin (2 * (m + 1)), c k ^ 2 := by
        change ⟪u, u⟫_ℝ = _
        rw [hu, sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [real_inner_smul_left, real_inner_smul_right,
            orthonormal_iff_ite.mp bE.orthonormal k k]
          simp only [↓reduceIte, mul_one]; ring
        · intro j _ hjk
          rw [real_inner_smul_left, real_inner_smul_right,
            orthonormal_iff_ite.mp bE.orthonormal k j]
          simp [Ne.symm hjk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hlhs, hrhs, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle : μE k ≤ lam0 := hSE_sym.eigenvalues_antitone hdim (Nat.zero_le k.1)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hlam0_pos : 0 < lam0 := by
      have hv0_ne : v0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hv0_norm; norm_num at hv0_norm
      have hp := hS_pos v0 hv0_ne
      rw [hSv0, real_inner_smul_right, hv0_inner, mul_one] at hp
      exact hp
    have hSJv0 : S (Jop v0) = lam0⁻¹ • Jop v0 := by
      have h1 := hS_symp v0
      rw [hSv0, map_smul, map_smul] at h1
      have h2 := congrArg (lam0⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hlam0_pos.ne', one_smul] at h2
      exact h2
    have hlam0_ge1 : 1 ≤ lam0 := by
      have hmax := hlam0_max ⟨Jop v0, hJE v0 hv0_mem⟩
      rw [hSJv0, real_inner_smul_right, hJ_inner, hv0_inner, mul_one, mul_one] at hmax
      have hsq : 1 ≤ lam0 * lam0 := by
        have := mul_le_mul_of_nonneg_left hmax hlam0_pos.le
        rwa [mul_inv_cancel₀ hlam0_pos.ne'] at this
      nlinarith
    let P : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g))) := Submodule.span ℝ {v0, Jop v0}
    let E' : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g))) := E ⊓ Pᗮ
    have hE'_mem : ∀ x, x ∈ E' ↔
        x ∈ E ∧ ⟪v0, x⟫_ℝ = 0 ∧ ⟪Jop v0, x⟫_ℝ = 0 := fun x ↦ by
      simp only [E', Submodule.mem_inf, Submodule.mem_orthogonal, P]
      refine ⟨fun ⟨hxE, hxP⟩ ↦ ⟨hxE, hxP v0 (Submodule.subset_span (by simp)),
          hxP (Jop v0) (Submodule.subset_span (by simp))⟩,
        fun ⟨hxE, h1, h2⟩ ↦ ⟨hxE, fun y hy ↦ ?_⟩⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; ring
    have hSE' : ∀ x ∈ E', S x ∈ E' := fun x hx ↦ by
      rw [hE'_mem] at hx ⊢
      refine ⟨hSE x hx.1, ?_, ?_⟩
      · rw [← hS_sym v0 x, hSv0, real_inner_smul_left, hx.2.1, mul_zero]
      · rw [← hS_sym (Jop v0) x, hSJv0, real_inner_smul_left, hx.2.2, mul_zero]
    have hJE' : ∀ x ∈ E', Jop x ∈ E' := fun x hx ↦ by
      rw [hE'_mem] at hx ⊢
      refine ⟨hJE x hx.1, ?_, ?_⟩
      · rw [hJ_skew, hx.2.2, neg_zero]
      · rw [hJ_inner, hx.2.1]
    have hP_le : P ≤ E := by
      rw [Submodule.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hv0_mem
      · exact hJE v0 hv0_mem
    have hE'_dim : Module.finrank ℝ E' = 2 * m := by
      have hdisj : E' ⊓ P = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxE', hxP⟩
        have hx0 : ⟪x, x⟫_ℝ = 0 := hxE'.2 x hxP
        exact inner_self_eq_zero.mp hx0
      have hsup : E' ⊔ P = E := by
        refine le_antisymm (sup_le inf_le_left hP_le) fun x hx ↦ ?_
        let p : EuclideanSpace ℝ (Fin (2 * g)) :=
          ⟪v0, x⟫_ℝ • v0 + ⟪Jop v0, x⟫_ℝ • Jop v0
        have hpP : p ∈ P := Submodule.add_mem P
          (Submodule.smul_mem P _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem P _ (Submodule.subset_span (by simp)))
        have hxp : x - p ∈ E' := by
          rw [hE'_mem]
          refine ⟨E.sub_mem hx (hP_le hpP), ?_, ?_⟩
          · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              hv0_inner, hJ_orth v0]; ring
          · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm v0 (Jop v0), hJ_orth v0, hJ_inner, hv0_inner]; ring
        have hdecomp : x = (x - p) + p := by abel
        rw [hdecomp]
        exact Submodule.add_mem_sup hxp hpP
      have hP_dim : Module.finrank ℝ P = 2 := by
        have hli : LinearIndependent ℝ ![v0, Jop v0] :=
          Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
            have h1 : ⟪v0, ∑ j : Fin 2, c j • ![v0, Jop v0] j⟫_ℝ = 0 := by
              rw [hc, inner_zero_right]
            have h2 : ⟪Jop v0, ∑ j : Fin 2, c j • ![v0, Jop v0] j⟫_ℝ = 0 := by
              rw [hc, inner_zero_right]
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right,
              real_inner_smul_right, hv0_inner, hJ_orth v0, real_inner_comm v0 (Jop v0), hJ_inner]
              at h1 h2
            fin_cases i
            · change c 0 = 0; linarith
            · change c 1 = 0; linarith
        have hr : Submodule.span ℝ (Set.range ![v0, Jop v0]) = P := by
          congr 1; ext x; simp [or_comm]
        rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq E' P
      rw [hsup, hdisj, finrank_bot, add_zero, hP_dim, hdim] at hadd
      omega
    obtain ⟨v', μ', hv'_mem, hμ'_anti, hμ'_ge1, hSv', hv'_orth, hv'_Jorth⟩ :=
      ih E' hE'_dim hSE' hJE'
    have hμ'_le : ∀ i : Fin m, μ' i ≤ lam0 := fun i ↦ by
      have hmax := hlam0_max ⟨v' i, (hE'_mem (v' i)).mp (hv'_mem i) |>.1⟩
      have h1 : ⟪v' i, v' i⟫_ℝ = 1 := by simpa using hv'_orth i i
      rw [hSv' i, real_inner_smul_right, h1, mul_one, mul_one] at hmax
      exact hmax
    refine ⟨Fin.cons v0 v', Fin.cons lam0 μ', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hv0_mem (fun j ↦ ((hE'_mem (v' j)).mp (hv'_mem j)).1) i
    · intro i j
      refine Fin.cases (fun _ ↦ ?_)
        (fun i' ↦ Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j) i
      · refine Fin.cases (le_refl _) (fun j' ↦ hμ'_le j') j
      · exact (Nat.not_succ_le_zero i'.1 hij).elim
      · exact hμ'_anti (Fin.succ_le_succ_iff.mp hij)
    · intro i
      exact Fin.cases hlam0_ge1 hμ'_ge1 i
    · intro i
      exact Fin.cases hSv0 hSv' i
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases (by simpa only [Fin.cons_zero, ↓reduceIte] using hv0_inner)
          (fun j' ↦ ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact ((hE'_mem (v' j')).mp (hv'_mem j')).2.1
      · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        rw [real_inner_comm]
        exact ((hE'_mem (v' i')).mp (hv'_mem i')).2.1
      · simpa [Fin.succ_inj] using hv'_orth i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases (hJ_orth v0) (fun j' ↦ ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact ((hE'_mem (Jop (v' j'))).mp (hJE' (v' j') (hv'_mem j'))).2.1
      · simp only [Fin.cons_succ, Fin.cons_zero]
        rw [real_inner_comm]
        exact ((hE'_mem (v' i')).mp (hv'_mem i')).2.2
      · exact hv'_Jorth i' j'

/-- **Symplectic Singular Value Decomposition**: every `A ∈ Sp(2g, ℝ)` factors as
`A = U * Matrix.diagonal d * V` with `U, V ∈ O(2g) ∩ Sp(2g, ℝ)`, positive antitone reciprocal
diagonal `d`, and `d i = (euclidOp g A).singularValues i`. -/
theorem exists_symplectic_svd {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) :
    ∃ (U V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (d : Fin (2 * g) → ℝ),
      IsSympMat g U ∧ Uᵀ * U = 1 ∧
      IsSympMat g V ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 < d i) ∧ Antitone d ∧ (∀ i : Fin (2 * g), d i.rev = (d i)⁻¹) ∧
      A = U * Matrix.diagonal d * V ∧
      (∀ i : Fin (2 * g), d i = (euclidOp g A).singularValues i) := by
  let S : EuclideanSpace ℝ (Fin (2 * g)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * g)) :=
    euclidOp g (Aᵀ * A)
  let Jop := euclidOp g (-stdSympMat g)
  have hS_sym : S.IsSymmetric := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, euclidOp_adjoint, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hS_pos : ∀ x, x ≠ 0 → 0 < ⟪x, S x⟫_ℝ := fun x hx ↦ by
    have h1 : ⟪x, S x⟫_ℝ = ⟪euclidOp g A x, euclidOp g A x⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right, euclidOp_adjoint, ← LinearMap.comp_apply,
        ← euclidOp_mul]
    rw [h1, real_inner_self_eq_norm_sq]
    have hAx : euclidOp g A x ≠ 0 := by
      intro h0
      have hinv := congrArg (euclidOp g (sympMatInv A)) h0
      rw [map_zero, ← LinearMap.comp_apply, ← euclidOp_mul, sympMatInv_mul hA,
        euclidOp_one, LinearMap.id_apply] at hinv
      exact hx hinv
    exact sq_pos_of_pos (norm_pos_iff.mpr hAx)
  have hS_symp : ∀ x, S (Jop (S x)) = Jop x := fun x ↦ by
    change (euclidOp g (Aᵀ * A) ∘ₗ euclidOp g (-stdSympMat g) ∘ₗ
        euclidOp g (Aᵀ * A)) x =
      euclidOp g (-stdSympMat g) x
    rw [← euclidOp_mul, ← euclidOp_mul]
    have hSmat : IsSympMat g (Aᵀ * A) := isSympMat_mul (isSympMat_transpose hA) hA
    have hST : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmat : (Aᵀ * A) * (-stdSympMat g) * (Aᵀ * A) = -stdSympMat g := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
      congr 1
      calc (Aᵀ * A) * stdSympMat g * (Aᵀ * A)
          = (Aᵀ * A)ᵀ * stdSympMat g * (Aᵀ * A) := by rw [hST]
        _ = stdSympMat g := hSmat
    rw [← Matrix.mul_assoc, hmat]
  have hdim_top :
      Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * g)))) = 2 * g := by
    rw [finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨v, μ, _, hμ_anti, hμ_ge1, hSv, hv_orth, hv_Jorth⟩ :=
    exists_symp_ortho_eigenbasis hS_sym hS_pos hS_symp g ⊤ hdim_top
      (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)
  have hJ_adj : LinearMap.adjoint Jop = -Jop := by
    change LinearMap.adjoint (euclidOp g (-stdSympMat g)) = -euclidOp g (-stdSympMat g)
    rw [euclidOp_adjoint, Matrix.transpose_neg, stdSympMat_transpose, neg_neg,
      euclidOp_def, euclidOp_def, ← map_neg, neg_neg]
  have hJ_sq : ∀ x, Jop (Jop x) = -x := fun x ↦ by
    change (euclidOp g (-stdSympMat g) ∘ₗ euclidOp g (-stdSympMat g)) x = -x
    rw [← euclidOp_mul, neg_mul_neg, stdSympMat_mul_self, euclidOp_def, map_neg,
      Matrix.toLin_one, LinearMap.neg_apply, LinearMap.id_apply]
  have hJ_inner : ∀ x y, ⟪Jop x, Jop y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, hJ_adj, LinearMap.neg_apply, inner_neg_left,
      hJ_sq, inner_neg_left, neg_neg]
  have hSJv : ∀ i : Fin g, S (Jop (v i)) = (μ i)⁻¹ • Jop (v i) := fun i ↦ by
    have h1 := hS_symp (v i)
    rw [hSv i, map_smul, map_smul] at h1
    have hpos : 0 < μ i := lt_of_lt_of_le zero_lt_one (hμ_ge1 i)
    have h2 := congrArg ((μ i)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2
    exact h2
  let w : Fin (2 * g) → EuclideanSpace ℝ (Fin (2 * g)) := fun k ↦
    if hk : k.1 < g then v ⟨k.1, hk⟩ else Jop (v ⟨k.rev.1, by simp [Fin.val_rev]; omega⟩)
  let d : Fin (2 * g) → ℝ := fun k ↦
    if hk : k.1 < g then Real.sqrt (μ ⟨k.1, hk⟩)
    else (Real.sqrt (μ ⟨k.rev.1, by simp [Fin.val_rev]; omega⟩))⁻¹
  have hd_pos : ∀ k, 0 < d k := fun k ↦ by
    dsimp only [d]
    split_ifs with hk
    · exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hμ_ge1 _))
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hμ_ge1 _)))
  have hd_rev : ∀ k : Fin (2 * g), d k.rev = (d k)⁻¹ := fun k ↦ by
    dsimp only [d]
    by_cases hk : k.1 < g
    · have hkr : ¬ k.rev.1 < g := by simp [Fin.val_rev]; omega
      simp only [hk, hkr, ↓reduceDIte]
      have hidx : (⟨k.rev.rev.1, by simp [Fin.rev_rev]; omega⟩ : Fin g) = ⟨k.1, hk⟩ :=
        Fin.ext (by simp [Fin.rev_rev])
      rw [hidx]
    · have hkr : k.rev.1 < g := by simp [Fin.val_rev]; omega
      simp only [hk, hkr, ↓reduceDIte, inv_inv]
  have hd_anti : Antitone d := by
    intro i j hij
    dsimp only [d]
    by_cases hi : i.1 < g <;> by_cases hj : j.1 < g
    · simp only [hi, hj, ↓reduceDIte]
      exact Real.sqrt_le_sqrt (hμ_anti hij)
    · simp only [hi, hj, ↓reduceDIte]
      have h1 : 1 ≤ Real.sqrt (μ ⟨i.1, hi⟩) := by
        simpa using Real.sqrt_le_sqrt (hμ_ge1 ⟨i.1, hi⟩)
      have h2 : 1 ≤ Real.sqrt (μ ⟨j.rev.1, by simp [Fin.val_rev]; omega⟩) := by
        simpa using Real.sqrt_le_sqrt (hμ_ge1 ⟨j.rev.1, by simp [Fin.val_rev]; omega⟩)
      exact (inv_le_one_of_one_le₀ h2).trans h1
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      have hrev : j.rev.1 ≤ i.rev.1 := by simp [Fin.val_rev]; omega
      have hpos : 0 < Real.sqrt (μ ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩) :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hμ_ge1 _))
      exact inv_anti₀ hpos (Real.sqrt_le_sqrt (hμ_anti hrev))
  have hw_orth : ∀ i j, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [w]
    by_cases hi : i.1 < g <;> by_cases hj : j.1 < g
    · simp only [hi, hj, ↓reduceDIte, hv_orth]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (Fin.ext (Fin.mk.inj h1))).elim
      · subst h2; exact (h1 rfl).elim
      · rfl
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hi, hj, ↓reduceDIte, hne, ↓reduceIte]
      exact hv_Jorth _ _
    · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hi, hj, ↓reduceDIte, hne, ↓reduceIte]
      rw [real_inner_comm]
      exact hv_Jorth _ _
    · simp only [hi, hj, ↓reduceDIte, hJ_inner, hv_orth]
      split_ifs with h1 h2 h2
      · rfl
      · have hrij : i.rev = j.rev := Fin.ext (Fin.mk.inj h1)
        exact (h2 (by rw [← Fin.rev_rev i, ← Fin.rev_rev j, hrij])).elim
      · subst h2; exact (h1 rfl).elim
      · rfl
  have hSw : ∀ k, S (w k) = (d k ^ 2) • w k := fun k ↦ by
    dsimp only [w, d]
    split_ifs with hk
    · rw [hSv, Real.sq_sqrt (le_trans zero_le_one (hμ_ge1 _))]
    · rw [hSJv, inv_pow, Real.sq_sqrt (le_trans zero_le_one (hμ_ge1 _))]
  have hw_symp : ∀ i j, stdSympForm g (w i).ofLp (w j).ofLp = stdSympMat g i j := fun i j ↦ by
    have hform : ∀ x y : EuclideanSpace ℝ (Fin (2 * g)),
        stdSympForm g x.ofLp y.ofLp = ⟪x, -Jop y⟫_ℝ := fun x y ↦ by
      rw [stdSympForm_apply, euclidOp_inner_eq_dotProduct]
      congr 1
      ext r
      change (stdSympMat g *ᵥ y.ofLp) r = -(euclidOp g (-stdSympMat g) y) r
      rw [euclidOp_apply_coord, Matrix.neg_mulVec, Pi.neg_apply, neg_neg]
    rw [hform, inner_neg_right]
    have hJw : ∀ k, Jop (w k) = stdSympSign g k • w k.rev := fun k ↦ by
      dsimp only [w]
      rw [stdSympSign_def]
      by_cases hk : k.1 < g
      · have hkr : ¬ k.rev.1 < g := by simp [Fin.val_rev]; omega
        simp only [hk, hkr, ↓reduceDIte, ↓reduceIte, one_smul]
        have hidx : (⟨k.rev.rev.1, by simp [Fin.rev_rev]; omega⟩ : Fin g) = ⟨k.1, hk⟩ :=
          Fin.ext (by simp [Fin.rev_rev])
        rw [hidx]
      · have hkr : k.rev.1 < g := by simp [Fin.val_rev]; omega
        simp only [hk, hkr, ↓reduceDIte, ↓reduceIte, hJ_sq, neg_one_smul]
    rw [hJw j, real_inner_smul_right, hw_orth, stdSympMat_apply]
    by_cases h : i = j.rev
    · subst h
      simp only [Fin.rev_rev, ↓reduceIte, mul_one, stdSympSign_rev]
    · have hjr : j ≠ i.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
      simp only [h, hjr, ↓reduceIte, mul_zero, neg_zero]
  let V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ := Matrix.of fun k j ↦ (w k).ofLp j
  have hVVt : V * Vᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hw_orth i j
    rw [euclidOp_inner_eq_dotProduct, dotProduct] at h
    exact h
  have hVtV : Vᵀ * V = 1 := mul_eq_one_comm.mp hVVt
  have hVt_symp : IsSympMat g Vᵀ := by
    rw [isSympMat_def]
    ext i j
    have hmul : ((Vᵀ)ᵀ * stdSympMat g * Vᵀ) i j = stdSympForm g (w i).ofLp (w j).ofLp := by
      rw [Matrix.transpose_transpose, stdSympForm_apply, Matrix.mul_apply]
      change ∑ k, (V * stdSympMat g) i k * (w j).ofLp k =
        ∑ r, (w i).ofLp r * ∑ k, stdSympMat g r k * (w j).ofLp k
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      change (w i).ofLp r * stdSympMat g r k * (w j).ofLp k = _
      ring
    rw [hmul, hw_symp]
  have hV_symp : IsSympMat g V := by
    simpa [Matrix.transpose_transpose] using isSympMat_transpose hVt_symp
  have hVSVt : V * (Aᵀ * A) * Vᵀ = Matrix.diagonal (fun k ↦ d k ^ 2) := by
    ext i j
    have hcol : ∀ k, (Aᵀ * A) *ᵥ (w k).ofLp = (d k ^ 2) • (w k).ofLp := fun k ↦ by
      ext r
      have := congrArg (fun z : EuclideanSpace ℝ (Fin (2 * g)) ↦ z r) (hSw k)
      simpa [S, euclidOp_apply_coord] using this
    have hlhs : (V * (Aᵀ * A) * Vᵀ) i j =
        dotProduct (w i).ofLp ((Aᵀ * A) *ᵥ (w j).ofLp) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      change ∑ r, (w i).ofLp r * ∑ k, (Aᵀ * A) r k * (w j).ofLp k = _
      rfl
    rw [hlhs, hcol j, dotProduct_smul, smul_eq_mul, ← euclidOp_inner_eq_dotProduct, hw_orth,
      Matrix.diagonal_apply]
    split_ifs with h
    · subst h; ring
    · ring
  let D := Matrix.diagonal d
  let Dinv := Matrix.diagonal (fun k ↦ (d k)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (hd_pos i).ne'
    · rfl
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hd_pos i).ne'
    · rfl
  have hDinv_symp : IsSympMat g Dinv := isSympMat_diagonal_reciprocal fun i ↦ by
    rw [hd_rev, inv_inv, inv_mul_cancel₀ (hd_pos i).ne']
  let U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ := A * Vᵀ * Dinv
  have hU_symp : IsSympMat g U := isSympMat_mul (isSympMat_mul hA hVt_symp) hDinv_symp
  have hUtU : Uᵀ * U = 1 := by
    dsimp only [U]
    calc (A * Vᵀ * Dinv)ᵀ * (A * Vᵀ * Dinv)
        = Dinv * (V * (Aᵀ * A) * Vᵀ) * Dinv := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Dinv,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun k ↦ d k ^ 2) * Dinv := by rw [hVSVt]
      _ = 1 := by
          ext i j
          simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; field_simp [(hd_pos i).ne']
          · rfl
  have hA_eq : A = U * D * V := by
    dsimp only [U]
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (Vᵀ * V) := by rw [hVtV]
      _ = A * Vᵀ * (Dinv * D) * V := by rw [hDinvD, Matrix.mul_one, Matrix.mul_assoc]
      _ = A * Vᵀ * Dinv * D * V := by simp only [Matrix.mul_assoc]
  have hd_sv : ∀ i : Fin (2 * g), d i = (euclidOp g A).singularValues i := fun i ↦ by
    have hfac : euclidOp g A =
        (euclidOrthoEquiv hUtU : EuclideanSpace ℝ (Fin (2 * g)) →ₗ[ℝ] _) ∘ₗ
          euclidOp g D ∘ₗ
          (euclidOrthoEquiv hVtV : EuclideanSpace ℝ (Fin (2 * g)) →ₗ[ℝ] _) := by
      ext x
      simp [hA_eq, euclidOp_mul, euclidOrthoEquiv]
    rw [hfac, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
    have hdiag := Matrix.singularValues_toLin_diagonal (euclidBasis g) d (Equiv.refl (Fin (2 * g)))
      (fun a b hab ↦ by
        simp only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_pos (hd_pos a),
          abs_of_pos (hd_pos b)]
        exact hd_anti hab) i
    simpa [euclidOp_def, D, abs_of_pos (hd_pos i)] using hdiag.symm
  exact ⟨U, V, d, hU_symp, hUtU, hV_symp, hVtV, hd_pos, hd_anti, hd_rev, hA_eq, hd_sv⟩

end SymplecticSVD


end Dynamics
