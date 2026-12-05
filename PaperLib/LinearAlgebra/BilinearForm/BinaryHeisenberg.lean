module

public import PaperLib.AlgebraicGeometry.ThetaFunction.Characteristic
public import PaperLib.Geometry.Sphere.ProjectiveDesign
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Skew-Symmetric Matrices over $\mathbb{F}_2$, Boolean Heisenberg Groups, and Kerdock Bases

This module develops the finite-field bilinear and representation-theoretic foundations for
Kerdock-type mutually unbiased orthonormal bases on `EuclideanSpace ℝ (Fin k → ZMod 2)`:

1. **Skew-symmetric `ZMod 2` matrices and upper-triangular quadratic forms** (`namespace Matrix`):
   alternating (`IsSkewSymmZModTwo`) matrices `M : Matrix (Fin k) (Fin k) (ZMod 2)` with
   `M.IsSymm` and vanishing diagonal, equivalence with `LinearMap.IsAlt (Matrix.toBilin' M)`,
   the strict upper-triangular part `Matrix.upperPart`, and the associated quadratic form
   `Matrix.skewQuadForm`, together with its polarization identity and isotropy.
2. **The Boolean Heisenberg group** (`BinaryHeisenberg.HeisenbergZModTwo k`): triples
   `(p, q, ε)` with group law `(p, q, ε) * (p', q', ε') = (p + p', q + q', ε + ε' + q ⬝ᵥ p')`,
   commutator formula, identification at `k = 1` with `TauCeti.HeisenbergGroup (ZMod 2)`,
   isomorphism `mulEquivExtraspecialPlus` with `ExtraspecialPlus 2 k`, extraspecial `2`-group
   verification for `1 ≤ k` (and negative witness at `k = 0`), and Lagrangian homomorphisms
   `BinaryHeisenberg.HeisenbergZModTwo.lagrangianHom` associated to skew-symmetric matrices.
3. **Schrödinger representation and Kerdock projections** (`namespace InnerProductGeometry`):
   translation and phase operators `shiftOp` and `phaseOp` (using `AlgebraicGeometry.zmod2Sign`)
   on `EuclideanSpace ℝ (Fin k → ZMod 2)`, Weyl commutation `phaseOp_comp_shiftOp`, trace
   orthogonality `trace_shiftOp_comp_phaseOp`, the unitary/isometric representation
   `schrodingerRep`, and rank-one orthogonal projections `kerdockProj M w`.
4. **Kerdock vectors and mutually unbiased orthonormal bases** (`namespace InnerProductGeometry`):
   the vectors `kerdockVec M w`, eigenvector invariance `schrodingerRep_lagrangian_kerdockVec`,
   projection identification `kerdockProj_eq_rankOne`, inner-product kernel formula
   `inner_kerdockVec_sq_eq_sum_ker`, orthonormality (`orthonormal_kerdockVec`,
   `kerdockOrthonormalBasis`), unbiasedness (`areUnbiased_kerdockVec_of_isUnit`,
   `areUnbiased_euclideanBasis_kerdockVec`), and concrete `k = 2` witnesses.

## Main declarations

* `Matrix.IsSkewSymmZModTwo`, `Matrix.isSkewSymmZModTwo_iff_isAlt_toBilin'`,
  `Matrix.upperPart`, `Matrix.upperPart_add_transpose_eq`, `Matrix.skewQuadForm`,
  `Matrix.skewQuadForm_add`, `Matrix.skewQuadForm_zero`,
  `Matrix.dotProduct_mulVec_self_eq_zero_of_isSkewSymmZModTwo`
* `BinaryHeisenberg.HeisenbergZModTwo`,
  `BinaryHeisenberg.HeisenbergZModTwo.commutatorElement_eq`,
  `BinaryHeisenberg.heisenbergZModTwoFinOneEquiv`,
  `BinaryHeisenberg.HeisenbergZModTwo.mulEquivExtraspecialPlus`,
  `BinaryHeisenberg.HeisenbergZModTwo.isExtraspecialPGroup`,
  `BinaryHeisenberg.HeisenbergZModTwo.not_isExtraspecialPGroup_zero`,
  `BinaryHeisenberg.HeisenbergZModTwo.lagrangianMap`,
  `BinaryHeisenberg.HeisenbergZModTwo.lagrangianHom`
* `InnerProductGeometry.shiftOp`, `InnerProductGeometry.phaseOp`,
  `InnerProductGeometry.phaseOp_comp_shiftOp`, `InnerProductGeometry.sum_zmod2Sign_dotProduct`,
  `InnerProductGeometry.trace_shiftOp_comp_phaseOp`, `InnerProductGeometry.schrodingerRep`,
  `InnerProductGeometry.schrodingerEndHom`, `InnerProductGeometry.kerdockProj`,
  `InnerProductGeometry.kerdockProj_mul_kerdockProj`,
  `InnerProductGeometry.isSymmetric_kerdockProj`, `InnerProductGeometry.trace_kerdockProj`
* `InnerProductGeometry.kerdockVec`, `InnerProductGeometry.schrodingerRep_lagrangian_kerdockVec`,
  `InnerProductGeometry.kerdockProj_eq_rankOne`,
  `InnerProductGeometry.inner_kerdockVec_sq_eq_trace_kerdockProj`,
  `InnerProductGeometry.inner_kerdockVec_sq_eq_sum_ker`,
  `InnerProductGeometry.orthonormal_kerdockVec`, `InnerProductGeometry.kerdockOrthonormalBasis`,
  `InnerProductGeometry.areUnbiased_kerdockVec_of_isUnit`,
  `InnerProductGeometry.areUnbiased_euclideanBasis_kerdockVec`,
  `InnerProductGeometry.areUnbiased_kerdockVec_zero_skewSwapZModTwo`,
  `InnerProductGeometry.not_areUnbiased_kerdockVec_zero_zero`
-/

@[expose] public section

open scoped Matrix BigOperators

/-! ### Private `ZMod 2` arithmetic helpers -/

section ZModTwoHelpers

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {k : ℕ} (x : Fin k → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

private lemma zmod2_vec_add_eq_zero_iff {k : ℕ} (x y : Fin k → ZMod 2) : x + y = 0 ↔ x = y := by
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, zmod2_add_eq_zero_iff]

end ZModTwoHelpers

/-! ### Section 1: Skew-symmetric `ZMod 2` matrices and upper-triangular quadratic forms -/

namespace Matrix

section SkewSymmZModTwo

variable {k : ℕ}

/-- A `k × k` matrix over `ZMod 2` is **skew-symmetric** (alternating) if it is symmetric
(`M.IsSymm`) and every diagonal entry vanishes (`∀ i, M i i = 0`). -/
def IsSkewSymmZModTwo (M : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  M.IsSymm ∧ ∀ i, M i i = 0

/-- Definitional unfolding of `Matrix.IsSkewSymmZModTwo`. -/
theorem isSkewSymmZModTwo_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    M.IsSkewSymmZModTwo = (M.IsSymm ∧ ∀ i, M i i = 0) :=
  rfl

/-- Characterization of `Matrix.IsSkewSymmZModTwo`. -/
@[simp, grind =]
theorem isSkewSymmZModTwo_iff {M : Matrix (Fin k) (Fin k) (ZMod 2)} :
    M.IsSkewSymmZModTwo ↔ M.IsSymm ∧ ∀ i, M i i = 0 :=
  Iff.rfl

/-- A skew-symmetric `ZMod 2` matrix is symmetric. -/
theorem IsSkewSymmZModTwo.isSymm {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : M.IsSkewSymmZModTwo) :
    M.IsSymm :=
  hM.1

/-- Every diagonal entry of a skew-symmetric `ZMod 2` matrix vanishes. -/
theorem IsSkewSymmZModTwo.diag_eq_zero {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (i : Fin k) : M i i = 0 :=
  hM.2 i

/-- Off-diagonal symmetry `M j i = M i j` for a skew-symmetric `ZMod 2` matrix. -/
theorem IsSkewSymmZModTwo.apply_symm {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (i j : Fin k) : M j i = M i j :=
  congrFun (congrFun hM.1 i) j

/-- The zero `k × k` matrix over `ZMod 2` is skew-symmetric. -/
theorem isSkewSymmZModTwo_zero : (0 : Matrix (Fin k) (Fin k) (ZMod 2)).IsSkewSymmZModTwo :=
  ⟨by simp, fun _ ↦ rfl⟩

/-- Skew-symmetric `ZMod 2` matrices are closed under addition. -/
theorem IsSkewSymmZModTwo.add {M N : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (hN : N.IsSkewSymmZModTwo) :
    (M + N).IsSkewSymmZModTwo :=
  ⟨hM.1.add hN.1, fun i ↦ by simp [hM.2 i, hN.2 i]⟩

/-- Transposing a skew-symmetric `ZMod 2` matrix preserves `IsSkewSymmZModTwo`. -/
theorem IsSkewSymmZModTwo.transpose {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) : Mᵀ.IsSkewSymmZModTwo :=
  ⟨by rw [IsSymm, transpose_transpose, hM.1], fun i ↦ hM.2 i⟩

/-- Transpose invariance of `Matrix.IsSkewSymmZModTwo`. -/
theorem isSkewSymmZModTwo_transpose {M : Matrix (Fin k) (Fin k) (ZMod 2)} :
    Mᵀ.IsSkewSymmZModTwo ↔ M.IsSkewSymmZModTwo :=
  ⟨fun h ↦ transpose_transpose M ▸ h.transpose, IsSkewSymmZModTwo.transpose⟩

/-- A `k × k` matrix over `ZMod 2` is skew-symmetric if and only if its associated bilinear form
`Matrix.toBilin' M` is alternating (`x ⬝ᵥ M *ᵥ x = 0` for all `x`). -/
theorem isSkewSymmZModTwo_iff_isAlt_toBilin' (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    M.IsSkewSymmZModTwo ↔ (Matrix.toBilin' M).IsAlt := by
  refine ⟨fun hM x ↦ ?_, fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [Matrix.toBilin'_apply, ← Finset.sum_product']
    refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
      Prod.swap_swap
    · simp only [Prod.fst_swap, Prod.snd_swap, hM.apply_symm p.1 p.2]
      calc
        x p.1 * M p.1 p.2 * x p.2 + x p.2 * M p.1 p.2 * x p.1
          = (2 : ZMod 2) * (x p.1 * M p.1 p.2 * x p.2) := by ring
        _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    · obtain ⟨i, j⟩ := p
      obtain rfl : i = j := congrArg Prod.fst hswap.symm
      simp [hM.2] at hp
  · ext i j
    have hij := h (Pi.single i 1 + Pi.single j 1)
    simp only [map_add, LinearMap.add_apply, h (Pi.single i 1), h (Pi.single j 1), zero_add,
      add_zero] at hij
    have hsum : M j i + M i j = 0 := by
      simpa [Matrix.toBilin'_apply', dotProduct_single, mulVec_single] using hij
    exact (zmod2_add_eq_zero_iff (M j i) (M i j)).mp hsum
  · simpa [Matrix.toBilin'_apply', dotProduct_single, mulVec_single] using h (Pi.single i 1)

/-- Strict upper-triangular part `upperPart M` of a `k × k` matrix over `ZMod 2`, with entries
`M i j` for `i < j` and `0` otherwise. -/
def upperPart (M : Matrix (Fin k) (Fin k) (ZMod 2)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j ↦ if i < j then M i j else 0

/-- Definitional unfolding of `Matrix.upperPart`. -/
theorem upperPart_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    upperPart M = Matrix.of fun i j ↦ if i < j then M i j else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.upperPart`. -/
@[simp, grind =]
theorem upperPart_apply (M : Matrix (Fin k) (Fin k) (ZMod 2)) (i j : Fin k) :
    upperPart M i j = if i < j then M i j else 0 :=
  rfl

/-- The strict upper-triangular part of the zero matrix is zero. -/
@[simp]
theorem upperPart_zero : upperPart (0 : Matrix (Fin k) (Fin k) (ZMod 2)) = 0 := by
  ext i j
  simp

/-- `Matrix.upperPart` is additive. -/
theorem upperPart_add (M N : Matrix (Fin k) (Fin k) (ZMod 2)) :
    upperPart (M + N) = upperPart M + upperPart N := by
  ext i j
  simp only [upperPart_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- For any skew-symmetric matrix `M` over `ZMod 2`, `upperPart M + (upperPart M)ᵀ = M`. -/
theorem upperPart_add_transpose_eq {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) :
    upperPart M + (upperPart M)ᵀ = M := by
  ext i j
  simp only [Matrix.add_apply, transpose_apply, upperPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.not_gt]
  · simp [hM.diag_eq_zero i]
  · simp [hji, hji.not_gt, hM.apply_symm j i]

/-- Quadratic form `skewQuadForm M x = x ⬝ᵥ ((upperPart M) *ᵥ x)` on `Fin k → ZMod 2`
associated to the strict upper-triangular part of `M`. -/
def skewQuadForm (M : Matrix (Fin k) (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) : ZMod 2 :=
  x ⬝ᵥ ((upperPart M) *ᵥ x)

/-- Definitional unfolding of `Matrix.skewQuadForm`. -/
theorem skewQuadForm_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) :
    skewQuadForm M x = x ⬝ᵥ ((upperPart M) *ᵥ x) :=
  rfl

/-- Evaluation of `Matrix.skewQuadForm`. -/
@[simp, grind =]
theorem skewQuadForm_apply (M : Matrix (Fin k) (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) :
    skewQuadForm M x = x ⬝ᵥ ((upperPart M) *ᵥ x) :=
  rfl

/-- `Matrix.skewQuadForm M` vanishes at `0`. -/
theorem skewQuadForm_zero (M : Matrix (Fin k) (Fin k) (ZMod 2)) : M.skewQuadForm 0 = 0 := by
  simp

/-- The quadratic form associated to the zero matrix vanishes identically. -/
theorem zero_skewQuadForm (x : Fin k → ZMod 2) :
    (0 : Matrix (Fin k) (Fin k) (ZMod 2)).skewQuadForm x = 0 := by
  simp

/-- `Matrix.skewQuadForm` is additive in the matrix argument. -/
theorem skewQuadForm_add_matrix (M N : Matrix (Fin k) (Fin k) (ZMod 2)) (x : Fin k → ZMod 2) :
    (M + N).skewQuadForm x = M.skewQuadForm x + N.skewQuadForm x := by
  simp [upperPart_add, add_mulVec, dotProduct_add]

/-- **Polarization identity** for `Matrix.skewQuadForm`: when `M` is skew-symmetric over `ZMod 2`,
`Q_M(x + y) = Q_M(x) + x ⬝ᵥ (M *ᵥ y) + Q_M(y)`. -/
theorem skewQuadForm_add {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : M.IsSkewSymmZModTwo)
    (x y : Fin k → ZMod 2) :
    M.skewQuadForm (x + y) = M.skewQuadForm x + x ⬝ᵥ (M *ᵥ y) + M.skewQuadForm y := by
  simp only [skewQuadForm_apply, mulVec_add, add_dotProduct, dotProduct_add]
  have hcross : y ⬝ᵥ ((upperPart M) *ᵥ x) = x ⬝ᵥ ((upperPart M)ᵀ *ᵥ y) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  have hmid : x ⬝ᵥ ((upperPart M) *ᵥ y) + y ⬝ᵥ ((upperPart M) *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [hcross, ← dotProduct_add, ← add_mulVec, upperPart_add_transpose_eq hM]
  calc
    (x ⬝ᵥ (upperPart M) *ᵥ x + y ⬝ᵥ (upperPart M) *ᵥ x) +
        (x ⬝ᵥ (upperPart M) *ᵥ y + y ⬝ᵥ (upperPart M) *ᵥ y)
      = x ⬝ᵥ (upperPart M) *ᵥ x +
          (x ⬝ᵥ (upperPart M) *ᵥ y + y ⬝ᵥ (upperPart M) *ᵥ x) +
          y ⬝ᵥ (upperPart M) *ᵥ y := by ring
    _ = x ⬝ᵥ (upperPart M) *ᵥ x + x ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (upperPart M) *ᵥ y := by rw [hmid]

/-- **Isotropy** of skew-symmetric `ZMod 2` matrices: `x ⬝ᵥ (M *ᵥ x) = 0` for all `x`. -/
theorem dotProduct_mulVec_self_eq_zero_of_isSkewSymmZModTwo
    {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : M.IsSkewSymmZModTwo) (x : Fin k → ZMod 2) :
    x ⬝ᵥ (M *ᵥ x) = 0 := by
  simpa [Matrix.toBilin'_apply'] using (isSkewSymmZModTwo_iff_isAlt_toBilin' M).mp hM x

/-- Standard `2 × 2` symmetric swap matrix `[[0, 1], [1, 0]]` over `ZMod 2`, constructed via
`Matrix.of` without nested `!![...]` notation. -/
def skewSwapZModTwo : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `Matrix.skewSwapZModTwo`. -/
theorem skewSwapZModTwo_def :
    skewSwapZModTwo = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 :=
  rfl

/-- Entrywise evaluation of `Matrix.skewSwapZModTwo`. -/
@[simp, grind =]
theorem skewSwapZModTwo_apply (i j : Fin 2) :
    skewSwapZModTwo i j = if i = j then 0 else 1 :=
  rfl

/-- Positive witness for `Matrix.IsSkewSymmZModTwo`: `skewSwapZModTwo` is skew-symmetric. -/
theorem isSkewSymmZModTwo_skewSwapZModTwo : skewSwapZModTwo.IsSkewSymmZModTwo := by
  refine ⟨?_, fun i ↦ by simp⟩
  ext i j
  simp only [transpose_apply, skewSwapZModTwo_apply, eq_comm]

/-- `Matrix.skewSwapZModTwo` is nonzero. -/
theorem skewSwapZModTwo_ne_zero : skewSwapZModTwo ≠ 0 := by
  intro h
  have h01 : skewSwapZModTwo 0 1 = 0 := by rw [h]; rfl
  simp at h01

/-- `Matrix.skewSwapZModTwo` is a unit (`skewSwapZModTwo * skewSwapZModTwo = 1`). -/
theorem isUnit_skewSwapZModTwo : IsUnit skewSwapZModTwo := by
  have hmul : skewSwapZModTwo * skewSwapZModTwo = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨⟨skewSwapZModTwo, skewSwapZModTwo, hmul, hmul⟩, rfl⟩

/-- Negative witness for `Matrix.IsSkewSymmZModTwo`: the `2 × 2` identity matrix over `ZMod 2`
is symmetric yet not skew-symmetric (`IsSkewSymmZModTwo`), as its diagonal is nonzero. -/
theorem not_isSkewSymmZModTwo_one : ¬ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsSkewSymmZModTwo := by
  intro h
  have h00 := h.diag_eq_zero 0
  simp at h00

end SkewSymmZModTwo

end Matrix

/-! ### Section 2: The Boolean Heisenberg group `BinaryHeisenberg.HeisenbergZModTwo k` -/

namespace BinaryHeisenberg

open TauCeti
open scoped commutatorElement

/-- The **Boolean Heisenberg group** `H_{2k+1}(𝔽₂)` of triples `(p, q, ε)` with
`p, q : Fin k → ZMod 2` and `ε : ZMod 2`, equipped with the multiplication
`(p, q, ε) * (p', q', ε') = (p + p', q + q', ε + ε' + q ⬝ᵥ p')`. -/
@[ext]
structure HeisenbergZModTwo (k : ℕ) where
  /-- The translation vector coordinate `p ∈ 𝔽₂ᵏ`. -/
  p : Fin k → ZMod 2
  /-- The phase vector coordinate `q ∈ 𝔽₂ᵏ`. -/
  q : Fin k → ZMod 2
  /-- The central phase sign coordinate `ε ∈ 𝔽₂`. -/
  eps : ZMod 2

namespace HeisenbergZModTwo

section GroupStructure

variable {k : ℕ}

/-- Equivalence between `HeisenbergZModTwo k` and the product
`(Fin k → ZMod 2) × (Fin k → ZMod 2) × ZMod 2`. -/
def equivProd : HeisenbergZModTwo k ≃ (Fin k → ZMod 2) × (Fin k → ZMod 2) × ZMod 2 where
  toFun a := (a.p, a.q, a.eps)
  invFun a := ⟨a.1, a.2.1, a.2.2⟩

@[simp]
theorem equivProd_apply (a : HeisenbergZModTwo k) : equivProd a = (a.p, a.q, a.eps) :=
  rfl

@[simp]
theorem equivProd_symm_apply (a : (Fin k → ZMod 2) × (Fin k → ZMod 2) × ZMod 2) :
    equivProd.symm a = ⟨a.1, a.2.1, a.2.2⟩ :=
  rfl

/-- Finite type instance on `HeisenbergZModTwo k` via `equivProd`. -/
instance instFintype : Fintype (HeisenbergZModTwo k) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Nontriviality witness `(0, 0, 0) ≠ (0, 0, 1)` on `HeisenbergZModTwo k`. -/
instance instNontrivial : Nontrivial (HeisenbergZModTwo k) :=
  ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, fun h ↦ by
    have h1 := congrArg HeisenbergZModTwo.eps h
    simp at h1⟩⟩

/-- Cardinality of `HeisenbergZModTwo k` equals `2 ^ (2 * k + 1)`. -/
theorem card_eq : Fintype.card (HeisenbergZModTwo k) = 2 ^ (2 * k + 1) := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- Group multiplication on `HeisenbergZModTwo k` given by the Heisenberg cocycle. -/
instance instMul : Mul (HeisenbergZModTwo k) :=
  ⟨fun a b ↦ ⟨a.p + b.p, a.q + b.q, a.eps + b.eps + a.q ⬝ᵥ b.p⟩⟩

/-- Identity element `(0, 0, 0)` of `HeisenbergZModTwo k`. -/
instance instOne : One (HeisenbergZModTwo k) :=
  ⟨⟨0, 0, 0⟩⟩

/-- Group inverse `(p, q, eps) ↦ (p, q, eps + q ⬝ᵥ p)` on `HeisenbergZModTwo k`. -/
instance instInv : Inv (HeisenbergZModTwo k) :=
  ⟨fun a ↦ ⟨a.p, a.q, a.eps + a.q ⬝ᵥ a.p⟩⟩

@[simp] theorem mul_p (a b : HeisenbergZModTwo k) : (a * b).p = a.p + b.p := rfl

@[simp] theorem mul_q (a b : HeisenbergZModTwo k) : (a * b).q = a.q + b.q := rfl

@[simp] theorem mul_eps (a b : HeisenbergZModTwo k) :
    (a * b).eps = a.eps + b.eps + a.q ⬝ᵥ b.p := rfl

@[simp] theorem one_p : (1 : HeisenbergZModTwo k).p = 0 := rfl

@[simp] theorem one_q : (1 : HeisenbergZModTwo k).q = 0 := rfl

@[simp] theorem one_eps : (1 : HeisenbergZModTwo k).eps = 0 := rfl

@[simp] theorem inv_p (a : HeisenbergZModTwo k) : a⁻¹.p = a.p := rfl

@[simp] theorem inv_q (a : HeisenbergZModTwo k) : a⁻¹.q = a.q := rfl

@[simp] theorem inv_eps (a : HeisenbergZModTwo k) : a⁻¹.eps = a.eps + a.q ⬝ᵥ a.p := rfl

/-- Group structure on `HeisenbergZModTwo k`. -/
instance instGroup : Group (HeisenbergZModTwo k) where
  mul_assoc a b c := by
    ext i
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_eps, mul_q, mul_p, add_dotProduct, dotProduct_add]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext i
    · simp [zmod2_add_self]
    · simp [zmod2_add_self]
    · simp only [mul_eps, inv_eps, inv_q, one_eps]
      calc
        a.eps + a.q ⬝ᵥ a.p + a.eps + a.q ⬝ᵥ a.p
          = (a.eps + a.eps) + (a.q ⬝ᵥ a.p + a.q ⬝ᵥ a.p) := by ring
        _ = 0 := by simp [zmod2_add_self]

/-- **Commutator formula** in `HeisenbergZModTwo k`:
`⁅(p, q, ε), (p', q', ε')⁆ = (0, 0, q ⬝ᵥ p' + q' ⬝ᵥ p)`. -/
theorem commutatorElement_eq (a b : HeisenbergZModTwo k) :
    ⁅a, b⁆ = ⟨0, 0, a.q ⬝ᵥ b.p + b.q ⬝ᵥ a.p⟩ := by
  ext i
  · simp only [commutatorElement_def, mul_p, inv_p, Pi.add_apply, Pi.zero_apply]
    calc
      a.p i + b.p i + a.p i + b.p i = (a.p i + a.p i) + (b.p i + b.p i) := by ring
      _ = 0 := by simp [zmod2_add_self]
  · simp only [commutatorElement_def, mul_q, inv_q, Pi.add_apply, Pi.zero_apply]
    calc
      a.q i + b.q i + a.q i + b.q i = (a.q i + a.q i) + (b.q i + b.q i) := by ring
      _ = 0 := by simp [zmod2_add_self]
  · simp only [commutatorElement_def, mul_eps, mul_q, inv_p, inv_q, inv_eps, add_dotProduct]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide]

/-- Non-abelianness witness on `HeisenbergZModTwo 1`: the generators `(e₀, 0, 0)` and
`(0, e₀, 0)` do not commute. -/
theorem exists_mul_ne_mul_fin_one :
    ∃ a b : HeisenbergZModTwo 1, a * b ≠ b * a := by
  refine ⟨⟨fun _ ↦ 1, 0, 0⟩, ⟨0, fun _ ↦ 1, 0⟩, fun h ↦ ?_⟩
  have heps := congrArg HeisenbergZModTwo.eps h
  simp [dotProduct] at heps

end GroupStructure

section ExtraspecialBridge

/-- Canonical isomorphism `HeisenbergZModTwo k ≃* ExtraspecialPlus 2 k` sending
`(p, q, ε)` to `(fun i ↦ (q i, p i), ε)`. -/
def mulEquivExtraspecialPlus (k : ℕ) : HeisenbergZModTwo k ≃* ExtraspecialPlus 2 k where
  toFun a := ⟨fun i ↦ (a.q i, a.p i), a.eps⟩
  invFun b := ⟨fun i ↦ (b.vec i).2, fun i ↦ (b.vec i).1, b.z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `mulEquivExtraspecialPlus`. -/
@[simp, grind =]
theorem mulEquivExtraspecialPlus_apply (k : ℕ) (a : HeisenbergZModTwo k) :
    mulEquivExtraspecialPlus k a = ⟨fun i ↦ (a.q i, a.p i), a.eps⟩ :=
  rfl

/-- Evaluation of `(mulEquivExtraspecialPlus k).symm`. -/
@[simp, grind =]
theorem mulEquivExtraspecialPlus_symm_apply (k : ℕ) (b : ExtraspecialPlus 2 k) :
    (mulEquivExtraspecialPlus k).symm b =
      ⟨fun i ↦ (b.vec i).2, fun i ↦ (b.vec i).1, b.z⟩ :=
  rfl

/-- For every `1 ≤ k`, `HeisenbergZModTwo k` is an extraspecial `2`-group. -/
theorem isExtraspecialPGroup {k : ℕ} (hk : 1 ≤ k) :
    IsExtraspecialPGroup 2 (HeisenbergZModTwo k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isExtraspecialPGroup_congr (mulEquivExtraspecialPlus k)).mpr
    (ExtraspecialPlus.isExtraspecialPGroup hk)

/-- Negative sharpness witness at `k = 0`: `HeisenbergZModTwo 0` is commutative of order `2`,
hence is not an extraspecial `2`-group. -/
theorem not_isExtraspecialPGroup_zero :
    ¬ IsExtraspecialPGroup 2 (HeisenbergZModTwo 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcomm : IsMulCommutative (HeisenbergZModTwo 0) := ⟨⟨fun a b ↦ by
    ext i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · simp [add_comm]⟩⟩
  exact fun h ↦ h.not_isMulCommutative hcomm

end ExtraspecialBridge

section Lagrangian

variable {k : ℕ}

/-- Unbundled **Lagrangian embedding** `p ↦ (p, M *ᵥ p, Q_M(p) + w ⬝ᵥ p)` from `Fin k → ZMod 2`
into `HeisenbergZModTwo k`. -/
def lagrangianMap (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w p : Fin k → ZMod 2) :
    HeisenbergZModTwo k :=
  ⟨p, M *ᵥ p, M.skewQuadForm p + w ⬝ᵥ p⟩

/-- Definitional unfolding of `lagrangianMap`. -/
theorem lagrangianMap_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w p : Fin k → ZMod 2) :
    lagrangianMap M w p = ⟨p, M *ᵥ p, M.skewQuadForm p + w ⬝ᵥ p⟩ :=
  rfl

@[simp, grind =]
theorem lagrangianMap_p (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w p : Fin k → ZMod 2) :
    (lagrangianMap M w p).p = p :=
  rfl

@[simp, grind =]
theorem lagrangianMap_q (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w p : Fin k → ZMod 2) :
    (lagrangianMap M w p).q = M *ᵥ p :=
  rfl

@[simp, grind =]
theorem lagrangianMap_eps (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w p : Fin k → ZMod 2) :
    (lagrangianMap M w p).eps = M.skewQuadForm p + w ⬝ᵥ p :=
  rfl

/-- `lagrangianMap M w` sends `0` to `1`. -/
@[simp]
theorem lagrangianMap_zero (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    lagrangianMap M w 0 = 1 := by
  ext <;> simp

/-- When `M` is skew-symmetric over `ZMod 2`, `lagrangianMap M w` is an additive-to-multiplicative
homomorphism: `lagrangianMap M w (p + p') = lagrangianMap M w p * lagrangianMap M w p'`. -/
theorem lagrangianMap_add {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : M.IsSkewSymmZModTwo)
    (w p p' : Fin k → ZMod 2) :
    lagrangianMap M w (p + p') = lagrangianMap M w p * lagrangianMap M w p' := by
  ext i
  · simp
  · simp [Matrix.mulVec_add]
  · simp only [lagrangianMap_eps, mul_eps, lagrangianMap_q, lagrangianMap_p,
      Matrix.skewQuadForm_add hM, dotProduct_add]
    have hsymm : (M *ᵥ p) ⬝ᵥ p' = p ⬝ᵥ (M *ᵥ p') := by
      nth_rw 1 [← hM.isSymm]
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hsymm]
    ring

/-- **Lagrangian group homomorphism** `ψ_{M, w} : Multiplicative (Fin k → ZMod 2) →*
HeisenbergZModTwo k` sending `p` to `(p, M *ᵥ p, Q_M(p) + w ⬝ᵥ p)` for skew-symmetric `M`. -/
def lagrangianHom (M : Matrix (Fin k) (Fin k) (ZMod 2)) (hM : M.IsSkewSymmZModTwo)
    (w : Fin k → ZMod 2) : Multiplicative (Fin k → ZMod 2) →* HeisenbergZModTwo k where
  toFun p := lagrangianMap M w p.toAdd
  map_one' := lagrangianMap_zero M w
  map_mul' p p' := lagrangianMap_add hM w p.toAdd p'.toAdd

/-- Definitional unfolding of `lagrangianHom`. -/
theorem lagrangianHom_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) (hM : M.IsSkewSymmZModTwo)
    (w : Fin k → ZMod 2) (p : Multiplicative (Fin k → ZMod 2)) :
    lagrangianHom M hM w p = lagrangianMap M w p.toAdd :=
  rfl

/-- Evaluation of `lagrangianHom` on `Multiplicative.ofAdd p`. -/
@[simp, grind =]
theorem lagrangianHom_apply (M : Matrix (Fin k) (Fin k) (ZMod 2)) (hM : M.IsSkewSymmZModTwo)
    (w p : Fin k → ZMod 2) :
    lagrangianHom M hM w (.ofAdd p) = lagrangianMap M w p :=
  rfl

end Lagrangian

end HeisenbergZModTwo

/-- At `k = 1`, `HeisenbergZModTwo 1` is canonically isomorphic to
`TauCeti.HeisenbergGroup (ZMod 2)` via `(p, q, ε) ↦ (q 0, p 0, ε)`. -/
def heisenbergZModTwoFinOneEquiv :
    HeisenbergZModTwo 1 ≃* HeisenbergGroup (ZMod 2) where
  toFun a := ⟨a.q 0, a.p 0, a.eps⟩
  invFun b := ⟨fun _ ↦ b.y, fun _ ↦ b.x, b.z⟩
  left_inv a := by
    ext i
    · fin_cases i; rfl
    · fin_cases i; rfl
    · rfl
  right_inv b := by ext <;> rfl
  map_mul' a b := by
    ext
    · simp
    · simp
    · simp [dotProduct]

@[simp, grind =]
theorem heisenbergZModTwoFinOneEquiv_apply (a : HeisenbergZModTwo 1) :
    heisenbergZModTwoFinOneEquiv a = ⟨a.q 0, a.p 0, a.eps⟩ :=
  rfl

@[simp, grind =]
theorem heisenbergZModTwoFinOneEquiv_symm_apply (b : HeisenbergGroup (ZMod 2)) :
    heisenbergZModTwoFinOneEquiv.symm b = ⟨fun _ ↦ b.y, fun _ ↦ b.x, b.z⟩ :=
  rfl

end BinaryHeisenberg

/-! ### Section 3: Schrödinger representation on `EuclideanSpace ℝ (Fin k → ZMod 2)` -/

namespace InnerProductGeometry

open AlgebraicGeometry BinaryHeisenberg
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section SchrodingerAndKerdock

section Operators

variable {k : ℕ}

/-- **Translation operator** `X_p` on `EuclideanSpace ℝ (Fin k → ZMod 2)` sending
`f ↦ (x ↦ f (x + p))`, bundled as a linear isometric equivalence. -/
def shiftOp (p : Fin k → ZMod 2) :
    EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2) where
  toFun f := WithLp.toLp 2 fun x ↦ f (x + p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := WithLp.toLp 2 fun x ↦ f (x + p)
  left_inv f := by
    ext x
    simp [add_assoc, zmod2_vec_add_self]
  right_inv f := by
    ext x
    simp [add_assoc, zmod2_vec_add_self]
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv (Equiv.addRight p) _ _ fun _ ↦ rfl

/-- Definitional unfolding of `InnerProductGeometry.shiftOp`. -/
theorem shiftOp_def (p : Fin k → ZMod 2) (f : EuclideanSpace ℝ (Fin k → ZMod 2)) :
    shiftOp p f = WithLp.toLp 2 fun x ↦ f (x + p) :=
  rfl

/-- Pointwise evaluation of `InnerProductGeometry.shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (p : Fin k → ZMod 2) (f : EuclideanSpace ℝ (Fin k → ZMod 2))
    (x : Fin k → ZMod 2) :
    shiftOp p f x = f (x + p) :=
  rfl

/-- `shiftOp p` is self-inverse (`(shiftOp p).symm = shiftOp p`). -/
@[simp]
theorem shiftOp_symm (p : Fin k → ZMod 2) : (shiftOp p).symm = shiftOp p :=
  rfl

/-- Translation by `0` is the identity isometry. -/
@[simp]
theorem shiftOp_zero : shiftOp (0 : Fin k → ZMod 2) = 1 := by
  ext f x
  simp

/-- Translating by `p'` then `p` equals translating by `p + p'`. -/
theorem shiftOp_mul (p p' : Fin k → ZMod 2) : shiftOp p * shiftOp p' = shiftOp (p + p') := by
  ext f x
  simp [add_assoc]

/-- **Modulation (phase) operator** `Z_q` on `EuclideanSpace ℝ (Fin k → ZMod 2)` sending
`f ↦ (x ↦ zmod2Sign ℝ (q ⬝ᵥ x) * f x)`, bundled as a linear isometric equivalence. -/
def phaseOp (q : Fin k → ZMod 2) :
    EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2) where
  toFun f := WithLp.toLp 2 fun x ↦ zmod2Sign ℝ (q ⬝ᵥ x) * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
  invFun f := WithLp.toLp 2 fun x ↦ zmod2Sign ℝ (q ⬝ᵥ x) * f x
  left_inv f := by
    ext x
    simp [← mul_assoc, zmod2Sign_mul_self]
  right_inv f := by
    ext x
    simp [← mul_assoc, zmod2Sign_mul_self]
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (zmod2Sign ℝ (q ⬝ᵥ x) * f x) ^ 2 = (f x) ^ 2
    rw [mul_pow, sq (zmod2Sign _ _), zmod2Sign_mul_self, one_mul]

/-- Definitional unfolding of `InnerProductGeometry.phaseOp`. -/
theorem phaseOp_def (q : Fin k → ZMod 2) (f : EuclideanSpace ℝ (Fin k → ZMod 2)) :
    phaseOp q f = WithLp.toLp 2 fun x ↦ zmod2Sign ℝ (q ⬝ᵥ x) * f x :=
  rfl

/-- Pointwise evaluation of `InnerProductGeometry.phaseOp`. -/
@[simp, grind =]
theorem phaseOp_apply (q : Fin k → ZMod 2) (f : EuclideanSpace ℝ (Fin k → ZMod 2))
    (x : Fin k → ZMod 2) :
    phaseOp q f x = zmod2Sign ℝ (q ⬝ᵥ x) * f x :=
  rfl

/-- `phaseOp q` is self-inverse (`(phaseOp q).symm = phaseOp q`). -/
@[simp]
theorem phaseOp_symm (q : Fin k → ZMod 2) : (phaseOp q).symm = phaseOp q :=
  rfl

/-- Modulation by `0` is the identity isometry. -/
@[simp]
theorem phaseOp_zero : phaseOp (0 : Fin k → ZMod 2) = 1 := by
  ext f x
  simp

/-- Modulating by `q'` then `q` equals modulating by `q + q'`. -/
theorem phaseOp_mul (q q' : Fin k → ZMod 2) : phaseOp q * phaseOp q' = phaseOp (q + q') := by
  ext f x
  simp [add_dotProduct, zmod2Sign_add, mul_assoc]

/-- Pointwise **Weyl commutation relation**:
`Z_q (X_p f) = zmod2Sign ℝ (q ⬝ᵥ p) • X_p (Z_q f)`. -/
theorem phaseOp_shiftOp_apply (q p : Fin k → ZMod 2) (f : EuclideanSpace ℝ (Fin k → ZMod 2)) :
    phaseOp q (shiftOp p f) = zmod2Sign ℝ (q ⬝ᵥ p) • shiftOp p (phaseOp q f) := by
  ext x
  simp only [phaseOp_apply, shiftOp_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← zmod2Sign_add, ← dotProduct_add, add_comm p (x + p), add_assoc,
    zmod2_vec_add_self, add_zero]

/-- Operator **Weyl commutation relation** in `Module.End ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))`:
`Z_q ∘ₗ X_p = zmod2Sign ℝ (q ⬝ᵥ p) • (X_p ∘ₗ Z_q)`. -/
theorem phaseOp_comp_shiftOp (q p : Fin k → ZMod 2) :
    (phaseOp q).toLinearMap ∘ₗ (shiftOp p).toLinearMap =
      zmod2Sign ℝ (q ⬝ᵥ p) • ((shiftOp p).toLinearMap ∘ₗ (phaseOp q).toLinearMap) := by
  ext f x
  exact congrArg (fun g : EuclideanSpace ℝ (Fin k → ZMod 2) ↦ g x) (phaseOp_shiftOp_apply q p f)

/-- `shiftOp p` is self-adjoint (symmetric) on `EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isSymmetric_shiftOp (p : Fin k → ZMod 2) : (shiftOp p).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪shiftOp p f, g⟫_ℝ = ⟪f, shiftOp p g⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, shiftOp_apply]
  exact Fintype.sum_equiv (Equiv.addRight p)
    (fun x ↦ g x * f (x + p)) (fun x ↦ g (x + p) * f x) fun x ↦ by
      change g x * f (x + p) = g ((x + p) + p) * f (x + p)
      rw [add_assoc, zmod2_vec_add_self, add_zero]

/-- `phaseOp q` is self-adjoint (symmetric) on `EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem isSymmetric_phaseOp (q : Fin k → ZMod 2) : (phaseOp q).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪phaseOp q f, g⟫_ℝ = ⟪f, phaseOp q g⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, phaseOp_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Character-sum orthogonality over `Fin k → ZMod 2`:
`∑ x, zmod2Sign ℝ (q ⬝ᵥ x)` equals `2 ^ k` if `q = 0`, and `0` otherwise. -/
theorem sum_zmod2Sign_dotProduct (q : Fin k → ZMod 2) :
    (∑ x : Fin k → ZMod 2, zmod2Sign ℝ (q ⬝ᵥ x)) = if q = 0 then (2 : ℝ) ^ k else 0 := by
  simpa only [walshSign_apply, dotProduct] using sum_walshSign (R := ℝ) k q

/-- **Trace orthogonality** for the Weyl operators `X_p ∘ Z_q`:
`LinearMap.trace ℝ _ ((shiftOp p).toLinearMap ∘ₗ (phaseOp q).toLinearMap)` equals `2 ^ k`
when `p = 0 ∧ q = 0`, and `0` otherwise. -/
theorem trace_shiftOp_comp_phaseOp (p q : Fin k → ZMod 2) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))
        ((shiftOp p).toLinearMap ∘ₗ (phaseOp q).toLinearMap) =
      if p = 0 ∧ q = 0 then (2 : ℝ) ^ k else 0 := by
  let b := EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ x : Fin k → ZMod 2,
      ⟪b x, ((shiftOp p).toLinearMap ∘ₗ (phaseOp q).toLinearMap) (b x)⟫_ℝ =
        if p = 0 then zmod2Sign ℝ (q ⬝ᵥ x) else 0 := fun x ↦ by
    change ⟪b x, shiftOp p (phaseOp q (b x))⟫_ℝ = _
    rw [EuclideanSpace.basisFun_inner, shiftOp_apply, phaseOp_apply]
    simp only [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hp : p = 0
    · subst hp
      simp
    · have hne : x + p ≠ x := fun h ↦ hp (add_eq_left.mp h)
      simp [hp, hne]
  simp_rw [hterm]
  by_cases hp : p = 0
  · simp [hp, sum_zmod2Sign_dotProduct]
  · simp [hp]

private lemma signOp_apply (ε : ZMod 2) (f : EuclideanSpace ℝ (Fin k → ZMod 2))
    (x : Fin k → ZMod 2) :
    ((if ε = 0 then
        (1 : EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2))
      else LinearIsometryEquiv.neg ℝ) f) x = zmod2Sign ℝ ε * f x := by
  rcases zmod2_eq_zero_or_one ε with rfl | rfl <;> simp

/-- **Schrödinger representation** `ρ : HeisenbergZModTwo k →* (E ≃ₗᵢ[ℝ] E)` on
`E = EuclideanSpace ℝ (Fin k → ZMod 2)`, sending `(p, q, ε)` to `(-1)^ε X_p Z_q`. -/
def schrodingerRep :
    HeisenbergZModTwo k →*
      (EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2)) where
  toFun g :=
    (if g.eps = 0 then
        (1 : EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2))
      else LinearIsometryEquiv.neg ℝ) * shiftOp g.p * phaseOp g.q
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    have hmul : ∀ (g : HeisenbergZModTwo k) (h : EuclideanSpace ℝ (Fin k → ZMod 2))
        (y : Fin k → ZMod 2),
        (((if g.eps = 0 then
            (1 : EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2))
          else LinearIsometryEquiv.neg ℝ) * shiftOp g.p * phaseOp g.q) h) y =
          zmod2Sign ℝ g.eps * (zmod2Sign ℝ (g.q ⬝ᵥ (y + g.p)) * h (y + g.p)) := by
      intro g h y
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, signOp_apply, shiftOp_apply, phaseOp_apply]
    rw [hmul (g₁ * g₂) f x]
    conv_rhs =>
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hmul g₁ _ x, hmul g₂ f (x + g₁.p)]
    simp only [HeisenbergZModTwo.mul_eps, HeisenbergZModTwo.mul_p,
      HeisenbergZModTwo.mul_q, add_dotProduct, dotProduct_add, zmod2Sign_add]
    have hadd : (x + (g₁.p + g₂.p)) = ((x + g₁.p) + g₂.p) := by rw [add_assoc]
    rw [hadd]
    have hcancel : zmod2Sign ℝ (g₁.q ⬝ᵥ g₂.p) * zmod2Sign ℝ (g₁.q ⬝ᵥ g₂.p) = 1 :=
      zmod2Sign_mul_self _
    calc
      _ = (zmod2Sign ℝ (g₁.q ⬝ᵥ g₂.p) * zmod2Sign ℝ (g₁.q ⬝ᵥ g₂.p)) *
            (zmod2Sign ℝ g₁.eps * (zmod2Sign ℝ (g₁.q ⬝ᵥ x) *
              zmod2Sign ℝ (g₁.q ⬝ᵥ g₁.p) *
              (zmod2Sign ℝ g₂.eps * (zmod2Sign ℝ (g₂.q ⬝ᵥ x) *
                zmod2Sign ℝ (g₂.q ⬝ᵥ g₁.p) * zmod2Sign ℝ (g₂.q ⬝ᵥ g₂.p) *
                f ((x + g₁.p) + g₂.p))))) := by ring
      _ = zmod2Sign ℝ g₁.eps * (zmod2Sign ℝ (g₁.q ⬝ᵥ x) *
            zmod2Sign ℝ (g₁.q ⬝ᵥ g₁.p) *
            (zmod2Sign ℝ g₂.eps * (zmod2Sign ℝ (g₂.q ⬝ᵥ x) *
              zmod2Sign ℝ (g₂.q ⬝ᵥ g₁.p) * zmod2Sign ℝ (g₂.q ⬝ᵥ g₂.p) *
              f ((x + g₁.p) + g₂.p)))) := by rw [hcancel, one_mul]
      _ = _ := by ring

/-- Definitional unfolding of `InnerProductGeometry.schrodingerRep`. -/
theorem schrodingerRep_def (g : HeisenbergZModTwo k) :
    schrodingerRep g =
      (if g.eps = 0 then
          (1 : EuclideanSpace ℝ (Fin k → ZMod 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k → ZMod 2))
        else LinearIsometryEquiv.neg ℝ) * shiftOp g.p * phaseOp g.q :=
  rfl

/-- Pointwise evaluation of `InnerProductGeometry.schrodingerRep`. -/
@[simp, grind =]
theorem schrodingerRep_apply (g : HeisenbergZModTwo k)
    (f : EuclideanSpace ℝ (Fin k → ZMod 2)) (x : Fin k → ZMod 2) :
    schrodingerRep g f x =
      zmod2Sign ℝ (g.eps + g.q ⬝ᵥ (x + g.p)) * f (x + g.p) := by
  rw [schrodingerRep_def, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, Function.comp_apply, signOp_apply, shiftOp_apply, phaseOp_apply,
    zmod2Sign_add, mul_assoc]

/-- Schrödinger representation valued in the endomorphism algebra
`Module.End ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))`. -/
def schrodingerEndHom :
    HeisenbergZModTwo k →* Module.End ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) where
  toFun g := (schrodingerRep g).toLinearMap
  map_one' := by
    rw [map_one]
    rfl
  map_mul' g₁ g₂ := by
    rw [map_mul]
    rfl

/-- Definitional unfolding of `InnerProductGeometry.schrodingerEndHom`. -/
theorem schrodingerEndHom_def (g : HeisenbergZModTwo k) :
    schrodingerEndHom g = (schrodingerRep g).toLinearMap :=
  rfl

/-- Pointwise evaluation of `InnerProductGeometry.schrodingerEndHom`. -/
@[simp, grind =]
theorem schrodingerEndHom_apply (g : HeisenbergZModTwo k)
    (f : EuclideanSpace ℝ (Fin k → ZMod 2)) :
    schrodingerEndHom g f = schrodingerRep g f :=
  rfl

/-- Expression of `schrodingerEndHom g` as a signed composition of `shiftOp` and `phaseOp`. -/
theorem schrodingerEndHom_eq_smul_comp (g : HeisenbergZModTwo k) :
    schrodingerEndHom g =
      zmod2Sign ℝ g.eps • ((shiftOp g.p).toLinearMap ∘ₗ (phaseOp g.q).toLinearMap) := by
  ext f x
  change schrodingerRep g f x = zmod2Sign ℝ g.eps * shiftOp g.p (phaseOp g.q f) x
  rw [schrodingerRep_apply, shiftOp_apply, phaseOp_apply, zmod2Sign_add, mul_assoc]

end Operators

section KerdockProjection

variable {k : ℕ}

/-- **Kerdock orthogonal projection**
`P_{M, w} = 2^(-k) • ∑ p, ρ(ψ_{M, w}(p))` in `Module.End ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))`. -/
def kerdockProj (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    Module.End ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) :=
  (2 : ℝ) ^ (-(k : ℝ)) •
    ∑ p : Fin k → ZMod 2, schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p)

/-- Definitional unfolding of `InnerProductGeometry.kerdockProj`. -/
theorem kerdockProj_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    kerdockProj M w =
      (2 : ℝ) ^ (-(k : ℝ)) •
        ∑ p : Fin k → ZMod 2, schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p) :=
  rfl

/-- Pointwise evaluation of `InnerProductGeometry.kerdockProj`. -/
@[simp, grind =]
theorem kerdockProj_apply (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2)
    (f : EuclideanSpace ℝ (Fin k → ZMod 2)) :
    kerdockProj M w f =
      (2 : ℝ) ^ (-(k : ℝ)) •
        ∑ p : Fin k → ZMod 2, schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p) f := by
  simp [kerdockProj_def]

/-- When `M` is skew-symmetric over `ZMod 2`, `kerdockProj M w` is idempotent (`P^2 = P`). -/
theorem kerdockProj_mul_kerdockProj {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (w : Fin k → ZMod 2) :
    kerdockProj M w * kerdockProj M w = kerdockProj M w := by
  rw [kerdockProj_def, smul_mul_smul_comm, Finset.sum_mul]
  have hinner (p : Fin k → ZMod 2) :
      schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p) *
          ∑ p' : Fin k → ZMod 2,
            schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p') =
        ∑ p'' : Fin k → ZMod 2,
          schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p'') := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul, ← HeisenbergZModTwo.lagrangianMap_add hM w]
    exact Fintype.sum_equiv (Equiv.addLeft p) _ _ fun _ ↦ rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hcard : ((Fintype.card (Fin k → ZMod 2) : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    simp [Fintype.card_fin, ZMod.card]
  rw [hcard, mul_assoc, Real.rpow_neg (by norm_num), Real.rpow_natCast,
    inv_mul_cancel₀ (by positivity), mul_one]

/-- When `M` is skew-symmetric over `ZMod 2`, `kerdockProj M w` is symmetric (self-adjoint). -/
theorem isSymmetric_kerdockProj {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (w : Fin k → ZMod 2) :
    (kerdockProj M w).IsSymmetric := by
  rw [kerdockProj_def]
  refine LinearMap.IsSymmetric.smul (by simp) (LinearMap.isSymmetric_sum _ fun p _ ↦ ?_)
  have hsq :
      HeisenbergZModTwo.lagrangianMap M w p *
        HeisenbergZModTwo.lagrangianMap M w p = 1 := by
    rw [← HeisenbergZModTwo.lagrangianMap_add hM w p p, zmod2_vec_add_self,
      HeisenbergZModTwo.lagrangianMap_zero]
  intro f g
  have hinv :
      schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p)
        (schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p) g) = g := by
    change (schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p) *
      schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p)) g = g
    rw [← map_mul, hsq, map_one]
    rfl
  simp only [schrodingerEndHom_apply]
  nth_rw 1 [← hinv]
  exact (schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p)).inner_map_map f _

/-- The trace of `kerdockProj M w` equals `1`. -/
theorem trace_kerdockProj (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) (kerdockProj M w) = 1 := by
  rw [kerdockProj_def, map_smul, map_sum, smul_eq_mul]
  have hterm : ∀ p : Fin k → ZMod 2,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))
          (schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p)) =
        if p = 0 then (2 : ℝ) ^ k else 0 := fun p ↦ by
    rw [schrodingerEndHom_eq_smul_comp, map_smul, smul_eq_mul, trace_shiftOp_comp_phaseOp]
    by_cases hp : p = 0
    · subst hp
      simp
    · simp [hp]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd trivial h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]

end KerdockProjection

/-! ### Section 4: Kerdock vectors and mutually unbiased orthonormal bases -/

section KerdockMUB

variable {k : ℕ}

/-- **Kerdock vector** `u_{M, w} ∈ EuclideanSpace ℝ (Fin k → ZMod 2)` with entries
`u_{M, w}(x) = 2^(-k/2) * zmod2Sign ℝ (Q_M(x) + w ⬝ᵥ x)`. -/
def kerdockVec (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    EuclideanSpace ℝ (Fin k → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    (2 : ℝ) ^ (-(k : ℝ) / 2) * zmod2Sign ℝ (M.skewQuadForm x + w ⬝ᵥ x)

/-- Definitional unfolding of `InnerProductGeometry.kerdockVec`. -/
theorem kerdockVec_def (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    kerdockVec M w =
      WithLp.toLp 2 fun x ↦
        (2 : ℝ) ^ (-(k : ℝ) / 2) * zmod2Sign ℝ (M.skewQuadForm x + w ⬝ᵥ x) :=
  rfl

/-- Pointwise coordinate evaluation of `InnerProductGeometry.kerdockVec`. -/
@[simp, grind =]
theorem kerdockVec_apply (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w x : Fin k → ZMod 2) :
    kerdockVec M w x =
      (2 : ℝ) ^ (-(k : ℝ) / 2) * zmod2Sign ℝ (M.skewQuadForm x + w ⬝ᵥ x) :=
  rfl

/-- Every Kerdock vector `kerdockVec M w` is a unit vector (`‖u_{M, w}‖ = 1`). -/
theorem norm_kerdockVec (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ZMod 2) :
    ‖kerdockVec M w‖ = 1 := by
  have hsq_norm : ‖kerdockVec M w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) = (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hterm : ∀ x : Fin k → ZMod 2, (kerdockVec M w x) ^ 2 = (2 : ℝ) ^ (-(k : ℝ)) := fun x ↦ by
      rw [kerdockVec_apply, mul_pow, sq (zmod2Sign _ _), zmod2Sign_mul_self, mul_one, sq, hsq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
  nlinarith [norm_nonneg (kerdockVec M w)]

/-- For skew-symmetric `M`, `kerdockVec M w` is a simultaneous `+1`-eigenvector of
`schrodingerRep (lagrangianMap M w p)` for all `p : Fin k → ZMod 2`. -/
theorem schrodingerRep_lagrangian_kerdockVec {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (w p : Fin k → ZMod 2) :
    schrodingerRep (HeisenbergZModTwo.lagrangianMap M w p) (kerdockVec M w) =
      kerdockVec M w := by
  ext x
  rw [schrodingerRep_apply, kerdockVec_apply, kerdockVec_apply]
  simp only [HeisenbergZModTwo.lagrangianMap_eps,
    HeisenbergZModTwo.lagrangianMap_q, HeisenbergZModTwo.lagrangianMap_p]
  rw [← mul_assoc, mul_comm (zmod2Sign ℝ _), mul_assoc, ← zmod2Sign_add]
  congr 2
  have hiso : (M *ᵥ p) ⬝ᵥ p = 0 := by
    rw [dotProduct_comm]
    exact M.dotProduct_mulVec_self_eq_zero_of_isSkewSymmZModTwo hM p
  have hxp : (M *ᵥ p) ⬝ᵥ x = x ⬝ᵥ (M *ᵥ p) := dotProduct_comm _ _
  have hqp : M.skewQuadForm (x + p) = M.skewQuadForm x + x ⬝ᵥ (M *ᵥ p) + M.skewQuadForm p :=
    M.skewQuadForm_add hM x p
  simp only [dotProduct_add, hxp, hiso, add_zero, hqp]
  have hq : M.skewQuadForm p + M.skewQuadForm p = 0 := zmod2_add_self _
  have hw : w ⬝ᵥ p + w ⬝ᵥ p = 0 := zmod2_add_self _
  have hm : x ⬝ᵥ (M *ᵥ p) + x ⬝ᵥ (M *ᵥ p) = 0 := zmod2_add_self _
  calc
    M.skewQuadForm p + w ⬝ᵥ p + x ⬝ᵥ (M *ᵥ p) +
        (M.skewQuadForm x + x ⬝ᵥ (M *ᵥ p) + M.skewQuadForm p + (w ⬝ᵥ x + w ⬝ᵥ p))
      = M.skewQuadForm x + w ⬝ᵥ x + (M.skewQuadForm p + M.skewQuadForm p) +
          (w ⬝ᵥ p + w ⬝ᵥ p) + (x ⬝ᵥ (M *ᵥ p) + x ⬝ᵥ (M *ᵥ p)) := by ring
    _ = M.skewQuadForm x + w ⬝ᵥ x := by rw [hq, hw, hm, add_zero, add_zero, add_zero]

/-- **Projection identification**: for skew-symmetric `M`, `kerdockProj M w` equals the rank-one
orthogonal projection `rankOne ℝ (kerdockVec M w) (kerdockVec M w)`. -/
theorem kerdockProj_eq_rankOne {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (w : Fin k → ZMod 2) :
    kerdockProj M w =
      (InnerProductSpace.rankOne ℝ (kerdockVec M w) (kerdockVec M w)).toLinearMap := by
  let E := EuclideanSpace ℝ (Fin k → ZMod 2)
  let P : Module.End ℝ E := kerdockProj M w
  let u : E := kerdockVec M w
  let Q : Module.End ℝ E := (InnerProductSpace.rankOne ℝ u u).toLinearMap
  have hPu : P u = u := by
    change kerdockProj M w (kerdockVec M w) = kerdockVec M w
    rw [kerdockProj_apply]
    simp_rw [schrodingerRep_lagrangian_kerdockVec hM]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hpow : (2 : ℝ) ^ (-(k : ℝ)) * ((2 ^ k : ℕ) : ℝ) = 1 := by
      push_cast
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    rw [hpow, one_smul]
  have hPQ : P * Q = Q := by
    ext x
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
    simp [P, Q, map_smul, hPu]
  have hPsymm : P.IsSymmetric := isSymmetric_kerdockProj hM w
  have hQP : Q * P = Q := by
    ext x
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
    simp only [Q, P, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    rw [← hPsymm u x, hPu]
  have hPP : P * P = P := kerdockProj_mul_kerdockProj hM w
  have hQQ : Q * Q = Q := by
    have hid := InnerProductSpace.isIdempotentElem_rankOne_self (𝕜 := ℝ) (norm_kerdockVec M w)
    exact congrArg ContinuousLinearMap.toLinearMap hid.eq
  have hRR : (P - Q) * (P - Q) = P - Q := by
    calc
      (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P - Q := by rw [hPP, hPQ, hQP, hQQ]; abel
  have hRsymm : (P - Q).IsSymmetric := hPsymm.sub (InnerProductSpace.isSymmetric_rankOne_self u)
  have hRtr : LinearMap.trace ℝ E (P - Q) = 0 := by
    rw [map_sub, trace_kerdockProj, InnerProductSpace.trace_rankOne, real_inner_self_eq_norm_sq,
      norm_kerdockVec, one_pow, sub_self]
  let b := EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b] at hRtr
  have hnorm_sq : ∀ x : Fin k → ZMod 2, ⟪b x, (P - Q) (b x)⟫_ℝ = ‖(P - Q) (b x)‖ ^ 2 := fun x ↦ by
    have hcomp : (P - Q) ((P - Q) (b x)) = (P - Q) (b x) := by
      simpa [Module.End.mul_eq_comp] using LinearMap.congr_fun hRR (b x)
    conv_lhs => rw [← hcomp, ← hRsymm (b x) ((P - Q) (b x)), real_inner_self_eq_norm_sq]
  simp_rw [hnorm_sq] at hRtr
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin k → ZMod 2)), ‖(P - Q) (b x)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hRtr
  have hsub0 : P - Q = 0 := b.toBasis.ext fun x ↦ by
    have hx := hzero x (Finset.mem_univ x)
    rw [sq_eq_zero_iff, norm_eq_zero] at hx
    simpa using hx
  exact sub_eq_zero.mp hsub0

/-- **Trace overlap identity**: `⟪u_{M, w}, u_{M', w'}⟫^2 = tr(P_{M, w} ∘ₗ P_{M', w'})` for
skew-symmetric `M, M'`. -/
theorem inner_kerdockVec_sq_eq_trace_kerdockProj
    {M M' : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (hM' : M'.IsSkewSymmZModTwo) (w w' : Fin k → ZMod 2) :
    ⟪kerdockVec M w, kerdockVec M' w'⟫_ℝ ^ 2 =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))
        (kerdockProj M w ∘ₗ kerdockProj M' w') := by
  rw [kerdockProj_eq_rankOne hM w, kerdockProj_eq_rankOne hM' w',
    ← ContinuousLinearMap.toLinearMap_comp, InnerProductSpace.rankOne_comp_rankOne,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    InnerProductSpace.trace_rankOne, real_inner_comm (kerdockVec M' w'), sq]

/-- **Kernel character-sum formula** for Kerdock overlaps:
`⟪u_{M, w}, u_{M', w'}⟫^2` equals
`2^(-k) ∑_{p ∈ ker(M + M')} zmod2Sign ℝ (Q_M(p) + Q_{M'}(p) + (w + w')·p)`. -/
theorem inner_kerdockVec_sq_eq_sum_ker
    {M M' : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (hM' : M'.IsSkewSymmZModTwo) (w w' : Fin k → ZMod 2) :
    ⟪kerdockVec M w, kerdockVec M' w'⟫_ℝ ^ 2 =
      (2 : ℝ) ^ (-(k : ℝ)) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin k → ZMod 2 ↦ (M + M') *ᵥ p = 0),
          zmod2Sign ℝ (M.skewQuadForm p + M'.skewQuadForm p + (w + w') ⬝ᵥ p) := by
  rw [inner_kerdockVec_sq_eq_trace_kerdockProj hM hM' w w', ← Module.End.mul_eq_comp]
  rw [kerdockProj_def, kerdockProj_def, smul_mul_smul_comm, map_smul, smul_eq_mul]
  have hterm : ∀ p p' : Fin k → ZMod 2,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))
          (schrodingerEndHom
            (HeisenbergZModTwo.lagrangianMap M w p *
              HeisenbergZModTwo.lagrangianMap M' w' p')) =
        if p' = p ∧ (M + M') *ᵥ p = 0 then
          (2 : ℝ) ^ k *
            zmod2Sign ℝ (M.skewQuadForm p + M'.skewQuadForm p + (w + w') ⬝ᵥ p)
        else 0 := fun p p' ↦ by
    rw [schrodingerEndHom_eq_smul_comp, map_smul, smul_eq_mul, trace_shiftOp_comp_phaseOp]
    simp only [HeisenbergZModTwo.mul_p, HeisenbergZModTwo.mul_q,
      HeisenbergZModTwo.mul_eps, HeisenbergZModTwo.lagrangianMap_p,
      HeisenbergZModTwo.lagrangianMap_q, HeisenbergZModTwo.lagrangianMap_eps]
    have hp_iff : p + p' = 0 ↔ p' = p := by rw [zmod2_vec_add_eq_zero_iff, eq_comm]
    by_cases h1 : p + p' = 0 ∧ M *ᵥ p + M' *ᵥ p' = 0
    · have hpp' : p' = p := hp_iff.mp h1.1
      subst p'
      have hker : (M + M') *ᵥ p = 0 := by
        rw [Matrix.add_mulVec]
        exact h1.2
      have hiso : (M *ᵥ p) ⬝ᵥ p = 0 := by
        rw [dotProduct_comm]
        exact M.dotProduct_mulVec_self_eq_zero_of_isSkewSymmZModTwo hM p
      simp only [h1, ↓reduceIte, hker, and_self, hiso, add_zero, add_dotProduct]
      rw [mul_comm]
      congr 2
      ring
    · have h2 : ¬ (p' = p ∧ (M + M') *ᵥ p = 0) := by
        rintro ⟨hpp', hker⟩
        subst p'
        refine h1 ⟨zmod2_vec_add_self p, ?_⟩
        rw [← Matrix.add_mulVec]
        exact hker
      simp only [h1, h2, ↓reduceIte, mul_zero]
  have htrace :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))
          ((∑ p : Fin k → ZMod 2,
              schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M w p)) *
            ∑ p' : Fin k → ZMod 2,
              schrodingerEndHom (HeisenbergZModTwo.lagrangianMap M' w' p')) =
        (2 : ℝ) ^ k *
          ∑ p ∈ Finset.univ.filter (fun p : Fin k → ZMod 2 ↦ (M + M') *ᵥ p = 0),
            zmod2Sign ℝ (M.skewQuadForm p + M'.skewQuadForm p + (w + w') ⬝ᵥ p) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← map_mul]
    rw [map_sum]
    have hinner : ∀ p : Fin k → ZMod 2,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k → ZMod 2))
            (∑ p' : Fin k → ZMod 2,
              schrodingerEndHom
                (HeisenbergZModTwo.lagrangianMap M w p *
                  HeisenbergZModTwo.lagrangianMap M' w' p')) =
          if (M + M') *ᵥ p = 0 then
            (2 : ℝ) ^ k *
              zmod2Sign ℝ (M.skewQuadForm p + M'.skewQuadForm p + (w + w') ⬝ᵥ p)
          else 0 := fun p ↦ by
      rw [map_sum]
      simp_rw [hterm]
      by_cases hker : (M + M') *ᵥ p = 0
      · simp [hker]
      · simp [hker]
    simp_rw [hinner, ← Finset.sum_filter]
  rw [htrace]
  have hcancel :
      (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [mul_assoc, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      inv_mul_cancel₀ (by positivity), mul_one]
  rw [← mul_assoc, hcancel]

/-- **Orthonormality of Kerdock vectors**: for every skew-symmetric `M : Matrix (Fin k) (Fin k)
(ZMod 2)`, the family `{kerdockVec M w}` indexed by `w : Fin k → ZMod 2` is orthonormal in
`EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem orthonormal_kerdockVec {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) :
    Orthonormal ℝ (kerdockVec M) := by
  rw [orthonormal_iff_ite]
  intro w w'
  by_cases hww' : w = w'
  · subst hww'
    simp [norm_kerdockVec]
  · simp only [hww', ↓reduceIte]
    have hsq := inner_kerdockVec_sq_eq_sum_ker hM hM w w'
    have hMM : M + M = 0 := by
      ext i j
      exact zmod2_add_self (M i j)
    have hsum_q : ∀ p : Fin k → ZMod 2,
        M.skewQuadForm p + M.skewQuadForm p + (w + w') ⬝ᵥ p = (w + w') ⬝ᵥ p := fun p ↦ by
      rw [zmod2_add_self, zero_add]
    have hne0 : w + w' ≠ 0 := fun h ↦ hww' ((zmod2_vec_add_eq_zero_iff w w').mp h)
    simp only [hMM, Matrix.zero_mulVec, Finset.filter_true, hsum_q] at hsq
    rw [sum_zmod2Sign_dotProduct] at hsq
    simp only [hne0, ↓reduceIte, mul_zero, sq_eq_zero_iff] at hsq
    exact hsq

/-- Bundled **Kerdock orthonormal basis** of `EuclideanSpace ℝ (Fin k → ZMod 2)` associated to a
skew-symmetric matrix `M : Matrix (Fin k) (Fin k) (ZMod 2)`. -/
def kerdockOrthonormalBasis {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) :
    OrthonormalBasis (Fin k → ZMod 2) ℝ (EuclideanSpace ℝ (Fin k → ZMod 2)) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_kerdockVec hM)
    finrank_euclideanSpace.symm).toOrthonormalBasis
    (by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact orthonormal_kerdockVec hM)

/-- Coordinate vectors of `kerdockOrthonormalBasis hM` coincide with `kerdockVec M`. -/
@[simp, grind =]
theorem kerdockOrthonormalBasis_apply {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (w : Fin k → ZMod 2) :
    kerdockOrthonormalBasis hM w = kerdockVec M w := by
  change (kerdockOrthonormalBasis hM).toBasis w = kerdockVec M w
  rw [kerdockOrthonormalBasis, Module.Basis.toBasis_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

/-- **Unbiasedness of Kerdock bases**: if `M, M' : Matrix (Fin k) (Fin k) (ZMod 2)` are
skew-symmetric and `M + M'` is invertible (`IsUnit (M + M')`), then `kerdockVec M` and
`kerdockVec M'` are mutually unbiased bases in `EuclideanSpace ℝ (Fin k → ZMod 2)`. -/
theorem areUnbiased_kerdockVec_of_isUnit {M M' : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M.IsSkewSymmZModTwo) (hM' : M'.IsSkewSymmZModTwo) (hunit : IsUnit (M + M')) :
    AreUnbiased (kerdockVec M) (kerdockVec M') := by
  refine ⟨by rw [finrank_euclideanSpace]; exact Fintype.card_pos, fun w w' ↦ ?_⟩
  rw [inner_kerdockVec_sq_eq_sum_ker hM hM' w w']
  obtain ⟨u, hu⟩ := hunit
  have hker : ∀ p : Fin k → ZMod 2, (M + M') *ᵥ p = 0 ↔ p = 0 := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ by subst hp; simp⟩
    have hinv := congrArg (u⁻¹.val *ᵥ ·) hp
    rw [Matrix.mulVec_mulVec, ← hu] at hinv
    simpa using hinv
  have hfilt :
      Finset.univ.filter (fun p : Fin k → ZMod 2 ↦ (M + M') *ᵥ p = 0) = {0} := by
    ext p
    simp [hker p]
  rw [hfilt, Finset.sum_singleton, Matrix.skewQuadForm_zero, Matrix.skewQuadForm_zero,
    dotProduct_zero, zero_add, zero_add, zmod2Sign_zero, mul_one]
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  push_cast
  rfl

/-- Every Kerdock family `kerdockVec M` is unbiased against the standard orthonormal basis
`EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ`. -/
theorem areUnbiased_euclideanBasis_kerdockVec (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    AreUnbiased (EuclideanSpace.basisFun (Fin k → ZMod 2) ℝ) (kerdockVec M) := by
  refine ⟨by rw [finrank_euclideanSpace]; exact Fintype.card_pos, fun x w ↦ ?_⟩
  rw [EuclideanSpace.basisFun_inner, kerdockVec_apply, mul_pow, sq (zmod2Sign _ _),
    zmod2Sign_mul_self, mul_one, sq, ← Real.rpow_add (by norm_num)]
  have hexp : -(k : ℝ) / 2 + -(k : ℝ) / 2 = -(k : ℝ) := by ring
  rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, finrank_euclideanSpace,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  rfl

/-! #### Concrete `k = 2` positive and negative witnesses -/

/-- **Positive witness** for `AreUnbiased` on `EuclideanSpace ℝ (Fin 2 → ZMod 2)`:
the Kerdock bases for `0` and `Matrix.skewSwapZModTwo` are mutually unbiased. -/
theorem areUnbiased_kerdockVec_zero_skewSwapZModTwo :
    AreUnbiased (kerdockVec (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (kerdockVec Matrix.skewSwapZModTwo) :=
  areUnbiased_kerdockVec_of_isUnit Matrix.isSkewSymmZModTwo_zero
    Matrix.isSkewSymmZModTwo_skewSwapZModTwo (by simpa using Matrix.isUnit_skewSwapZModTwo)

/-- **Negative witness** for `AreUnbiased` on `EuclideanSpace ℝ (Fin 2 → ZMod 2)`:
the Kerdock basis for `0` is not unbiased against itself. -/
theorem not_areUnbiased_kerdockVec_zero_zero :
    ¬ AreUnbiased (kerdockVec (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (kerdockVec (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro h
  have h00 := h.2 0 0
  rw [real_inner_self_eq_norm_sq, norm_kerdockVec, finrank_euclideanSpace, Fintype.card_fun,
    Fintype.card_fin, ZMod.card] at h00
  norm_num at h00

end KerdockMUB

end SchrodingerAndKerdock

end InnerProductGeometry
