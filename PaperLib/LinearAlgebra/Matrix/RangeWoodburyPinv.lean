module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

/-!
# Moore–Penrose Pseudoinverse of Range-Preserving Matrix Updates

This module establishes the Woodbury and rank-one Sherman–Morrison identities for the
Moore–Penrose pseudoinverse of an additive update `A + U * V` over a star-ordered field `R`
whenever the column space of `U` lies in the column space of `A` (`A * A.pinv * U = U`), the
row space of `V` lies in the row space of `A` (`V * A.pinv * A = V`), and the capacitance
matrix `1 + V * A.pinv * U` is invertible. It also characterizes the orthogonal range projector
`A * A.pinv` of a real symmetric matrix whose kernel consists precisely of the constant vectors,
together with concrete `2 × 2` non-vacuity and range-condition sharpness witnesses.

## Main declarations

- `Matrix.mul_pinv_add_mul_of_range_mem`: invariance of the left range projector
  `(A + U * V) * (A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv) = A * A.pinv`.
- `Matrix.pinv_add_mul_mul_of_range_mem`: invariance of the right row-space projector
  `(A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv) * (A + U * V) = A.pinv * A`.
- `Matrix.pinv_add_mul_of_range_mem`: Woodbury pseudoinverse identity
  `(A + U * V).pinv = A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv`.
- `Matrix.mul_pinv_mulVec_of_mem_range`, `Matrix.mul_pinv_mulVec_eq_self_iff_mem_range`:
  orthogonal projection onto `LinearMap.range A.mulVecLin` via `A * A.pinv`.
- `Matrix.vecMul_pinv_mul_of_mem_range`, `Matrix.vecMul_pinv_mul_eq_self_iff_mem_range`:
  orthogonal projection onto `LinearMap.range A.vecMulLinear` via `A.pinv * A`.
- `Matrix.pinv_add_vecMulVec_of_range_mem`: rank-one Sherman–Morrison pseudoinverse formula for
  `A + Matrix.vecMulVec u v`.
- `Matrix.isHermitian_mul_pinv_eq_one_sub_const_of_ker_eq_const`: explicit projector formula
  `A * A.pinv = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))` for a real symmetric
  matrix whose kernel is the constant-vector line.
- `Matrix.isHermitian_mul_pinv_mulVec_eq_self_of_sum_eq_zero`: invariance `(A * A.pinv) *ᵥ u = u`
  for zero-sum vectors under the same kernel hypothesis.
- `Matrix.range_woodbury_pinv_fin_two_witness`,
  `Matrix.range_woodbury_pinv_outside_range_sharpness`: concrete `2 × 2` witnesses demonstrating
  joint satisfiability on singular matrices and failure when the update leaves the column space.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Woodbury pseudoinverse identity for range-preserving updates -/

section Woodbury

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- **Left projector invariance under range-preserving updates.** If the columns of `U` lie in
the range of `A` (`A * A.pinv * U = U`) and the capacitance matrix `C = 1 + V * A.pinv * U` is
invertible, then right-multiplying `A + U * V` by the Woodbury candidate
`A.pinv - A.pinv * U * C⁻¹ * V * A.pinv` recovers `A * A.pinv`. -/
theorem mul_pinv_add_mul_of_range_mem {A : Matrix m n R} {U : Matrix m k R} {V : Matrix k n R}
    (hU : A * A.pinv * U = U) (hC : IsUnit (1 + V * A.pinv * U)) :
    (A + U * V) * (A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv) = A * A.pinv := by
  set C : Matrix k k R := 1 + V * A.pinv * U
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCC : C * C⁻¹ = 1 := C.mul_nonsing_inv hdet
  have hAterm :
      A * (A.pinv * U * C⁻¹ * V * A.pinv) = U * C⁻¹ * V * A.pinv := by
    calc A * (A.pinv * U * C⁻¹ * V * A.pinv)
        = (A * A.pinv * U) * C⁻¹ * V * A.pinv := by simp only [Matrix.mul_assoc]
      _ = U * C⁻¹ * V * A.pinv := by rw [hU]
  have hUVterm :
      A * (A.pinv * U * C⁻¹ * V * A.pinv) + (U * V) * (A.pinv * U * C⁻¹ * V * A.pinv) =
        (U * V) * A.pinv := by
    calc A * (A.pinv * U * C⁻¹ * V * A.pinv) + (U * V) * (A.pinv * U * C⁻¹ * V * A.pinv)
        = U * (1 * C⁻¹) * V * A.pinv + U * ((V * A.pinv * U) * C⁻¹) * V * A.pinv := by
            rw [hAterm, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = U * ((1 + V * A.pinv * U) * C⁻¹) * V * A.pinv := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      _ = U * (C * C⁻¹) * V * A.pinv := rfl
      _ = (U * V) * A.pinv := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc]
  calc (A + U * V) * (A.pinv - A.pinv * U * C⁻¹ * V * A.pinv)
      = (A * A.pinv + (U * V) * A.pinv) -
          (A * (A.pinv * U * C⁻¹ * V * A.pinv) + (U * V) * (A.pinv * U * C⁻¹ * V * A.pinv)) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
          abel
    _ = (A * A.pinv + (U * V) * A.pinv) - (U * V) * A.pinv := by rw [hUVterm]
    _ = A * A.pinv := add_sub_cancel_right (A * A.pinv) ((U * V) * A.pinv)

/-- **Right projector invariance under row-space-preserving updates.** If the rows of `V` lie
in the row space of `A` (`V * A.pinv * A = V`) and the capacitance matrix
`C = 1 + V * A.pinv * U` is invertible, then left-multiplying `A + U * V` by the Woodbury
candidate `A.pinv - A.pinv * U * C⁻¹ * V * A.pinv` recovers `A.pinv * A`. -/
theorem pinv_add_mul_mul_of_range_mem {A : Matrix m n R} {U : Matrix m k R} {V : Matrix k n R}
    (hV : V * A.pinv * A = V) (hC : IsUnit (1 + V * A.pinv * U)) :
    (A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv) * (A + U * V) = A.pinv * A := by
  set C : Matrix k k R := 1 + V * A.pinv * U
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCC : C⁻¹ * C = 1 := C.nonsing_inv_mul hdet
  have hAterm :
      (A.pinv * U * C⁻¹ * V * A.pinv) * A = A.pinv * U * C⁻¹ * V := by
    calc (A.pinv * U * C⁻¹ * V * A.pinv) * A
        = A.pinv * U * C⁻¹ * (V * A.pinv * A) := by simp only [Matrix.mul_assoc]
      _ = A.pinv * U * C⁻¹ * V := by rw [hV]
  have hUVterm :
      (A.pinv * U * C⁻¹ * V * A.pinv) * A + (A.pinv * U * C⁻¹ * V * A.pinv) * (U * V) =
        A.pinv * (U * V) := by
    calc (A.pinv * U * C⁻¹ * V * A.pinv) * A + (A.pinv * U * C⁻¹ * V * A.pinv) * (U * V)
        = A.pinv * U * (C⁻¹ * 1) * V + A.pinv * U * (C⁻¹ * (V * A.pinv * U)) * V := by
            rw [hAterm, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = A.pinv * U * (C⁻¹ * (1 + V * A.pinv * U)) * V := by
            rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul]
      _ = A.pinv * U * (C⁻¹ * C) * V := rfl
      _ = A.pinv * (U * V) := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc]
  calc (A.pinv - A.pinv * U * C⁻¹ * V * A.pinv) * (A + U * V)
      = (A.pinv * A + A.pinv * (U * V)) -
          ((A.pinv * U * C⁻¹ * V * A.pinv) * A +
            (A.pinv * U * C⁻¹ * V * A.pinv) * (U * V)) := by
          rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul]
          abel
    _ = (A.pinv * A + A.pinv * (U * V)) - A.pinv * (U * V) := by rw [hUVterm]
    _ = A.pinv * A := add_sub_cancel_right (A.pinv * A) (A.pinv * (U * V))

/-- **Woodbury formula for the Moore–Penrose pseudoinverse.** Over a star-ordered field `R`, if
`A * A.pinv * U = U`, `V * A.pinv * A = V`, and `1 + V * A.pinv * U` is invertible, then
`(A + U * V).pinv = A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv`. -/
theorem pinv_add_mul_of_range_mem {A : Matrix m n R} {U : Matrix m k R} {V : Matrix k n R}
    (hU : A * A.pinv * U = U) (hV : V * A.pinv * A = V) (hC : IsUnit (1 + V * A.pinv * U)) :
    (A + U * V).pinv = A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv := by
  set G : Matrix n m R := A.pinv - A.pinv * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv
  have hAG : (A + U * V) * G = A * A.pinv := mul_pinv_add_mul_of_range_mem hU hC
  have hGA : G * (A + U * V) = A.pinv * A := pinv_add_mul_mul_of_range_mem hV hC
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (A + U * V) * G * (A + U * V)
        = (A * A.pinv) * (A + U * V) := by rw [hAG]
      _ = A * A.pinv * A + (A * A.pinv * U) * V := by
          rw [Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = A + U * V := by rw [mul_pinv_mul_self, hU]
  · calc G * (A + U * V) * G
        = (A.pinv * A) * G := by rw [hGA]
      _ = A.pinv * A * A.pinv -
            (A.pinv * A * A.pinv) * U * (1 + V * A.pinv * U)⁻¹ * V * A.pinv := by
          dsimp only [G]
          rw [Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
      _ = G := by rw [pinv_mul_self_mul_pinv]
  · rw [hAG]
    exact isHermitian_mul_pinv A
  · rw [hGA]
    exact isHermitian_pinv_mul A

end Woodbury

/-! ### Range and row-space projector characterizations -/

section RangeProjector

variable {m n : Type*} [Fintype m] [Fintype n]
variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- The left Moore–Penrose projector `A * A.pinv` fixes every vector in the column space
`LinearMap.range A.mulVecLin`. -/
theorem mul_pinv_mulVec_of_mem_range (A : Matrix m n R) {y : m → R}
    (hy : y ∈ LinearMap.range A.mulVecLin) :
    (A * A.pinv) *ᵥ y = y := by
  rcases hy with ⟨x, rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]

/-- A vector `y : m → R` lies in the column space `LinearMap.range A.mulVecLin` if and only if
`(A * A.pinv) *ᵥ y = y`. -/
theorem mul_pinv_mulVec_eq_self_iff_mem_range (A : Matrix m n R) (y : m → R) :
    (A * A.pinv) *ᵥ y = y ↔ y ∈ LinearMap.range A.mulVecLin := by
  refine ⟨fun hy ↦ ⟨A.pinv *ᵥ y, ?_⟩, mul_pinv_mulVec_of_mem_range A⟩
  rwa [mulVecLin_apply, mulVec_mulVec]

/-- The right Moore–Penrose projector `A.pinv * A` fixes every covector in the row space
`LinearMap.range A.vecMulLinear`. -/
theorem vecMul_pinv_mul_of_mem_range (A : Matrix m n R) {v : n → R}
    (hv : v ∈ LinearMap.range A.vecMulLinear) :
    v ᵥ* (A.pinv * A) = v := by
  rcases hv with ⟨w, rfl⟩
  rw [vecMulLinear_apply, vecMul_vecMul, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- A covector `v : n → R` lies in the row space `LinearMap.range A.vecMulLinear` if and only if
`v ᵥ* (A.pinv * A) = v`. -/
theorem vecMul_pinv_mul_eq_self_iff_mem_range (A : Matrix m n R) (v : n → R) :
    v ᵥ* (A.pinv * A) = v ↔ v ∈ LinearMap.range A.vecMulLinear := by
  refine ⟨fun hv ↦ ⟨v ᵥ* A.pinv, ?_⟩, vecMul_pinv_mul_of_mem_range A⟩
  rwa [vecMulLinear_apply, vecMul_vecMul]

end RangeProjector

/-! ### Rank-one Sherman–Morrison formula for the Moore–Penrose pseudoinverse -/

section ShermanMorrison

variable {m n : Type*} [Fintype m] [Fintype n]
variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- **Rank-one Sherman–Morrison formula for the Moore–Penrose pseudoinverse.** Over a
star-ordered field `R`, if `(A * A.pinv) *ᵥ u = u`, `v ᵥ* (A.pinv * A) = v`, and
`1 + v ⬝ᵥ (A.pinv *ᵥ u) ≠ 0`, then `(A + Matrix.vecMulVec u v).pinv` equals
`A.pinv - (1 + v ⬝ᵥ (A.pinv *ᵥ u))⁻¹ • Matrix.vecMulVec (A.pinv *ᵥ u) (v ᵥ* A.pinv)`. -/
theorem pinv_add_vecMulVec_of_range_mem {A : Matrix m n R} {u : m → R} {v : n → R}
    (hu : (A * A.pinv) *ᵥ u = u) (hv : v ᵥ* (A.pinv * A) = v)
    (hd : 1 + v ⬝ᵥ (A.pinv *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u v).pinv =
      A.pinv - (1 + v ⬝ᵥ (A.pinv *ᵥ u))⁻¹ •
        Matrix.vecMulVec (A.pinv *ᵥ u) (v ᵥ* A.pinv) := by
  let U : Matrix m Unit R := Matrix.of fun i _ ↦ u i
  let V : Matrix Unit n R := Matrix.of fun _ j ↦ v j
  have hUV : U * V = Matrix.vecMulVec u v := by
    ext i j
    simp [U, V, Matrix.mul_apply, Matrix.vecMulVec]
  have hU : A * A.pinv * U = U := by
    ext i _
    simpa [U, Matrix.mul_apply, mulVec, dotProduct] using congrFun hu i
  have hV : V * A.pinv * A = V := by
    rw [Matrix.mul_assoc]
    ext _ j
    simpa [V, Matrix.mul_apply, vecMul, dotProduct] using congrFun hv j
  let d : R := 1 + v ⬝ᵥ (A.pinv *ᵥ u)
  have hVAU : (V * A.pinv * U) () () = v ⬝ᵥ (A.pinv *ᵥ u) := by
    rw [Matrix.mul_assoc]
    simp [U, V, Matrix.mul_apply, mulVec, dotProduct]
  set C : Matrix Unit Unit R := 1 + V * A.pinv * U
  have hC00 : C () () = d := by
    simp only [C]
    rw [Matrix.add_apply, Matrix.one_apply_eq, hVAU]
  have hCinv : C * Matrix.of (fun _ _ : Unit ↦ d⁻¹) = 1 := by
    ext a b
    cases a
    cases b
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq, hC00]
    exact mul_inv_cancel₀ hd
  have hC : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet1 : C.det * (Matrix.of (fun _ _ : Unit ↦ d⁻¹)).det = 1 := by
      rw [← Matrix.det_mul, hCinv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet1⟩
  have hCinv_eq : C⁻¹ = Matrix.of (fun _ _ : Unit ↦ d⁻¹) := by
    have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
    calc C⁻¹
        = C⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = C⁻¹ * (C * Matrix.of (fun _ _ : Unit ↦ d⁻¹)) := by rw [hCinv]
      _ = (C⁻¹ * C) * Matrix.of (fun _ _ : Unit ↦ d⁻¹) := by rw [Matrix.mul_assoc]
      _ = Matrix.of (fun _ _ : Unit ↦ d⁻¹) := by rw [C.nonsing_inv_mul hdet, Matrix.one_mul]
  have hmain := pinv_add_mul_of_range_mem hU hV hC
  change (A + U * V).pinv = A.pinv - A.pinv * U * C⁻¹ * V * A.pinv at hmain
  rw [hUV, hCinv_eq] at hmain
  rw [hmain]
  congr 1
  ext i j
  simp only [d, U, V, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, mulVec, vecMul, dotProduct, Fintype.sum_unique, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end ShermanMorrison

/-! ### Orthogonal range projector of real symmetric matrices with constant kernel -/

section ConstantKernelProjector

private noncomputable def sumLinearMap (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' c x := by simp [Finset.mul_sum]

private lemma range_mulVecLin_eq_ker_sumLinearMap {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hker : ∀ x : V → ℝ, A *ᵥ x = 0 ↔ ∀ i j, x i = x j) :
    LinearMap.range A.mulVecLin = LinearMap.ker (sumLinearMap V) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker (sumLinearMap V) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, sumLinearMap, LinearMap.coe_mk, AddHom.coe_mk, mulVecLin_apply]
    have h1 : A *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := (hker _).mpr fun _ _ ↦ rfl
    calc ∑ i, (A *ᵥ x) i
        = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ x) := by simp [dotProduct]
      _ = ((fun _ : V ↦ (1 : ℝ)) ᵥ* A) ⬝ᵥ x :=
            dotProduct_mulVec (fun _ : V ↦ (1 : ℝ)) A x
      _ = (Aᵀ *ᵥ (fun _ : V ↦ (1 : ℝ))) ⬝ᵥ x := by rw [mulVec_transpose]
      _ = (A *ᵥ (fun _ : V ↦ (1 : ℝ))) ⬝ᵥ x := by rw [hAT]
      _ = 0 := by rw [h1, zero_dotProduct]
  have hker_eq : LinearMap.ker A.mulVecLin = Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
    ext x
    rw [LinearMap.mem_ker, mulVecLin_apply, hker, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x v₀, funext fun i ↦ by simp [hx v₀ i]⟩, ?_⟩
    rintro ⟨c, rfl⟩ i j
    rfl
  have hone_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h v₀)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hone_ne]
  have hsum_surj : LinearMap.range (sumLinearMap V) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨Pi.single v₀ r, ?_⟩
    simp [sumLinearMap]
  have hfin_sum : Module.finrank ℝ (LinearMap.ker (sumLinearMap V)) + 1 = Fintype.card V := by
    have h := (sumLinearMap V).finrank_range_add_finrank_ker
    rw [hsum_surj, finrank_top, Module.finrank_self, Module.finrank_pi, add_comm] at h
    exact h
  have hfin_range : Module.finrank ℝ (LinearMap.range A.mulVecLin) + 1 = Fintype.card V := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [hfin_ker, Module.finrank_pi] at h
    exact h
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- **Range projector of a real symmetric matrix with constant kernel.** If `A : Matrix V V ℝ` is
Hermitian and `A *ᵥ x = 0` holds if and only if `x` is constant across `V`, then its orthogonal
range projector is `A * A.pinv = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))`. -/
theorem isHermitian_mul_pinv_eq_one_sub_const_of_ker_eq_const
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hker : ∀ x : V → ℝ, A *ᵥ x = 0 ↔ ∀ i j, x i = x j) :
    A * A.pinv = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAP : A * A.pinv = A.pinvᴴ * A := by
    calc A * A.pinv
        = (A * A.pinv)ᴴ := (isHermitian_mul_pinv A).eq.symm
      _ = A.pinvᴴ * Aᴴ := conjTranspose_mul A A.pinv
      _ = A.pinvᴴ * A := by rw [hA.eq]
  have hrange := range_mulVecLin_eq_ker_sumLinearMap hA hker
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
  simp only [Matrix.toLin'_apply]
  let c : ℝ := n⁻¹ * ∑ i, x i
  let e : V → ℝ := fun _ ↦ c
  let y : V → ℝ := x - e
  have hy_sum : ∑ i, y i = 0 := by
    have hsum_e : ∑ _i : V, c = n * c := by
      simp [Finset.sum_const, nsmul_eq_mul, n]
    simp only [y, e, Pi.sub_apply, Finset.sum_sub_distrib, hsum_e, c]
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]
  have hy_mem : y ∈ LinearMap.range A.mulVecLin := by
    rw [hrange, LinearMap.mem_ker]
    exact hy_sum
  have hAe : A *ᵥ e = 0 := (hker e).mpr fun _ _ ↦ rfl
  have hAPe : (A * A.pinv) *ᵥ e = 0 := by
    rw [hAP, ← mulVec_mulVec, hAe, mulVec_zero]
  have hAPy : (A * A.pinv) *ᵥ y = y := mul_pinv_mulVec_of_mem_range A hy_mem
  have hxy : x = y + e := (sub_add_cancel x e).symm
  have hAPx : (A * A.pinv) *ᵥ x = y := by
    rw [hxy, mulVec_add, hAPy, hAPe, add_zero]
  rw [hAPx]
  ext i
  have h1 : (∑ j : V, (if i = j then (1 : ℝ) else 0) * x j) = x i := by
    simp [ite_mul, one_mul, zero_mul]
  have h2 :
      (∑ j : V, (Fintype.card V : ℝ)⁻¹ * 1 * x j) = (Fintype.card V : ℝ)⁻¹ * ∑ j : V, x j := by
    simp [mul_one, Finset.mul_sum]
  simp only [y, e, c, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2]
  rfl

/-- For a real symmetric matrix `A : Matrix V V ℝ` whose kernel consists precisely of the
constant vectors, every zero-sum vector `u : V → ℝ` satisfies `(A * A.pinv) *ᵥ u = u`. -/
theorem isHermitian_mul_pinv_mulVec_eq_self_of_sum_eq_zero
    {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hker : ∀ x : V → ℝ, A *ᵥ x = 0 ↔ ∀ i j, x i = x j)
    {u : V → ℝ} (hu : ∑ i, u i = 0) :
    (A * A.pinv) *ᵥ u = u := by
  classical
  rw [isHermitian_mul_pinv_eq_one_sub_const_of_ker_eq_const hA hker, sub_mulVec, one_mulVec,
    smul_mulVec]
  ext i
  simp [mulVec, dotProduct, hu]

end ConstantKernelProjector

/-! ### Concrete `2 × 2` non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def finTwoLaplacian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 1]]

private lemma finTwoLaplacian_pinv :
    finTwoLaplacian.pinv = Matrix.of ![![(1 : ℝ) / 4, -1 / 4], ![-1 / 4, 1 / 4]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finTwoLaplacian, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finTwoLaplacian, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [finTwoLaplacian, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [finTwoLaplacian, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Non-vacuity witness on a singular `2 × 2` matrix.** For the singular rank-`1` matrix
`A = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]` and the rank-`1` update `u = v = ![1, -1]` in the
range of `A`, the hypotheses of `Matrix.pinv_add_vecMulVec_of_range_mem` hold jointly and
`(A + Matrix.vecMulVec u v).pinv` matches the Sherman–Morrison formula
`Matrix.of ![![1 / 8, -1 / 8], ![-1 / 8, 1 / 8]]`. -/
theorem range_woodbury_pinv_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let u : Fin 2 → ℝ := ![1, -1]
    (A * A.pinv) *ᵥ u = u ∧
      u ᵥ* (A.pinv * A) = u ∧
      1 + u ⬝ᵥ (A.pinv *ᵥ u) ≠ 0 ∧
      (A + Matrix.vecMulVec u u).pinv =
        A.pinv - (1 + u ⬝ᵥ (A.pinv *ᵥ u))⁻¹ •
          Matrix.vecMulVec (A.pinv *ᵥ u) (u ᵥ* A.pinv) ∧
      (A + Matrix.vecMulVec u u).pinv =
        Matrix.of ![![(1 : ℝ) / 8, -1 / 8], ![-1 / 8, 1 / 8]] := by
  intro A u
  have hA : A = finTwoLaplacian := rfl
  have hu : (A * A.pinv) *ᵥ u = u := by
    rw [hA, finTwoLaplacian_pinv]
    ext i
    fin_cases i <;>
      simp [finTwoLaplacian, u, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hv : u ᵥ* (A.pinv * A) = u := by
    rw [hA, finTwoLaplacian_pinv]
    ext j
    fin_cases j <;>
      simp [finTwoLaplacian, u, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hd : 1 + u ⬝ᵥ (A.pinv *ᵥ u) ≠ 0 := by
    rw [hA, finTwoLaplacian_pinv]
    simp [u, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hwood := pinv_add_vecMulVec_of_range_mem hu hv hd
  refine ⟨hu, hv, hd, hwood, ?_⟩
  rw [hwood, hA, finTwoLaplacian_pinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, Matrix.vecMulVec, mulVec, vecMul, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- **Sharpness witness for the range hypothesis.** For `A = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]`
and `u = ![1, 0]` outside the column space of `A`, `1 + u ⬝ᵥ (A.pinv *ᵥ u) ≠ 0` holds, yet
`(A * A.pinv) *ᵥ u ≠ u` and the rank-`1` Sherman–Morrison formula fails for
`(A + Matrix.vecMulVec u u).pinv`. -/
theorem range_woodbury_pinv_outside_range_sharpness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let u : Fin 2 → ℝ := ![1, 0]
    (A * A.pinv) *ᵥ u ≠ u ∧
      1 + u ⬝ᵥ (A.pinv *ᵥ u) ≠ 0 ∧
      (A + Matrix.vecMulVec u u).pinv ≠
        A.pinv - (1 + u ⬝ᵥ (A.pinv *ᵥ u))⁻¹ •
          Matrix.vecMulVec (A.pinv *ᵥ u) (u ᵥ* A.pinv) := by
  intro A u
  have hA : A = finTwoLaplacian := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [hA, finTwoLaplacian_pinv] at h
    have h0 := congrFun h 0
    simp [finTwoLaplacian, u, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  · rw [hA, finTwoLaplacian_pinv]
    simp [u, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · intro h
    let B : Matrix (Fin 2) (Fin 2) ℝ := A + Matrix.vecMulVec u u
    let G : Matrix (Fin 2) (Fin 2) ℝ :=
      A.pinv - (1 + u ⬝ᵥ (A.pinv *ᵥ u))⁻¹ • Matrix.vecMulVec (A.pinv *ᵥ u) (u ᵥ* A.pinv)
    have hBGB : B * G * B = B := by
      have hp : B.pinv = G := h
      rw [← hp]
      exact mul_pinv_mul_self B
    have h00 : (B * G * B) 0 0 = B 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hBGB
    have hG_eq : G = Matrix.of ![![(1 : ℝ) / 5, -1 / 5], ![-1 / 5, 1 / 5]] := by
      dsimp only [G]
      rw [hA, finTwoLaplacian_pinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [u, Matrix.vecMulVec, mulVec, vecMul, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    have hB_eq : B = Matrix.of ![![(2 : ℝ), -1], ![-1, 1]] := by
      dsimp only [B]
      rw [hA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [finTwoLaplacian, u, Matrix.vecMulVec]
      norm_num
    rw [hB_eq, hG_eq] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00
    norm_num at h00

end Witnesses

end Matrix
