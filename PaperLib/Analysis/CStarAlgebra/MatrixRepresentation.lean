module

public import PaperLib.Analysis.CStarAlgebra.RepresentationDecomposition
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Representations of Matrix $C^*$-Algebras

This module develops the representation theory of matrix $C^*$-algebras $M_k(A)$ over a unital
complex $C^*$-algebra $A$ on complex Hilbert spaces: rectangular matrix actions $\pi_{(\ell,k)}$,
matrix amplification representations $\pi_{(k)}$, diagonal operator amplifications, the commutant
characterization of $\pi_{(k)}$, the classification of all representations and subrepresentations
of $M_k(A)$, compatibility with $\ell^2$-inflations, preservation and reflection of equivalence,
containment, disjointness, and quasi-equivalence, and the left-multiplication representation of
$M_k(A)$.

## Main declarations

* `StarAlgHom.matrixApply`: the bounded rectangular matrix action
  $\pi_{(\ell,k)} : M_{\ell \times k}(A) \to \mathcal{B}(H^{\oplus_2 k}, H^{\oplus_2 \ell})$.
* `StarAlgHom.matrixRep`: the matrix amplification $\ast$-representation
  $\pi_{(k)} : M_k(A) \to \mathcal{B}(H^{\oplus_2 k})$, together with `RepEquiv.matrixRep` and
  `RepContained.matrixRep`.
* `StarAlgHom.finDiagOp`, `StarAlgHom.mem_commutant_matrixRep_iff`: the diagonal operator
  amplification $T \mapsto T^{\oplus k}$ and the commutant identification
  $\pi_{(k)}(M_k(A))' = \{ T^{\oplus k} : T \in \pi(A)' \}$ for $k > 0$.
* `StarAlgHom.exists_repEquiv_matrixRep`, `StarAlgHom.exists_repEquiv_matrixRep_of_subrep`,
  `StarAlgHom.inflation_matrixRep_repEquiv_matrixRep_inflation`: every representation (and every
  subrepresentation of $\pi_{(k)}$) of $M_k(A)$ for $k > 0$ is unitarily equivalent to a matrix
  amplification, and matrix amplification commutes with arbitrary $\ell^2$-inflations.
* `StarAlgHom.repEquiv_matrixRep_iff`, `StarAlgHom.repContained_matrixRep_iff`,
  `StarAlgHom.repDisjoint_matrixRep_iff`, `StarAlgHom.quasiEquiv_matrixRep_iff`: matrix
  amplification preserves and reflects unitary equivalence, containment, disjointness, and
  quasi-equivalence for $k > 0$.
* `StarAlgHom.matrixMultRep`, `StarAlgHom.matrixMultRep_quasiEquiv_matrixRep`,
  `StarAlgHom.exists_matrixRep_commutant_nontrivial`: the left-multiplication matrix
  representation, its quasi-equivalence to $\pi_{(k)}$, and a nontrivial commutant witness.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace Matrix

namespace StarAlgHom

/-! ### 1. Rectangular Matrix Action -/

section MatrixApply

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- The bounded rectangular matrix action $\pi_{(\ell,k)}(a) : H^{\oplus_2 k} \to H^{\oplus_2 \ell}$
associated to a $\ast$-representation $\pi : A \to \mathcal{B}(H)$ and a matrix
$a \in M_{\ell \times k}(A)$, defined coordinatewise by
$(\pi_{(\ell,k)}(a) x)_i = \sum_{j=0}^{k-1} \pi(a_{ij}) x_j$. -/
noncomputable def matrixApply {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin ℓ) (Fin k) A) :
    PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin ℓ ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin k, π (a i j) (x j))
      map_add' := fun x y ↦ by
        ext i
        simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i
        simp [Finset.smul_sum] }
    (∑ i : Fin ℓ, ∑ j : Fin k, ‖π (a i j)‖) fun x ↦ by
      change ‖WithLp.toLp 2 (fun i : Fin ℓ ↦ ∑ j : Fin k, π (a i j) (x j))‖ ≤
        (∑ i : Fin ℓ, ∑ j : Fin k, ‖π (a i j)‖) * ‖x‖
      have hC0 : 0 ≤ ∑ i : Fin ℓ, ∑ j : Fin k, ‖π (a i j)‖ :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      have hsq : ‖WithLp.toLp 2 (fun i : Fin ℓ ↦ ∑ j : Fin k, π (a i j) (x j))‖ ^ 2 ≤
          ((∑ i : Fin ℓ, ∑ j : Fin k, ‖π (a i j)‖) * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hrow : ∀ i : Fin ℓ,
            ‖∑ j : Fin k, π (a i j) (x j)‖ ≤ (∑ j : Fin k, ‖π (a i j)‖) * ‖x‖ := fun i ↦ by
          calc ‖∑ j : Fin k, π (a i j) (x j)‖
              ≤ ∑ j : Fin k, ‖π (a i j) (x j)‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin k, ‖π (a i j)‖ * ‖x j‖ :=
                Finset.sum_le_sum fun j _ ↦ (π (a i j)).le_opNorm (x j)
            _ ≤ ∑ j : Fin k, ‖π (a i j)‖ * ‖x‖ :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
            _ = (∑ j : Fin k, ‖π (a i j)‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        calc ∑ i : Fin ℓ, ‖∑ j : Fin k, π (a i j) (x j)‖ ^ 2
            ≤ ∑ i : Fin ℓ, ((∑ j : Fin k, ‖π (a i j)‖) * ‖x‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 := hrow i
              nlinarith [norm_nonneg (∑ j : Fin k, π (a i j) (x j))]
          _ ≤ (∑ i : Fin ℓ, (∑ j : Fin k, ‖π (a i j)‖) * ‖x‖) ^ 2 :=
              sum_sq_le_sq_sum_nonneg Finset.univ fun i _ ↦
                mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (norm_nonneg x)
          _ = ((∑ i : Fin ℓ, ∑ j : Fin k, ‖π (a i j)‖) * ‖x‖) ^ 2 := by
              rw [Finset.sum_mul]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin ℓ ↦ ∑ j : Fin k, π (a i j) (x j))),
        mul_nonneg hC0 (norm_nonneg x)]

/-- Definitional unfolding of `StarAlgHom.matrixApply`. -/
theorem matrixApply_def {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin ℓ) (Fin k) A) (x : PiLp 2 (fun _ : Fin k ↦ H)) :
    π.matrixApply a x = WithLp.toLp 2 (fun i ↦ ∑ j : Fin k, π (a i j) (x j)) := by rfl

/-- Coordinatewise evaluation of `StarAlgHom.matrixApply`. -/
@[simp, grind =] theorem matrixApply_apply {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin ℓ) (Fin k) A) (x : PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin ℓ) :
    (π.matrixApply a x) i = ∑ j : Fin k, π (a i j) (x j) := by rfl

/-- `StarAlgHom.matrixApply` maps the zero matrix to the zero operator. -/
@[simp] theorem matrixApply_zero {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    π.matrixApply (0 : Matrix (Fin ℓ) (Fin k) A) = 0 := by
  ext x i
  simp

/-- `StarAlgHom.matrixApply` is additive in the matrix argument. -/
@[simp] theorem matrixApply_add {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a b : Matrix (Fin ℓ) (Fin k) A) :
    π.matrixApply (a + b) = π.matrixApply a + π.matrixApply b := by
  ext x i
  simp [Finset.sum_add_distrib]

/-- `StarAlgHom.matrixApply` is $\mathbb{C}$-linear with respect to scalar multiplication. -/
@[simp] theorem matrixApply_smul {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (c : ℂ) (a : Matrix (Fin ℓ) (Fin k) A) :
    π.matrixApply (c • a) = c • π.matrixApply a := by
  ext x i
  simp [Finset.smul_sum]

/-- `StarAlgHom.matrixApply` sends the identity matrix to the identity operator. -/
@[simp] theorem matrixApply_one {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    π.matrixApply (1 : Matrix (Fin k) (Fin k) A) = 1 := by
  ext x i
  have hterm : ∀ j : Fin k, π ((1 : Matrix (Fin k) (Fin k) A) i j) (x j) =
      if i = j then x j else 0 := fun j ↦ by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  simp [hterm]

/-- `StarAlgHom.matrixApply` sends matrix multiplication to operator composition. -/
theorem matrixApply_mul {m ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin m) (Fin ℓ) A) (b : Matrix (Fin ℓ) (Fin k) A) :
    π.matrixApply (a * b) = (π.matrixApply a).comp (π.matrixApply b) := by
  ext x i
  simp only [matrixApply_apply, Matrix.mul_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_mul, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ rfl

/-- The Hilbert space adjoint of `π.matrixApply a` is `π.matrixApply aᴴ`. -/
theorem matrixApply_adjoint {ℓ k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin ℓ) (Fin k) A) :
    (π.matrixApply a).adjoint = π.matrixApply aᴴ := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp only [matrixApply_apply, Matrix.conjTranspose_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : (π (a i j)).adjoint = π (star (a i j)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  rw [← hstar, ContinuousLinearMap.adjoint_inner_left]

end MatrixApply

/-! ### 2. Matrix Amplification Representation -/

section MatrixRepDef

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The matrix amplification $\ast$-representation
$\pi_{(k)} : M_k(A) \to \mathcal{B}(H^{\oplus_2 k})$ of a $\ast$-representation
$\pi : A \to \mathcal{B}(H)$. -/
noncomputable def matrixRep (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H)) where
  toFun a := π.matrixApply (CStarMatrix.ofMatrix.symm a)
  map_one' := by
    change π.matrixApply (1 : Matrix (Fin k) (Fin k) A) = 1
    exact π.matrixApply_one
  map_mul' a b := by
    rw [CStarMatrix.ofMatrix_symm_mul]
    exact π.matrixApply_mul (CStarMatrix.ofMatrix.symm a) (CStarMatrix.ofMatrix.symm b)
  map_zero' := by
    change π.matrixApply (0 : Matrix (Fin k) (Fin k) A) = 0
    exact π.matrixApply_zero
  map_add' a b := by
    change π.matrixApply (CStarMatrix.ofMatrix.symm a + CStarMatrix.ofMatrix.symm b) = _
    exact π.matrixApply_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change π.matrixApply (c • (1 : Matrix (Fin k) (Fin k) A)) = c • 1
    rw [π.matrixApply_smul, π.matrixApply_one]
  map_star' a := by
    rw [CStarMatrix.ofMatrix_symm_star, ContinuousLinearMap.star_eq_adjoint,
      ← π.matrixApply_adjoint]

/-- Definitional unfolding of `StarAlgHom.matrixRep`. -/
theorem matrixRep_def (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : CStarMatrix (Fin k) (Fin k) A) :
    π.matrixRep k a = π.matrixApply (CStarMatrix.ofMatrix.symm a) := by rfl

/-- Coordinatewise action of `StarAlgHom.matrixRep`. -/
@[simp, grind =] theorem matrixRep_apply (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : CStarMatrix (Fin k) (Fin k) A) (x : PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin k) :
    (π.matrixRep k a x) i = ∑ j : Fin k, π (a i j) (x j) := by rfl

/-- Evaluation of `StarAlgHom.matrixRep` on `CStarMatrix.ofMatrix a`. -/
@[simp] theorem matrixRep_ofMatrix (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin k) (Fin k) A) :
    π.matrixRep k (CStarMatrix.ofMatrix a) = π.matrixApply a := by
  rw [matrixRep_def, Equiv.symm_apply_apply]

end MatrixRepDef

section MatrixRepFunctorial

variable {A H₁ H₂ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unitary equivalence of representations is preserved by matrix amplification. -/
theorem RepEquiv.matrixRep (k : ℕ) {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : RepEquiv π₁ π₂) :
    RepEquiv (π₁.matrixRep k) (π₂.matrixRep k) := by
  obtain ⟨U, hU⟩ := repEquiv_iff.mp h
  let Φ : PiLp 2 (fun _ : Fin k ↦ H₁) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin k ↦ H₂) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ U (x i))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ U.symm (y i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 (fun i : Fin k ↦ U (x i))‖ = ‖x‖
        have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦ U (x i))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [U.norm_map]
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦ U (x i))), norm_nonneg x] }
  refine repEquiv_iff.mpr ⟨Φ, fun a x ↦ ?_⟩
  ext i
  change U ((π₁.matrixRep k a x) i) = (π₂.matrixRep k a (Φ x)) i
  simp only [matrixRep_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hU (a i j) (x j)

/-- Subrepresentation containment is preserved by matrix amplification. -/
theorem RepContained.matrixRep (k : ℕ) {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : RepContained π₁ π₂) :
    RepContained (π₁.matrixRep k) (π₂.matrixRep k) := by
  obtain ⟨V, hV⟩ := repContained_iff_exists_linearIsometry.mp h
  let Ψ : PiLp 2 (fun _ : Fin k ↦ H₁) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin k ↦ H₂) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ V (x i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 (fun i : Fin k ↦ V (x i))‖ = ‖x‖
        have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦ V (x i))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [V.norm_map]
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦ V (x i))), norm_nonneg x] }
  refine repContained_iff_exists_linearIsometry.mpr ⟨Ψ, fun a x ↦ ?_⟩
  ext i
  change V ((π₁.matrixRep k a x) i) = (π₂.matrixRep k a (Ψ x)) i
  simp only [matrixRep_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hV (a i j) (x j)

end MatrixRepFunctorial

/-! ### 3. Diagonal Operator Amplification and Commutant of `matrixRep` -/

section FinDiagOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The diagonal amplification $T^{\oplus k} \in \mathcal{B}(H^{\oplus_2 k})$ of a bounded
operator $T \in \mathcal{B}(H)$, acting coordinatewise by $(T^{\oplus k} x)_i = T(x_i)$. -/
noncomputable def finDiagOp (k : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ T (x i))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    ‖T‖ fun x ↦ by
      change ‖WithLp.toLp 2 (fun i : Fin k ↦ T (x i))‖ ≤ ‖T‖ * ‖x‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦ T (x i))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : ‖T (x i)‖ ≤ ‖T‖ * ‖x i‖ := T.le_opNorm (x i)
        nlinarith [norm_nonneg (T (x i)), norm_nonneg T, norm_nonneg (x i)]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦ T (x i))),
        mul_nonneg (norm_nonneg T) (norm_nonneg x)]

/-- Definitional unfolding of `StarAlgHom.finDiagOp`. -/
theorem finDiagOp_def (k : ℕ) (T : H →L[ℂ] H) (x : PiLp 2 (fun _ : Fin k ↦ H)) :
    finDiagOp k T x = WithLp.toLp 2 (fun i ↦ T (x i)) := by rfl

/-- Coordinatewise action of `StarAlgHom.finDiagOp`. -/
@[simp, grind =] theorem finDiagOp_apply (k : ℕ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin k) :
    (finDiagOp k T x) i = T (x i) := by rfl

/-- `StarAlgHom.finDiagOp` sends `0` to `0`. -/
@[simp] theorem finDiagOp_zero (k : ℕ) :
    finDiagOp (H := H) k 0 = 0 := by
  ext x i; simp

/-- `StarAlgHom.finDiagOp` sends `1` to `1`. -/
@[simp] theorem finDiagOp_one (k : ℕ) :
    finDiagOp (H := H) k 1 = 1 := by
  ext x i; simp

/-- `StarAlgHom.finDiagOp` preserves addition. -/
@[simp] theorem finDiagOp_add (k : ℕ) (S T : H →L[ℂ] H) :
    finDiagOp k (S + T) = finDiagOp k S + finDiagOp k T := by
  ext x i; simp

/-- `StarAlgHom.finDiagOp` preserves scalar multiplication. -/
@[simp] theorem finDiagOp_smul (k : ℕ) (c : ℂ) (T : H →L[ℂ] H) :
    finDiagOp k (c • T) = c • finDiagOp k T := by
  ext x i; simp

/-- `StarAlgHom.finDiagOp` preserves operator multiplication. -/
theorem finDiagOp_mul (k : ℕ) (S T : H →L[ℂ] H) :
    finDiagOp k (S * T) = finDiagOp k S * finDiagOp k T := by
  ext x i; simp

private noncomputable def coordSingle (k : ℕ) (i : Fin k) :
    H →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ PiLp.single (p := 2) (β := fun _ : Fin k ↦ H) i v
      map_add' := fun x y ↦ by
        ext r; simp only [PiLp.add_apply, PiLp.single_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext r; simp only [PiLp.smul_apply, PiLp.single_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun v ↦ by
      change ‖PiLp.single (p := 2) (β := fun _ : Fin k ↦ H) i v‖ ≤ 1 * ‖v‖
      rw [one_mul, PiLp.norm_single]

private noncomputable def coordProj (k : ℕ) (i : Fin k) :
    PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x i‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact PiLp.norm_apply_le x i

private lemma coordSingle_apply (k : ℕ) (i : Fin k) (v : H) (r : Fin k) :
    (coordSingle k i v) r = if r = i then v else 0 := by
  change (PiLp.single (p := 2) (β := fun _ : Fin k ↦ H) i v) r = _
  by_cases h : r = i
  · subst h; simp
  · simp [h]

private lemma coordProj_apply (k : ℕ) (i : Fin k) (x : PiLp 2 (fun _ : Fin k ↦ H)) :
    coordProj k i x = x i := rfl

private lemma sum_coordSingle (k : ℕ) (x : PiLp 2 (fun _ : Fin k ↦ H)) :
    ∑ j : Fin k, coordSingle k j (x j) = x := by
  ext r
  simp [coordSingle_apply]

/-- For $k > 0$, `StarAlgHom.finDiagOp k` is injective. -/
theorem finDiagOp_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (finDiagOp (H := H) k) := by
  intro S T hST
  let i₀ : Fin k := ⟨0, hk⟩
  ext v
  have h := congrArg (fun F ↦ (F (coordSingle k i₀ v)) i₀) hST
  simpa [finDiagOp_apply, coordSingle_apply] using h

end FinDiagOp

section MatUnits

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def matUnit (k : ℕ) (i j : Fin k) (a : A) : CStarMatrix (Fin k) (Fin k) A :=
  CStarMatrix.ofMatrix (Matrix.single i j a)

private lemma matUnit_apply (k : ℕ) (i j r c : Fin k) (a : A) :
    matUnit k i j a r c = if i = r ∧ j = c then a else 0 := by
  simp [matUnit, Matrix.single]

private lemma matUnit_mul (k : ℕ) (i j r c : Fin k) (a b : A) :
    matUnit k i j a * matUnit k r c b = if j = r then matUnit k i c (a * b) else 0 := by
  ext p q
  rw [CStarMatrix.mul_apply]
  split_ifs with hjr
  · subst hjr
    simp only [matUnit_apply]
    by_cases hpi : i = p
    · by_cases hqc : c = q
      · subst hpi; subst hqc; simp
      · simp [hpi, hqc]
    · simp [hpi]
  · simp only [matUnit_apply]
    change ∑ m : Fin k, (if i = p ∧ j = m then a else 0) *
      (if r = m ∧ c = q then b else 0) = 0
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmj : j = m
    · subst hmj
      have hne : r ≠ j := fun h ↦ hjr h.symm
      simp [hne]
    · simp [hmj]

private lemma matUnit_star (k : ℕ) (i j : Fin k) (a : A) :
    star (matUnit k i j a) = matUnit k j i (star a) := by
  ext p q
  simp only [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_apply, matUnit_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

private lemma sum_matUnit_diag (k : ℕ) :
    ∑ i : Fin k, matUnit k i i (1 : A) = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  ext p q
  have hsum : CStarMatrix.ofMatrix.symm (∑ i : Fin k, matUnit k i i (1 : A)) p q =
      ∑ i : Fin k, matUnit k i i (1 : A) p q := by
    have hlin : (CStarMatrix.ofMatrixₗ (R := ℂ)).symm (∑ i : Fin k, matUnit k i i (1 : A)) =
        ∑ i : Fin k, (CStarMatrix.ofMatrixₗ (R := ℂ)).symm (matUnit k i i (1 : A)) :=
      map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)).symm _ _
    change (CStarMatrix.ofMatrixₗ (R := ℂ)).symm (∑ i : Fin k, matUnit k i i (1 : A)) p q = _
    rw [hlin, Matrix.sum_apply]
    rfl
  rw [hsum]
  change ∑ i : Fin k, matUnit k i i (1 : A) p q = (1 : Matrix (Fin k) (Fin k) A) p q
  simp only [matUnit_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hpq

private lemma matrixRep_matUnit_apply {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (i j : Fin k) (a : A) (x : PiLp 2 (fun _ : Fin k ↦ H)) (r : Fin k) :
    (π.matrixRep k (matUnit k i j a) x) r = if r = i then π a (x j) else 0 := by
  rw [matrixRep_apply]
  by_cases hri : r = i
  · subst hri
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    calc ∑ m : Fin k, π (matUnit k r j a r m) (x m)
        = ∑ m : Fin k, if j = m then π a (x m) else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [matUnit_apply]
          by_cases hjm : j = m <;> simp [hjm]
      _ = π a (x j) := by simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hri]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : ¬ (i = r ∧ j = m) := fun h ↦ hri h.1.symm
    rw [matUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_zero]
    simp

private lemma matrixRep_matUnit_coordSingle {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (i j : Fin k) (a : A) (v : H) :
    π.matrixRep k (matUnit k i j a) (coordSingle k j v) = coordSingle k i (π a v) := by
  ext r
  rw [matrixRep_matUnit_apply, coordSingle_apply, coordSingle_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

end MatUnits

section Commutant

variable {A H H₁ H₂ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- `StarAlgHom.finDiagOp` commutes with taking Hilbert space adjoints. -/
theorem finDiagOp_adjoint (k : ℕ) (T : H →L[ℂ] H) :
    (finDiagOp k T).adjoint = finDiagOp k T.adjoint := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (ContinuousLinearMap.adjoint_inner_left T (x i) (y i)).symm

omit [CompleteSpace H] in
/-- For $k > 0$, `finDiagOp k T` is positive if and only if `T` is positive. -/
theorem finDiagOp_nonneg_iff {k : ℕ} (hk : 0 < k) {T : H →L[ℂ] H} :
    0 ≤ finDiagOp k T ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h v
    let i₀ : Fin k := ⟨0, hk⟩
    have hv := h (coordSingle k i₀ v)
    rw [PiLp.inner_apply] at hv
    have heq : ∑ i : Fin k, ⟪(finDiagOp k T (coordSingle k i₀ v)) i, (coordSingle k i₀ v) i⟫_ℂ =
        ⟪T v, v⟫_ℂ := by
      calc ∑ i : Fin k, ⟪(finDiagOp k T (coordSingle k i₀ v)) i, (coordSingle k i₀ v) i⟫_ℂ
          = ∑ i : Fin k, if i = i₀ then ⟪T v, v⟫_ℂ else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [finDiagOp_apply, coordSingle_apply]
            split_ifs <;> simp
        _ = ⟪T v, v⟫_ℂ := by simp
    rwa [heq] at hv
  · intro h x
    rw [PiLp.inner_apply, map_sum]
    refine ⟨?_, Finset.sum_nonneg fun i _ ↦ (h (x i)).2⟩
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h (x i)).1

omit [CompleteSpace H] in
/-- For $k > 0$, `finDiagOp k` reflects and preserves the Loewner operator order. -/
theorem finDiagOp_le_iff {k : ℕ} (hk : 0 < k) {S T : H →L[ℂ] H} :
    finDiagOp k S ≤ finDiagOp k T ↔ S ≤ T := by
  rw [← sub_nonneg (b := finDiagOp k S), ← sub_nonneg (b := S)]
  have hsub : finDiagOp k T - finDiagOp k S = finDiagOp k (T - S) := by
    ext x i; simp
  rw [hsub, finDiagOp_nonneg_iff hk]

private theorem isRepIntertwiner_matrixRep_iff {k : ℕ} (hk : 0 < k)
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {S : PiLp 2 (fun _ : Fin k ↦ H₁) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₂)} :
    IsRepIntertwiner (π₁.matrixRep k) (π₂.matrixRep k) S ↔
      ∃ T : H₁ →L[ℂ] H₂, IsRepIntertwiner π₁ π₂ T ∧ ∀ x i, (S x) i = T (x i) := by
  let i₀ : Fin k := ⟨0, hk⟩
  constructor
  · intro hS
    let T : H₁ →L[ℂ] H₂ := (coordProj k i₀).comp (S.comp (coordSingle k i₀))
    have hT_apply : ∀ v : H₁, T v = (S (coordSingle k i₀ v)) i₀ := fun _ ↦ rfl
    have hS_single : ∀ (j : Fin k) (v : H₁) (r : Fin k),
        (S (coordSingle k j v)) r = if r = j then T v else 0 := by
      intro j v r
      have h1 : coordSingle k j v =
          π₁.matrixRep k (matUnit k j i₀ 1) (coordSingle k i₀ v) := by
        rw [matrixRep_matUnit_coordSingle, map_one, one_apply_eq_self]
      rw [h1, hS.apply, matrixRep_matUnit_apply, map_one, one_apply_eq_self, hT_apply]
    have hS_eq : ∀ x i, (S x) i = T (x i) := by
      intro x i
      calc (S x) i
          = (S (∑ j : Fin k, coordSingle k j (x j))) i := by rw [sum_coordSingle]
        _ = ∑ j : Fin k, (S (coordSingle k j (x j))) i := by
            rw [map_sum]; simp
        _ = ∑ j : Fin k, if i = j then T (x j) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ hS_single j (x j) i
        _ = T (x i) := by simp
    refine ⟨T, isRepIntertwiner_iff.mpr fun a ↦ ContinuousLinearMap.ext fun v ↦ ?_, hS_eq⟩
    simp only [ContinuousLinearMap.comp_apply, hT_apply]
    have h2 : coordSingle k i₀ (π₁ a v) =
        π₁.matrixRep k (matUnit k i₀ i₀ a) (coordSingle k i₀ v) :=
      (matrixRep_matUnit_coordSingle π₁ i₀ i₀ a v).symm
    rw [h2, hS.apply, matrixRep_matUnit_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rintro ⟨T, hT, hS⟩
    refine isRepIntertwiner_iff.mpr fun a ↦ ContinuousLinearMap.ext fun x ↦ ?_
    ext i
    simp only [ContinuousLinearMap.comp_apply, hS, matrixRep_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hT.apply (a i j) (x j)

/-- **Commutant characterization of matrix amplifications**: for $k > 0$, an operator
$S \in \mathcal{B}(H^{\oplus_2 k})$ lies in the commutant of $\pi_{(k)}$ if and only if
$S = T^{\oplus k}$ for some $T$ in the commutant of $\pi$. -/
theorem mem_commutant_matrixRep_iff {k : ℕ} (hk : 0 < k) {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {S : PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H)} :
    S ∈ (π.matrixRep k).toNonUnitalStarAlgHom.commutant ↔
      ∃ T ∈ π.toNonUnitalStarAlgHom.commutant, S = finDiagOp k T := by
  rw [← isRepIntertwiner_self_iff_mem_commutant, isRepIntertwiner_matrixRep_iff hk]
  constructor
  · rintro ⟨T, hT, hS⟩
    refine ⟨T, isRepIntertwiner_self_iff_mem_commutant.mp hT, ?_⟩
    ext x i
    exact hS x i
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, isRepIntertwiner_self_iff_mem_commutant.mpr hT, fun _ _ ↦ rfl⟩

/-- Unique diagonal factorization of elements of the commutant of $\pi_{(k)}$ for $k > 0$. -/
theorem existsUnique_mem_commutant_eq_finDiagOp {k : ℕ} (hk : 0 < k)
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {S : PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H)}
    (hS : S ∈ (π.matrixRep k).toNonUnitalStarAlgHom.commutant) :
    ∃! T : H →L[ℂ] H, T ∈ π.toNonUnitalStarAlgHom.commutant ∧ S = finDiagOp k T := by
  obtain ⟨T, hT, rfl⟩ := (mem_commutant_matrixRep_iff hk).mp hS
  exact ⟨T, ⟨hT, rfl⟩, fun T' ⟨_, hT'⟩ ↦ (finDiagOp_injective hk hT').symm⟩

end Commutant

/-! ### 4. Classification of Representations and Subrepresentations of Matrix $C^*$-Algebras -/

section ClassificationK

universe w

variable {A : Type*} {K : Type w} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma isClosed_range_of_idempotent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {P : E →L[ℂ] E} (hP : P * P = P) :
    IsClosed (P.range : Set E) := by
  have heq : (P.range : Set E) = ((1 - P).ker : Set E) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ x, P x = y) ↔ (1 - P) y = 0
    rw [sub_apply, one_apply_eq_self, sub_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      have h := congrArg (fun F : E →L[ℂ] E ↦ F x) hP
      exact h.symm
    · intro hy
      exact ⟨y, hy.symm⟩
  rw [heq]
  exact ContinuousLinearMap.isClosed_ker (1 - P)

/-- **Classification of representations of $M_k(A)$** (subspace form): for $k > 0$, every
$\ast$-representation $\kappa : M_k(A) \to \mathcal{B}(K)$ is unitarily equivalent to $\pi_{(k)}$
for a representation $\pi$ of $A$ on the closed subspace $H_0 = \mathrm{ran}\,\kappa(E_{00}(1))
\subseteq K$. -/
theorem exists_repEquiv_matrixRep {k : ℕ} (hk : 0 < k)
    (κ : CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ (H₀ : Submodule ℂ K) (_ : CompleteSpace H₀) (π : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)),
      IsClosed (H₀ : Set K) ∧ RepEquiv κ (π.matrixRep k) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let P₀ : K →L[ℂ] K := κ (matUnit k i₀ i₀ 1)
  have hP₀_idem : P₀ * P₀ = P₀ := by
    dsimp only [P₀]
    rw [← map_mul, matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  have hH₀_closed : IsClosed (P₀.range : Set K) := isClosed_range_of_idempotent hP₀_idem
  let H₀ : Submodule ℂ K := P₀.range
  have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  have hP₀_fix : ∀ x ∈ H₀, P₀ x = x := by
    rintro x ⟨y, rfl⟩
    exact congrArg (fun F : K →L[ℂ] K ↦ F y) hP₀_idem
  have hV_mem : ∀ (i : Fin k) (y : K), κ (matUnit k i₀ i 1) y ∈ H₀ := fun i y ↦ by
    refine ⟨κ (matUnit k i₀ i 1) y, ?_⟩
    change (P₀ * κ (matUnit k i₀ i 1)) y = κ (matUnit k i₀ i 1) y
    dsimp only [P₀]
    rw [← map_mul, matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
  have hκ_inv : ∀ (a : A) (x : K), x ∈ H₀ → κ (matUnit k i₀ i₀ a) x ∈ H₀ := fun a x _ ↦ by
    refine ⟨κ (matUnit k i₀ i₀ a) x, ?_⟩
    change (P₀ * κ (matUnit k i₀ i₀ a)) x = κ (matUnit k i₀ i₀ a) x
    dsimp only [P₀]
    rw [← map_mul, matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
  let π : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀) :=
    { toFun := fun a ↦ (κ (matUnit k i₀ i₀ a)).restrict (hκ_inv a)
      map_one' := by
        ext ⟨x, hx⟩
        exact hP₀_fix x hx
      map_mul' := fun a b ↦ by
        ext ⟨x, hx⟩
        change κ (matUnit k i₀ i₀ (a * b)) x =
          κ (matUnit k i₀ i₀ a) (κ (matUnit k i₀ i₀ b) x)
        have hmul : matUnit k i₀ i₀ a * matUnit k i₀ i₀ b = matUnit k i₀ i₀ (a * b) := by
          rw [matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [← hmul, map_mul]
        rfl
      map_zero' := by
        ext ⟨x, hx⟩
        change κ (matUnit k i₀ i₀ 0) x = 0
        have hz : matUnit k i₀ i₀ (0 : A) = 0 := by
          ext r c; simp [matUnit_apply]
        rw [hz, map_zero]
        simp
      map_add' := fun a b ↦ by
        ext ⟨x, hx⟩
        change κ (matUnit k i₀ i₀ (a + b)) x =
          κ (matUnit k i₀ i₀ a) x + κ (matUnit k i₀ i₀ b) x
        have hadd : matUnit k i₀ i₀ (a + b) = matUnit k i₀ i₀ a + matUnit k i₀ i₀ b := by
          ext r c
          change matUnit k i₀ i₀ (a + b) r c = matUnit k i₀ i₀ a r c + matUnit k i₀ i₀ b r c
          simp only [matUnit_apply]
          split_ifs <;> simp
        rw [hadd, map_add, add_apply]
      commutes' := fun c ↦ by
        ext ⟨x, hx⟩
        change κ (matUnit k i₀ i₀ (algebraMap ℂ A c)) x = c • x
        rw [Algebra.algebraMap_eq_smul_one]
        have hsmul : matUnit k i₀ i₀ (c • (1 : A)) = c • matUnit k i₀ i₀ 1 := by
          ext r c'
          change matUnit k i₀ i₀ (c • (1 : A)) r c' = c • matUnit k i₀ i₀ 1 r c'
          simp only [matUnit_apply]
          split_ifs <;> simp
        rw [hsmul, map_smul, smul_apply, hP₀_fix x hx]
      map_star' := fun a ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪κ (matUnit k i₀ i₀ (star a)) y.1, x.1⟫_ℂ =
          ⟪y.1, κ (matUnit k i₀ i₀ a) x.1⟫_ℂ
        rw [← matUnit_star, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left] }
  let U : K ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin k ↦ H₀) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ ⟨κ (matUnit k i₀ i 1) y, hV_mem i y⟩)
      invFun := fun x ↦ ∑ j : Fin k, κ (matUnit k j i₀ 1) (x j : K)
      left_inv := fun y ↦ by
        calc ∑ j : Fin k, κ (matUnit k j i₀ 1) (κ (matUnit k i₀ j 1) y)
            = (∑ j : Fin k, κ (matUnit k j i₀ 1 * matUnit k i₀ j 1)) y := by
              simp [map_mul]
          _ = (κ (∑ j : Fin k, matUnit k j j (1 : A))) y := by
              rw [map_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          _ = y := by rw [sum_matUnit_diag, map_one, one_apply_eq_self]
      right_inv := fun x ↦ by
        ext i
        change κ (matUnit k i₀ i 1) (∑ j : Fin k, κ (matUnit k j i₀ 1) (x j : K)) = (x i : K)
        rw [map_sum]
        calc ∑ j : Fin k, κ (matUnit k i₀ i 1) (κ (matUnit k j i₀ 1) (x j : K))
            = ∑ j : Fin k, if i = j then (x j : K) else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hmul : κ (matUnit k i₀ i 1) (κ (matUnit k j i₀ 1) (x j : K)) =
                  κ (matUnit k i₀ i 1 * matUnit k j i₀ 1) (x j : K) := by
                rw [map_mul]; rfl
              rw [hmul, matUnit_mul]
              split_ifs with hij
              · rw [mul_one]; exact hP₀_fix (x j : K) (x j).2
              · simp
          _ = (x i : K) := by simp
      map_add' := fun y₁ y₂ ↦ by
        ext i
        change κ (matUnit k i₀ i 1) (y₁ + y₂) =
          κ (matUnit k i₀ i 1) y₁ + κ (matUnit k i₀ i 1) y₂
        rw [map_add]
      map_smul' := fun c y ↦ by
        ext i
        change κ (matUnit k i₀ i 1) (c • y) = c • κ (matUnit k i₀ i 1) y
        rw [map_smul]
      norm_map' := fun y ↦ by
        change ‖WithLp.toLp 2 (fun i : Fin k ↦
            (⟨κ (matUnit k i₀ i 1) y, hV_mem i y⟩ : H₀))‖ = ‖y‖
        have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦
            (⟨κ (matUnit k i₀ i 1) y, hV_mem i y⟩ : H₀))‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have h1 : ∀ i : Fin k, ‖(⟨κ (matUnit k i₀ i 1) y, hV_mem i y⟩ : H₀)‖ ^ 2 =
              RCLike.re ⟪κ (matUnit k i i 1) y, y⟫_ℂ := fun i ↦ by
            change ‖κ (matUnit k i₀ i 1) y‖ ^ 2 = _
            have hadj : ⟪κ (matUnit k i₀ i 1) y, κ (matUnit k i₀ i 1) y⟫_ℂ =
                ⟪κ (matUnit k i i 1) y, y⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star, matUnit_star, star_one]
              have hmul : κ (matUnit k i i₀ 1) (κ (matUnit k i₀ i 1) y) =
                  κ (matUnit k i i₀ 1 * matUnit k i₀ i 1) y := by
                rw [map_mul]; rfl
              rw [hmul, matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hadj]
          calc ∑ i : Fin k, ‖(⟨κ (matUnit k i₀ i 1) y, hV_mem i y⟩ : H₀)‖ ^ 2
              = ∑ i : Fin k, RCLike.re ⟪κ (matUnit k i i 1) y, y⟫_ℂ :=
                Finset.sum_congr rfl fun i _ ↦ h1 i
            _ = RCLike.re (∑ i : Fin k, ⟪κ (matUnit k i i 1) y, y⟫_ℂ) := (map_sum _ _ _).symm
            _ = RCLike.re ⟪∑ i : Fin k, κ (matUnit k i i 1) y, y⟫_ℂ := by rw [sum_inner]
            _ = RCLike.re ⟪(κ (∑ i : Fin k, matUnit k i i 1)) y, y⟫_ℂ := by
                rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
            _ = ‖y‖ ^ 2 := by
                rw [sum_matUnit_diag, map_one, one_apply_eq_self, inner_self_eq_norm_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦
          (⟨κ (matUnit k i₀ i 1) y, hV_mem i y⟩ : H₀))), norm_nonneg y] }
  refine ⟨H₀, inferInstance, π, hH₀_closed, repEquiv_iff.mpr ⟨U, fun a y ↦ ?_⟩⟩
  ext i
  rw [matrixRep_apply, Submodule.coe_sum]
  change κ (matUnit k i₀ i 1) (κ a y) = ∑ j : Fin k, κ (matUnit k i₀ i₀ (a i j))
    (κ (matUnit k i₀ j 1) y)
  have hdecomp : matUnit k i₀ i 1 * a =
      ∑ j : Fin k, matUnit k i₀ i₀ (a i j) * matUnit k i₀ j 1 := by
    calc matUnit k i₀ i 1 * a
        = matUnit k i₀ i 1 * a * (∑ j : Fin k, matUnit k j j (1 : A)) := by
          rw [sum_matUnit_diag, mul_one]
      _ = ∑ j : Fin k, matUnit k i₀ i 1 * a * matUnit k j j 1 := by
          rw [Finset.mul_sum]
      _ = ∑ j : Fin k, matUnit k i₀ i₀ (a i j) * matUnit k i₀ j 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ext p q
          rw [matUnit_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, CStarMatrix.mul_apply]
          simp only [CStarMatrix.mul_apply, matUnit_apply]
          by_cases hpi : i₀ = p
          · by_cases hqj : j = q
            · subst hpi; subst hqj; simp
            · simp [hpi, hqj]
          · simp [hpi]
  calc κ (matUnit k i₀ i 1) (κ a y)
      = (κ (matUnit k i₀ i 1 * a)) y := by rw [map_mul]; rfl
    _ = (κ (∑ j : Fin k, matUnit k i₀ i₀ (a i j) * matUnit k i₀ j 1)) y := by rw [hdecomp]
    _ = ∑ j : Fin k, κ (matUnit k i₀ i₀ (a i j)) (κ (matUnit k i₀ j 1) y) := by
        simp [map_sum, map_mul]

/-- Separable version of `StarAlgHom.exists_repEquiv_matrixRep`: when $K$ is separable, the
constructed closed subspace $H_0 \subseteq K$ is automatically separable. -/
theorem exists_repEquiv_matrixRep_separable [TopologicalSpace.SeparableSpace K]
    {k : ℕ} (hk : 0 < k) (κ : CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ (H₀ : Submodule ℂ K) (_ : CompleteSpace H₀) (_ : TopologicalSpace.SeparableSpace H₀)
      (π : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)), IsClosed (H₀ : Set K) ∧ RepEquiv κ (π.matrixRep k) := by
  obtain ⟨H₀, hComp, π, hClosed, hEquiv⟩ := exists_repEquiv_matrixRep hk κ
  have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  exact ⟨H₀, hComp, inferInstance, π, hClosed, hEquiv⟩

/-- Existential Hilbert-space form of `StarAlgHom.exists_repEquiv_matrixRep`. -/
theorem exists_hilbert_repEquiv_matrixRep {k : ℕ} (hk : 0 < k)
    (κ : CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ (H₀ : Type w) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (π : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)), RepEquiv κ (π.matrixRep k) := by
  obtain ⟨H₀, hComp, π, _, hEquiv⟩ := exists_repEquiv_matrixRep hk κ
  exact ⟨H₀, inferInstance, inferInstance, hComp, π, hEquiv⟩

end ClassificationK

section Classification

variable {A H H₁ H₂ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Subrepresentations of matrix amplifications**: for $k > 0$, every closed
$\pi_{(k)}$-invariant subspace $M \subseteq H^{\oplus_2 k}$ corresponds to a closed $\pi$-invariant
subspace $N \subseteq H$ such that $\pi_{(k)}|_M \simeq (\pi|_N)_{(k)}$. -/
theorem exists_repEquiv_matrixRep_of_subrep {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ (PiLp 2 (fun _ : Fin k ↦ H)))
    [CompleteSpace M] (hM : (π.matrixRep k).IsInvariant M) :
    ∃ (N : Submodule ℂ H) (_ : CompleteSpace N) (hN : π.IsInvariant N),
      RepEquiv ((π.matrixRep k).subrep M hM) ((π.subrep N hN).matrixRep k) := by
  have hP_comm : M.starProjection ∈ (π.matrixRep k).toNonUnitalStarAlgHom.commutant :=
    hM.starProjection_mem_commutant
  obtain ⟨Q, hQ_comm, hPQ⟩ := (mem_commutant_matrixRep_iff hk).mp hP_comm
  have hQ_idem : Q * Q = Q := by
    apply finDiagOp_injective hk
    rw [finDiagOp_mul, ← hPQ]
    exact M.isIdempotentElem_starProjection
  have hN_closed : IsClosed (Q.range : Set H) := isClosed_range_of_idempotent hQ_idem
  let N : Submodule ℂ H := Q.range
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hQ_mem : ∀ v : H, v ∈ N ↔ Q v = v := fun v ↦ by
    constructor
    · rintro ⟨w, rfl⟩
      exact congrArg (fun F : H →L[ℂ] H ↦ F w) hQ_idem
    · intro hv
      exact ⟨v, hv⟩
  have hN_inv : π.IsInvariant N := by
    rw [isInvariant_iff]
    rintro a x ⟨y, rfl⟩
    refine ⟨π a y, ?_⟩
    have hcomm := (NonUnitalStarAlgHom.mem_commutant_iff.mp hQ_comm) a
    exact congrArg (fun F : H →L[ℂ] H ↦ F y) hcomm
  have hM_iff : ∀ x : PiLp 2 (fun _ : Fin k ↦ H), x ∈ M ↔ ∀ i : Fin k, x i ∈ N := fun x ↦ by
    rw [← M.starProjection_eq_self_iff, hPQ, PiLp.ext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [finDiagOp_apply, hQ_mem]
  let U : M ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin k ↦ N) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ⟨x.1 i, (hM_iff x.1).mp x.2 i⟩)
      invFun := fun y ↦ ⟨WithLp.toLp 2 (fun i ↦ (y i : H)),
        (hM_iff _).mpr fun i ↦ (y i).2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by ext i; rfl
      right_inv := fun y ↦ by ext i; rfl
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 (fun i : Fin k ↦
            (⟨x.1 i, (hM_iff x.1).mp x.2 i⟩ : N))‖ = ‖x‖
        have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦
            (⟨x.1 i, (hM_iff x.1).mp x.2 i⟩ : N))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          change ∑ i : Fin k, ‖x.1 i‖ ^ 2 = ‖x.1‖ ^ 2
          rw [PiLp.norm_sq_eq_of_L2]
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦
          (⟨x.1 i, (hM_iff x.1).mp x.2 i⟩ : N))), norm_nonneg x] }
  refine ⟨N, inferInstance, hN_inv, repEquiv_iff.mpr ⟨U, fun a x ↦ ?_⟩⟩
  ext i
  change ((π.matrixRep k).subrep M hM a x).1 i =
    (((π.subrep N hN_inv).matrixRep k a (U x)) i : H)
  rw [subrep_apply_coe, matrixRep_apply, matrixRep_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [subrep_apply_coe]
  rfl

/-- Matrix amplification commutes with arbitrary $\ell^2$-inflations up to unitary equivalence:
$(\pi_{(k)})^{(\iota)} \simeq (\pi^{(\iota)})_{(k)}$. -/
theorem inflation_matrixRep_repEquiv_matrixRep_inflation (k : ℕ) (ι : Type*)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    RepEquiv ((π.matrixRep k).inflation ι) ((π.inflation ι).matrixRep k) := by
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hmem_fwd : ∀ (x : lp (fun _ : ι ↦ PiLp 2 (fun _ : Fin k ↦ H)) 2) (j : Fin k),
      Memℓp (fun n : ι ↦ (x n) j) 2 := fun x j ↦ by
    have hsum : Summable (fun n : ι ↦ ‖x n‖ ^ (2 : ℝ)) := by
      have h := lp.memℓp x
      rw [memℓp_gen_iff h2pos] at h
      simpa using h
    rw [memℓp_gen_iff h2pos]
    refine hsum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      sq_le_sq' (by linarith [norm_nonneg ((x n) j), norm_nonneg (x n)])
        (PiLp.norm_apply_le (x n) j)
  have hmem_inv : ∀ (y : PiLp 2 (fun _ : Fin k ↦ lp (fun _ : ι ↦ H) 2)),
      Memℓp (fun n : ι ↦ WithLp.toLp 2 (fun j : Fin k ↦ (y j) n)) 2 := fun y ↦ by
    rw [memℓp_gen_iff h2pos]
    have hterm : ∀ j : Fin k, Summable (fun n : ι ↦ ‖(y j) n‖ ^ 2) := fun j ↦ by
      have h := lp.memℓp (y j)
      rw [memℓp_gen_iff h2pos] at h
      simpa [Real.rpow_two] using h
    have hsum : Summable (fun n : ι ↦ ∑ j : Fin k, ‖(y j) n‖ ^ 2) :=
      summable_sum fun j _ ↦ hterm j
    refine hsum.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [PiLp.norm_sq_eq_of_L2]
  let U : lp (fun _ : ι ↦ PiLp 2 (fun _ : Fin k ↦ H)) 2 ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin k ↦ lp (fun _ : ι ↦ H) 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ ⟨fun n ↦ (x n) j, hmem_fwd x j⟩)
      invFun := fun y ↦ ⟨fun n ↦ WithLp.toLp 2 (fun j ↦ (y j) n), hmem_inv y⟩
      left_inv := fun x ↦ by ext n j; rfl
      right_inv := fun y ↦ by ext j n; rfl
      map_add' := fun x₁ x₂ ↦ by ext j n; rfl
      map_smul' := fun c x ↦ by ext j n; rfl
      norm_map' := fun x ↦ by
        let y : PiLp 2 (fun _ : Fin k ↦ lp (fun _ : ι ↦ H) 2) :=
          WithLp.toLp 2 (fun j ↦ ⟨fun n ↦ (x n) j, hmem_fwd x j⟩)
        change ‖y‖ = ‖x‖
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
          have h1 : ∀ j : Fin k, Summable (fun n : ι ↦ ‖(x n) j‖ ^ 2) := fun j ↦ by
            have h := hmem_fwd x j
            rw [memℓp_gen_iff h2pos] at h
            simpa [Real.rpow_two] using h
          have hnorm_y : ‖y‖ ^ 2 = ∑ j : Fin k, ∑' n : ι, ‖(x n) j‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hrp := lp.norm_rpow_eq_tsum h2pos (y j)
            simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hrp
          have hnorm_x : ‖x‖ ^ 2 = ∑' n : ι, ‖x n‖ ^ 2 := by
            have hrp := lp.norm_rpow_eq_tsum h2pos x
            simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hrp
          rw [hnorm_y, hnorm_x, ← Summable.tsum_finsetSum fun j _ ↦ h1 j]
          refine tsum_congr fun n ↦ ?_
          rw [PiLp.norm_sq_eq_of_L2]
        nlinarith [norm_nonneg y, norm_nonneg x] }
  refine repEquiv_iff.mpr ⟨U, fun a x ↦ ?_⟩
  ext i n
  change (((π.matrixRep k).inflation ι a x) n) i =
    (((π.inflation ι).matrixRep k a (U x)) i) n
  rw [inflation_apply, matrixRep_apply, matrixRep_apply]
  let ev : lp (fun _ : ι ↦ H) 2 →+ H :=
    { toFun := fun f ↦ f n
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change _ = ev (∑ j : Fin k, π.inflation ι (a i j) ((U x) j))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change π (a i j) ((x n) j) = (π.inflation ι (a i j) ((U x) j)) n
  rw [inflation_apply]
  rfl

/-- Matrix amplification commutes with finite $\ell^2$-inflations up to unitary equivalence:
$(\pi_{(k)})^{(\ell)} \simeq (\pi^{(\ell)})_{(k)}$. -/
theorem finInflation_matrixRep_repEquiv_matrixRep_finInflation (k ℓ : ℕ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    RepEquiv ((π.matrixRep k).finInflation ℓ) ((π.finInflation ℓ).matrixRep k) :=
  (finInflation_repEquiv_inflation ℓ (π.matrixRep k)).trans
    ((inflation_matrixRep_repEquiv_matrixRep_inflation k (Fin ℓ) π).trans
      ((finInflation_repEquiv_inflation ℓ π).symm.matrixRep k))

/-! ### 5. Preservation and Reflection of Representation Relations -/

/-- For $k > 0$, matrix amplification preserves and reflects unitary equivalence:
$\pi_{1,(k)} \simeq \pi_{2,(k)} \iff \pi_1 \simeq \pi_2$. -/
theorem repEquiv_matrixRep_iff {k : ℕ} (hk : 0 < k)
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepEquiv (π₁.matrixRep k) (π₂.matrixRep k) ↔ RepEquiv π₁ π₂ := by
  refine ⟨fun h ↦ ?_, RepEquiv.matrixRep k⟩
  obtain ⟨U, hU⟩ := repEquiv_iff.mp h
  let i₀ : Fin k := ⟨0, hk⟩
  have hU_supp : ∀ (v : H₁) (r : Fin k), r ≠ i₀ → (U (coordSingle k i₀ v)) r = 0 := by
    intro v r hr
    have h1 : coordSingle k i₀ v =
        π₁.matrixRep k (matUnit k i₀ i₀ 1) (coordSingle k i₀ v) := by
      rw [matrixRep_matUnit_coordSingle, map_one, one_apply_eq_self]
    have h2 : U (coordSingle k i₀ v) =
        π₂.matrixRep k (matUnit k i₀ i₀ 1) (U (coordSingle k i₀ v)) := by
      rw [← hU, ← h1]
    have h3 := congrArg (fun x : PiLp 2 (fun _ : Fin k ↦ H₂) ↦ x r) h2
    rw [matrixRep_matUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr] at h3
    exact h3
  have hU_symm_supp : ∀ (w : H₂) (r : Fin k), r ≠ i₀ →
      (U.symm (coordSingle k i₀ w)) r = 0 := by
    intro w r hr
    have hU' : ∀ a x, U.symm (π₂.matrixRep k a x) = π₁.matrixRep k a (U.symm x) := fun a x ↦ by
      apply U.injective
      rw [U.apply_symm_apply, hU, U.apply_symm_apply]
    have h1 : coordSingle k i₀ w =
        π₂.matrixRep k (matUnit k i₀ i₀ 1) (coordSingle k i₀ w) := by
      rw [matrixRep_matUnit_coordSingle, map_one, one_apply_eq_self]
    have h2 : U.symm (coordSingle k i₀ w) =
        π₁.matrixRep k (matUnit k i₀ i₀ 1) (U.symm (coordSingle k i₀ w)) := by
      rw [← hU', ← h1]
    have h3 := congrArg (fun x : PiLp 2 (fun _ : Fin k ↦ H₁) ↦ x r) h2
    rw [matrixRep_matUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr] at h3
    exact h3
  have hU_single : ∀ v : H₁,
      U (coordSingle k i₀ v) = coordSingle k i₀ ((U (coordSingle k i₀ v)) i₀) := fun v ↦ by
    ext r
    rw [coordSingle_apply]
    split_ifs with hr
    · subst hr; rfl
    · exact hU_supp v r hr
  have hU_symm_single : ∀ w : H₂,
      U.symm (coordSingle k i₀ w) = coordSingle k i₀ ((U.symm (coordSingle k i₀ w)) i₀) :=
    fun w ↦ by
      ext r
      rw [coordSingle_apply]
      split_ifs with hr
      · subst hr; rfl
      · exact hU_symm_supp w r hr
  let V : H₁ ≃ₗᵢ[ℂ] H₂ :=
    { toFun := fun v ↦ (U (coordSingle k i₀ v)) i₀
      invFun := fun w ↦ (U.symm (coordSingle k i₀ w)) i₀
      left_inv := fun v ↦ by
        dsimp only
        rw [← hU_single v, U.symm_apply_apply, coordSingle_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      right_inv := fun w ↦ by
        dsimp only
        rw [← hU_symm_single w, U.apply_symm_apply, coordSingle_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      map_add' := fun v₁ v₂ ↦ by simp
      map_smul' := fun c v ↦ by simp
      norm_map' := fun v ↦ by
        change ‖(U (coordSingle k i₀ v)) i₀‖ = ‖v‖
        have h1 : ‖U (coordSingle k i₀ v)‖ = ‖coordSingle k i₀ v‖ := U.norm_map _
        rw [hU_single v] at h1
        change ‖PiLp.single (p := 2) (β := fun _ : Fin k ↦ H₂) i₀ ((U (coordSingle k i₀ v)) i₀)‖ =
          ‖PiLp.single (p := 2) (β := fun _ : Fin k ↦ H₁) i₀ v‖ at h1
        simpa [PiLp.norm_single] using h1 }
  refine repEquiv_iff.mpr ⟨V, fun a v ↦ ?_⟩
  change (U (coordSingle k i₀ (π₁ a v))) i₀ = π₂ a ((U (coordSingle k i₀ v)) i₀)
  have h2 : coordSingle k i₀ (π₁ a v) =
      π₁.matrixRep k (matUnit k i₀ i₀ a) (coordSingle k i₀ v) :=
    (matrixRep_matUnit_coordSingle π₁ i₀ i₀ a v).symm
  rw [h2, hU, matrixRep_matUnit_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For $k > 0$, matrix amplification preserves and reflects subrepresentation containment:
$\pi_{1,(k)} \le \pi_{2,(k)} \iff \pi_1 \le \pi_2$. -/
theorem repContained_matrixRep_iff {k : ℕ} (hk : 0 < k)
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepContained (π₁.matrixRep k) (π₂.matrixRep k) ↔ RepContained π₁ π₂ := by
  refine ⟨fun h ↦ ?_, RepContained.matrixRep k⟩
  obtain ⟨V, hV⟩ := repContained_iff_exists_linearIsometry.mp h
  let i₀ : Fin k := ⟨0, hk⟩
  have hV_single : ∀ v : H₁,
      V (coordSingle k i₀ v) = coordSingle k i₀ ((V (coordSingle k i₀ v)) i₀) := fun v ↦ by
    ext r
    rw [coordSingle_apply]
    split_ifs with hr
    · subst hr; rfl
    · have h1 : coordSingle k i₀ v =
          π₁.matrixRep k (matUnit k i₀ i₀ 1) (coordSingle k i₀ v) := by
        rw [matrixRep_matUnit_coordSingle, map_one, one_apply_eq_self]
      have h2 : V (coordSingle k i₀ v) =
          π₂.matrixRep k (matUnit k i₀ i₀ 1) (V (coordSingle k i₀ v)) := by
        rw [← hV, ← h1]
      have h3 := congrArg (fun x : PiLp 2 (fun _ : Fin k ↦ H₂) ↦ x r) h2
      rw [matrixRep_matUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr] at h3
      exact h3
  let W : H₁ →ₗᵢ[ℂ] H₂ :=
    { toFun := fun v ↦ (V (coordSingle k i₀ v)) i₀
      map_add' := fun v₁ v₂ ↦ by simp
      map_smul' := fun c v ↦ by simp
      norm_map' := fun v ↦ by
        change ‖(V (coordSingle k i₀ v)) i₀‖ = ‖v‖
        have h1 : ‖V (coordSingle k i₀ v)‖ = ‖coordSingle k i₀ v‖ := V.norm_map _
        rw [hV_single v] at h1
        change ‖PiLp.single (p := 2) (β := fun _ : Fin k ↦ H₂) i₀ ((V (coordSingle k i₀ v)) i₀)‖ =
          ‖PiLp.single (p := 2) (β := fun _ : Fin k ↦ H₁) i₀ v‖ at h1
        simpa [PiLp.norm_single] using h1 }
  refine repContained_iff_exists_linearIsometry.mpr ⟨W, fun a v ↦ ?_⟩
  change (V (coordSingle k i₀ (π₁ a v))) i₀ = π₂ a ((V (coordSingle k i₀ v)) i₀)
  have h2 : coordSingle k i₀ (π₁ a v) =
      π₁.matrixRep k (matUnit k i₀ i₀ a) (coordSingle k i₀ v) :=
    (matrixRep_matUnit_coordSingle π₁ i₀ i₀ a v).symm
  rw [h2, hV, matrixRep_matUnit_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For $k > 0$ and any index type $\iota$, containment in an $\ell^2$-inflation is preserved
and reflected by matrix amplification:
$\pi_{1,(k)} \le (\pi_{2,(k)})^{(\iota)} \iff \pi_1 \le \pi_2^{(\iota)}$. -/
theorem repContained_matrixRep_inflation_iff {k : ℕ} (hk : 0 < k) (ι : Type*)
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepContained (π₁.matrixRep k) ((π₂.matrixRep k).inflation ι) ↔
      RepContained π₁ (π₂.inflation ι) := by
  have heq := inflation_matrixRep_repEquiv_matrixRep_inflation k ι π₂
  exact ⟨fun h ↦ (repContained_matrixRep_iff hk).mp (h.trans (RepContained.of_repEquiv heq)),
    fun h ↦ ((repContained_matrixRep_iff hk).mpr h).trans (RepContained.of_repEquiv heq.symm)⟩

/-- For $k > 0$, matrix amplification preserves and reflects disjointness of representations:
$\pi_{1,(k)} \perp \pi_{2,(k)} \iff \pi_1 \perp \pi_2$. -/
theorem repDisjoint_matrixRep_iff {k : ℕ} (hk : 0 < k)
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepDisjoint (π₁.matrixRep k) (π₂.matrixRep k) ↔ RepDisjoint π₁ π₂ := by
  rw [repDisjoint_iff_forall_intertwiner_eq_zero, repDisjoint_iff_forall_intertwiner_eq_zero]
  constructor
  · intro h T hT
    let S : PiLp 2 (fun _ : Fin k ↦ H₁) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H₂) :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ T (x i))
          map_add' := fun _ _ ↦ by ext i; simp
          map_smul' := fun _ _ ↦ by ext i; simp }
        ‖T‖ fun x ↦ by
          change ‖WithLp.toLp 2 (fun i : Fin k ↦ T (x i))‖ ≤ ‖T‖ * ‖x‖
          have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦ T (x i))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : ‖T (x i)‖ ≤ ‖T‖ * ‖x i‖ := T.le_opNorm (x i)
            nlinarith [norm_nonneg (T (x i)), norm_nonneg T, norm_nonneg (x i)]
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦ T (x i))),
            mul_nonneg (norm_nonneg T) (norm_nonneg x)]
    have hS : IsRepIntertwiner (π₁.matrixRep k) (π₂.matrixRep k) S :=
      (isRepIntertwiner_matrixRep_iff hk).mpr ⟨T, hT, fun _ _ ↦ rfl⟩
    have hS0 : S = 0 := h S hS
    let i₀ : Fin k := ⟨0, hk⟩
    ext v
    have hv := congrArg (fun F ↦ (F (coordSingle k i₀ v)) i₀) hS0
    simpa [S, coordSingle_apply] using hv
  · intro h S hS
    obtain ⟨T, hT, hST⟩ := (isRepIntertwiner_matrixRep_iff hk).mp hS
    have hT0 : T = 0 := h T hT
    ext x i
    rw [hST, hT0]
    simp

/-- For $k > 0$, matrix amplification preserves and reflects quasi-equivalence:
$\pi_{1,(k)} \approx \pi_{2,(k)} \iff \pi_1 \approx \pi_2$. -/
theorem quasiEquiv_matrixRep_iff {k : ℕ} (hk : 0 < k)
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    QuasiEquiv (π₁.matrixRep k) (π₂.matrixRep k) ↔ QuasiEquiv π₁ π₂ := by
  rw [quasiEquiv_iff, quasiEquiv_iff, repContained_matrixRep_inflation_iff hk ℕ,
    repContained_matrixRep_inflation_iff hk ℕ]

end Classification

/-! ### 6. Left-Multiplication Matrix Representation and Non-Vacuity -/

section MatrixMult

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nonzero finite inflation $\pi^{(k)}$ ($k > 0$) is quasi-equivalent to $\pi$. -/
theorem finInflation_quasiEquiv {k : ℕ} (hk : 0 < k) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    QuasiEquiv (π.finInflation k) π := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [quasiEquiv_iff]
  refine ⟨?_, ?_⟩
  · exact (RepContained.of_repEquiv (finInflation_repEquiv_inflation k π)).trans
      (inflation_repContained_of_embedding ⟨Fin.val, Fin.val_injective⟩ π)
  · exact (repContained_inflation_of_nonempty (Fin k) π).trans
      ((RepContained.of_repEquiv (finInflation_repEquiv_inflation k π).symm).trans
        (repContained_inflation_of_nonempty ℕ (π.finInflation k)))

variable [PartialOrder A] [StarOrderedRing A]

/-- The left-multiplication matrix representation $\pi \otimes \mathrm{mult}_k$ of $M_k(A)$ on
$(H^{\oplus_2 k})^{\oplus_2 k}$, realized as the $k$-fold finite inflation of $\pi_{(k)}$ acting
independently on the $k$ columns of a $k \times k$ block of vectors in $H$. -/
noncomputable def matrixMultRep (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ PiLp 2 (fun _ : Fin k ↦ H)) →L[ℂ]
        PiLp 2 (fun _ : Fin k ↦ PiLp 2 (fun _ : Fin k ↦ H))) :=
  (π.matrixRep k).finInflation k

/-- Definitional unfolding of `StarAlgHom.matrixMultRep`. -/
theorem matrixMultRep_def (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    π.matrixMultRep k = (π.matrixRep k).finInflation k := by rfl

/-- Coordinatewise action of `StarAlgHom.matrixMultRep`. -/
@[simp, grind =] theorem matrixMultRep_apply (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : CStarMatrix (Fin k) (Fin k) A)
    (x : PiLp 2 (fun _ : Fin k ↦ PiLp 2 (fun _ : Fin k ↦ H))) (r i : Fin k) :
    ((π.matrixMultRep k a x) r) i = ∑ j : Fin k, π (a i j) ((x r) j) := by
  rw [matrixMultRep_def, finInflation_apply, matrixRep_apply]

/-- For $k > 0$, the left-multiplication matrix representation `π.matrixMultRep k` is
quasi-equivalent to the matrix amplification `π.matrixRep k`. -/
theorem matrixMultRep_quasiEquiv_matrixRep {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    QuasiEquiv (π.matrixMultRep k) (π.matrixRep k) := by
  rw [matrixMultRep_def]
  exact finInflation_quasiEquiv hk (π.matrixRep k)

/-- Non-vacuity witness: on $A = \mathbb{C}$, $k = 2$, and $H = \mathbb{C}^2$, there exists a
representation $\pi$ whose matrix amplification $\pi_{(2)}$ has a non-scalar operator in its
commutant. -/
theorem exists_matrixRep_commutant_nontrivial :
    ∃ (π : ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (S : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))),
      S ∈ (π.matrixRep 2).toNonUnitalStarAlgHom.commutant ∧ ∀ c : ℂ, S ≠ c • 1 := by
  let π : ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun c ↦ c • 1
      map_one' := by simp
      map_mul' := fun a b ↦ by ext x i; simp; ring
      map_zero' := by simp
      map_add' := fun a b ↦ by ext x i; simp [add_mul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun c ↦ by rw [star_smul, star_one] }
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (coordSingle 2 (0 : Fin 2)).comp (coordProj 2 (0 : Fin 2))
  have hP_comm : P ∈ π.toNonUnitalStarAlgHom.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro c
    ext x i
    change P ((c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) x) i =
      ((c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (P x)) i
    simp [P, coordSingle_apply, coordProj_apply]
  refine ⟨π, finDiagOp 2 P, (mem_commutant_matrixRep_iff (by norm_num)).mpr ⟨P, hP_comm, rfl⟩, ?_⟩
  intro c hc
  let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (1 : Fin 2) (1 : ℂ)
  have h0 := congrArg (fun F ↦ ((F (coordSingle 2 0 e₀)) 0) 0) hc
  have h1 := congrArg (fun F ↦ ((F (coordSingle 2 0 e₁)) 0) 1) hc
  have hc1 : (1 : ℂ) = c := by
    simpa [finDiagOp_apply, P, coordSingle_apply, coordProj_apply, e₀] using h0
  have hc0 : (0 : ℂ) = c := by
    simpa [finDiagOp_apply, P, coordSingle_apply, coordProj_apply, e₁] using h1
  exact one_ne_zero (hc1.trans hc0.symm)

end MatrixMult

end StarAlgHom
