module

public import PaperLib.Analysis.Matrix.SchattenLipschitz.ChannelPartialTrace
public import PaperLib.Analysis.Matrix.SchattenLipschitz.SymmetricProjector

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Symmetric-Subspace Partial Trace and Schatten `p`-Norm Lipschitz Bounds

For finite index sets `I`, `J` and copy count `t : ℕ`, this module defines the splitting equivalence
`Matrix.tensorProdSplit` and the bipartite `t`-copy right partial trace
`Matrix.symPartialTraceRight`, computes the exact partial trace of the bipartite symmetric
projector $\mathrm{Tr}_{J^t}(\Pi_{I \times J, t})$ together with its spectral bound
$\|\mathrm{Tr}_{J^t}(\Pi_{I \times J, t})\|_\infty \le D_{J,t} = \binom{|J|+t-1}{t}$, and
proves Rastegin's improved symmetric-subspace partial-trace Lipschitz inequality
$\|\mathrm{Tr}_{J^t}(O)\|_p \le D_{J,t}^{(p-1)/p}\|O\|_p$ for all $1 \le p < \infty$ and
$\|\mathrm{Tr}_{J^t}(O)\|_\infty \le D_{J,t}\|O\|_\infty$ for operators $O$ supported on
$\mathrm{Sym}_t(\mathbb{K}^{I \times J})$ ($\Pi_{I \times J, t} O = O$ and
$O \Pi_{I \times J, t} = O$), proved under standard Lean axioms.

## Main declarations

- `Matrix.tensorProdSplit`, `Matrix.symPartialTraceRight`,
  `Matrix.symPartialTraceRight_piKronecker`:
  tensor-copy index splitting, bipartite right partial trace over `Fin t → J`, and distribution over
  uniform Kronecker powers.
- `Matrix.symPartialTraceRight_symProjector_eq`,
  `Matrix.l2_opNorm_symPartialTraceRight_symProjector_le`,
  `Matrix.l2_opNorm_symPartialTraceRight_le`:
  exact permutation-sum formula and `p = ∞` spectral operator-norm Lipschitz bound for operators
  supported on the bipartite symmetric subspace.
- `Matrix.schattenNorm_symPartialTraceRight_le`:
  symmetric-subspace partial-trace Schatten `p`-norm Lipschitz inequality
  $\|\mathrm{Tr}_{J^t}(O)\|_p \le D_{J,t}^{(p-1)/p}\|O\|_p$ for all $1 \le p$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Kronecker Matrix.Norms.L2Operator InnerProductSpace
open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Bipartite symmetric partial trace and `p = ∞` operator-norm bound -/

section SymPartialTrace

variable {𝕜 I J : Type*}

/-- Canonical bijection splitting `Fin t → I × J` into `(Fin t → I) × (Fin t → J)`. -/
def tensorProdSplit (I J : Type*) (t : ℕ) :
    (Fin t → I × J) ≃ (Fin t → I) × (Fin t → J) where
  toFun f := (fun r ↦ (f r).1, fun r ↦ (f r).2)
  invFun p r := (p.1 r, p.2 r)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `Matrix.tensorProdSplit`. -/
theorem tensorProdSplit_def (I J : Type*) (t : ℕ) :
    tensorProdSplit I J t =
      { toFun := fun f ↦ (fun r ↦ (f r).1, fun r ↦ (f r).2)
        invFun := fun p r ↦ (p.1 r, p.2 r)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem tensorProdSplit_apply (I J : Type*) (t : ℕ) (f : Fin t → I × J) :
    tensorProdSplit I J t f = (fun r ↦ (f r).1, fun r ↦ (f r).2) := rfl

@[simp, grind =]
theorem tensorProdSplit_symm_apply (I J : Type*) (t : ℕ)
    (p : (Fin t → I) × (Fin t → J)) (r : Fin t) :
    (tensorProdSplit I J t).symm p r = (p.1 r, p.2 r) := rfl

/-- Partial trace over the `t`-fold second subsystem `Fin t → J` of a bipartite `t`-copy operator
`O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜`. -/
def symPartialTraceRight [Fintype J] [AddCommMonoid 𝕜] (t : ℕ)
    (O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    Matrix (Fin t → I) (Fin t → I) 𝕜 :=
  partialTraceRight (O.submatrix (tensorProdSplit I J t).symm (tensorProdSplit I J t).symm)

/-- Definitional expansion of `Matrix.symPartialTraceRight`. -/
theorem symPartialTraceRight_def [Fintype J] [AddCommMonoid 𝕜] (t : ℕ)
    (O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    symPartialTraceRight t O =
      partialTraceRight (O.submatrix (tensorProdSplit I J t).symm (tensorProdSplit I J t).symm) :=
  rfl

@[simp, grind =]
theorem symPartialTraceRight_apply [Fintype J] [AddCommMonoid 𝕜] (t : ℕ)
    (O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) (f₁ f₂ : Fin t → I) :
    symPartialTraceRight t O f₁ f₂ =
      ∑ g : Fin t → J, O (fun r ↦ (f₁ r, g r)) (fun r ↦ (f₂ r, g r)) := by
  simp only [symPartialTraceRight_def, partialTraceRight_apply, submatrix_apply]
  rfl

@[simp]
theorem symPartialTraceRight_zero [Fintype J] [AddCommMonoid 𝕜] (t : ℕ) :
    symPartialTraceRight t (0 : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) = 0 := by
  ext; simp

@[simp]
theorem symPartialTraceRight_add [Fintype J] [AddCommMonoid 𝕜] (t : ℕ)
    (O₁ O₂ : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    symPartialTraceRight t (O₁ + O₂) = symPartialTraceRight t O₁ + symPartialTraceRight t O₂ := by
  ext; simp [Finset.sum_add_distrib]

@[simp]
theorem symPartialTraceRight_sub [Fintype J] [AddCommGroup 𝕜] (t : ℕ)
    (O₁ O₂ : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    symPartialTraceRight t (O₁ - O₂) = symPartialTraceRight t O₁ - symPartialTraceRight t O₂ := by
  ext; simp [Finset.sum_sub_distrib]

@[simp]
theorem symPartialTraceRight_smul [Fintype J] [AddCommMonoid 𝕜] {α : Type*}
    [DistribSMul α 𝕜] (t : ℕ) (c : α) (O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    symPartialTraceRight t (c • O) = c • symPartialTraceRight t O := by
  ext; simp [Finset.smul_sum]

@[simp]
theorem symPartialTraceRight_conjTranspose [Fintype J] [AddCommMonoid 𝕜] [StarAddMonoid 𝕜]
    (t : ℕ) (O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    symPartialTraceRight t Oᴴ = (symPartialTraceRight t O)ᴴ := by
  ext; simp [star_sum]

@[simp]
theorem trace_symPartialTraceRight [Fintype I] [Fintype J] [AddCommMonoid 𝕜] (t : ℕ)
    (O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    (symPartialTraceRight t O).trace = O.trace := by
  rw [symPartialTraceRight_def, trace_partialTraceRight]
  simp only [trace, diag_apply, submatrix_apply]
  exact Fintype.sum_equiv (tensorProdSplit I J t).symm _ _ fun _ ↦ rfl

/-- `symPartialTraceRight` distributes across a uniform `t`-fold Kronecker power:
`Tr_{J^t}(Q^{⊗t}) = (Tr_J Q)^{⊗t}`. -/
@[simp]
theorem symPartialTraceRight_piKronecker [Fintype J] [CommSemiring 𝕜] (t : ℕ)
    (Q : Matrix (I × J) (I × J) 𝕜) :
    symPartialTraceRight t (piKronecker fun _ : Fin t ↦ Q) =
      piKronecker fun _ : Fin t ↦ partialTraceRight Q := by
  ext f₁ f₂
  simp only [symPartialTraceRight_apply, piKronecker_apply, partialTraceRight_apply]
  exact (Fintype.prod_sum fun r j ↦ Q (f₁ r, j) (f₂ r, j)).symm

section BipartiteProjector

variable [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] in
/-- Exact formula for the partial trace of `symProjector 𝕜 (I × J) t`:
`Tr_{J^t}(Π_{I×J, t}) = (t!)⁻¹ • ∑ σ, |{g : Fin t → J | g ∘ σ = g}| • P_σ^(I)`. -/
theorem symPartialTraceRight_symProjector_eq (t : ℕ) :
    symPartialTraceRight t (symProjector 𝕜 (I × J) t) =
      ((Nat.factorial t : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin t),
        ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : 𝕜) •
          permTensorMatrix (𝕜 := 𝕜) (I := I) t σ := by
  classical
  ext f₁ f₂
  simp only [symPartialTraceRight_apply, symProjector_def, Matrix.smul_apply, Matrix.sum_apply,
    permTensorMatrix_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hiff (g : Fin t → J) :
      ((fun r ↦ (f₁ r, g r)) ∘ ⇑σ = fun r ↦ (f₂ r, g r)) ↔
        (f₁ ∘ ⇑σ = f₂ ∧ g ∘ ⇑σ = g) := by
    simp [funext_iff, Prod.ext_iff, forall_and]
  by_cases hf : f₁ ∘ ⇑σ = f₂
  · simp [hiff, hf, Finset.sum_boole]
  · simp [hiff, hf]

/-- Spectral operator-norm bound for the partial trace of the bipartite symmetric projector:
`‖symPartialTraceRight t (symProjector 𝕜 (I × J) t)‖ ≤ ((Fintype.card J + t - 1).choose t : ℝ)`. -/
theorem l2_opNorm_symPartialTraceRight_symProjector_le (t : ℕ) :
    ‖symPartialTraceRight t (symProjector 𝕜 (I × J) t)‖ ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) := by
  classical
  rw [symPartialTraceRight_symProjector_eq]
  have htr_id :
      ((Nat.factorial t : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin t),
            ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : ℝ) =
        (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) := by
    have htr := congrArg RCLike.re (trace_symProjector (𝕜 := 𝕜) (I := J) t)
    have hlhs : RCLike.re (symProjector 𝕜 J t).trace =
        ((Nat.factorial t : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin t),
            ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : ℝ) := by
      rw [symProjector_def, trace_smul, trace_sum, smul_eq_mul, ← RCLike.ofReal_natCast,
        ← RCLike.ofReal_inv, RCLike.re_ofReal_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [trace, diag_apply, permTensorMatrix_apply, Finset.sum_boole, RCLike.natCast_re]
    have hrhs : RCLike.re (((Fintype.card J + t - 1).choose t : ℕ) : 𝕜) =
        (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) := by
      rw [← RCLike.ofReal_natCast, RCLike.ofReal_re]
    rw [hlhs, hrhs] at htr
    exact htr
  rw [← htr_id, norm_smul, norm_inv, RCLike.norm_natCast]
  calc ((Nat.factorial t : ℝ)⁻¹) *
        ‖∑ σ : Equiv.Perm (Fin t),
          ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : 𝕜) •
            permTensorMatrix (𝕜 := 𝕜) (I := I) t σ‖
      ≤ ((Nat.factorial t : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin t),
            ‖((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : 𝕜) •
              permTensorMatrix (𝕜 := 𝕜) (I := I) t σ‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ((Nat.factorial t : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin t),
            ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : ℝ) := by
        gcongr with σ _
        rw [norm_smul, RCLike.norm_natCast]
        calc ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : ℝ) *
              ‖permTensorMatrix (𝕜 := 𝕜) (I := I) t σ‖
            ≤ ((Finset.univ.filter fun g : Fin t → J ↦ g ∘ σ = g).card : ℝ) * 1 := by
              gcongr
              exact l2_opNorm_permTensorMatrix_le_one t σ
          _ = _ := mul_one _

private def symCompressedPartialTrace (t : ℕ)
    (X : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    Matrix (Fin t → I) (Fin t → I) 𝕜 :=
  symPartialTraceRight t (symProjector 𝕜 (I × J) t * X * symProjector 𝕜 (I × J) t)

private def coordEmbed (t : ℕ) (g : Fin t → J) :
    Matrix (Fin t → I × J) (Fin t → I) 𝕜 :=
  of fun p f ↦ if (fun r ↦ (f r, g r)) = p then 1 else 0

private lemma coordEmbed_conjTranspose_mul (t : ℕ) (g : Fin t → J) {N : Type*}
    (A : Matrix (Fin t → I × J) N 𝕜) (f : Fin t → I) (n : N) :
    ((coordEmbed (𝕜 := 𝕜) (I := I) t g)ᴴ * A) f n = A (fun r ↦ (f r, g r)) n := by
  classical
  simp only [Matrix.mul_apply, conjTranspose_apply, coordEmbed, of_apply]
  rw [Finset.sum_eq_single (fun r ↦ (f r, g r))]
  · simp
  · intro p _ hp; simp [hp.symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma mul_coordEmbed (t : ℕ) (g : Fin t → J) {N : Type*}
    (A : Matrix N (Fin t → I × J) 𝕜) (n : N) (f : Fin t → I) :
    (A * coordEmbed (𝕜 := 𝕜) (I := I) t g) n f = A n (fun r ↦ (f r, g r)) := by
  classical
  simp only [Matrix.mul_apply, coordEmbed, of_apply]
  rw [Finset.sum_eq_single (fun r ↦ (f r, g r))]
  · simp
  · intro p _ hp; simp [hp.symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma symCompressedPartialTrace_eq_sum (t : ℕ)
    (X : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    let M : (Fin t → J) → Matrix (Fin t → I) (Fin t → I × J) 𝕜 :=
      fun g ↦ (coordEmbed (𝕜 := 𝕜) (I := I) t g)ᴴ * symProjector 𝕜 (I × J) t
    symCompressedPartialTrace t X = ∑ g : Fin t → J, M g * X * (M g)ᴴ := by
  intro M
  ext f₁ f₂
  simp only [symCompressedPartialTrace, symPartialTraceRight_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hMg : M g * X * (M g)ᴴ =
      (coordEmbed (𝕜 := 𝕜) (I := I) t g)ᴴ *
        (symProjector 𝕜 (I × J) t * X * symProjector 𝕜 (I × J) t) *
        coordEmbed (𝕜 := 𝕜) (I := I) t g := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, symProjector_conjTranspose,
      Matrix.mul_assoc]
  rw [hMg, mul_coordEmbed, coordEmbed_conjTranspose_mul]

private lemma inner_toEuclideanLin_mul_conjTranspose_self {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b]
    (A : Matrix a b 𝕜) (x : EuclideanSpace 𝕜 a) :
    RCLike.re ⟪x, (A * Aᴴ).toEuclideanLin x⟫_𝕜 = ‖Aᴴ.toEuclideanLin x‖ ^ 2 := by
  classical
  have hadj : ⟪Aᴴ.toEuclideanLin x, Aᴴ.toEuclideanLin x⟫_𝕜 =
      ⟪x, (A * Aᴴ).toEuclideanLin x⟫_𝕜 := by
    have hcomp : (A * Aᴴ).toEuclideanLin = A.toEuclideanLin ∘ₗ Aᴴ.toEuclideanLin := by
      simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) A Aᴴ
    rw [hcomp, LinearMap.comp_apply]
    have h1 : A.toEuclideanLin = LinearMap.adjoint Aᴴ.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_conjTranspose]
    rw [h1, LinearMap.adjoint_inner_right]
  rw [← hadj, inner_self_eq_norm_sq]

private lemma norm_toEuclideanLin_le_l2_opNorm {a b : Type*}
    [Fintype a] [Fintype b] [DecidableEq b]
    (A : Matrix a b 𝕜) (y : EuclideanSpace 𝕜 b) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ :=
  A.l2_opNorm_mulVec y

private lemma l2_opNorm_symCompressedPartialTrace_le (t : ℕ)
    (X : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    ‖symCompressedPartialTrace t X‖ ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) * ‖X‖ := by
  let M : (Fin t → J) → Matrix (Fin t → I) (Fin t → I × J) 𝕜 :=
    fun g ↦ (coordEmbed (𝕜 := 𝕜) (I := I) t g)ᴴ * symProjector 𝕜 (I × J) t
  have hΦ_sum : symCompressedPartialTrace t X = ∑ g : Fin t → J, M g * X * (M g)ᴴ :=
    symCompressedPartialTrace_eq_sum t X
  have hΦ_one : ∑ g : Fin t → J, M g * (M g)ᴴ =
      symPartialTraceRight t (symProjector 𝕜 (I × J) t) := by
    have h1 := symCompressedPartialTrace_eq_sum (𝕜 := 𝕜) (I := I) (J := J) t 1
    simp only [symCompressedPartialTrace, Matrix.mul_one, symProjector_mul_self] at h1
    exact h1.symm
  let C : ℝ := (((Fintype.card J + t - 1).choose t : ℕ) : ℝ)
  have hC : ‖symPartialTraceRight t (symProjector 𝕜 (I × J) t)‖ ≤ C :=
    l2_opNorm_symPartialTraceRight_symProjector_le t
  have hquad (y : EuclideanSpace 𝕜 (Fin t → I)) :
      ∑ g : Fin t → J, ‖(M g)ᴴ.toEuclideanLin y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
    have hid : ∑ g : Fin t → J, ‖(M g)ᴴ.toEuclideanLin y‖ ^ 2 =
        RCLike.re ⟪y, (symPartialTraceRight t (symProjector 𝕜 (I × J) t)).toEuclideanLin y⟫_𝕜 := by
      simp_rw [← inner_toEuclideanLin_mul_conjTranspose_self]
      rw [← hΦ_one, map_sum, LinearMap.sum_apply, inner_sum, map_sum]
    rw [hid]
    calc RCLike.re ⟪y, (symPartialTraceRight t (symProjector 𝕜 (I × J) t)).toEuclideanLin y⟫_𝕜
        ≤ |RCLike.re ⟪y, (symPartialTraceRight t (symProjector 𝕜 (I × J) t)).toEuclideanLin y⟫_𝕜| :=
          le_abs_self _
      _ ≤ ‖⟪y, (symPartialTraceRight t (symProjector 𝕜 (I × J) t)).toEuclideanLin y⟫_𝕜‖ :=
          RCLike.abs_re_le_norm _
      _ ≤ ‖y‖ * ‖(symPartialTraceRight t (symProjector 𝕜 (I × J) t)).toEuclideanLin y‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖symPartialTraceRight t (symProjector 𝕜 (I × J) t)‖ * ‖y‖) := by
          gcongr
          exact norm_toEuclideanLin_le_l2_opNorm _ y
      _ ≤ ‖y‖ * (C * ‖y‖) := by gcongr
      _ = C * ‖y‖ ^ 2 := by ring
  have hinner_bound (x y : EuclideanSpace 𝕜 (Fin t → I)) :
      ‖⟪x, (symCompressedPartialTrace t X).toEuclideanLin y⟫_𝕜‖ ≤ C * ‖X‖ * ‖x‖ * ‖y‖ := by
    have hterm (g : Fin t → J) :
        ⟪x, (M g * X * (M g)ᴴ).toEuclideanLin y⟫_𝕜 =
          ⟪(M g)ᴴ.toEuclideanLin x, X.toEuclideanLin ((M g)ᴴ.toEuclideanLin y)⟫_𝕜 := by
      have hcomp : (M g * X * (M g)ᴴ).toEuclideanLin =
          (M g).toEuclideanLin ∘ₗ (X.toEuclideanLin ∘ₗ (M g)ᴴ.toEuclideanLin) := by
        have h1 : (M g * X * (M g)ᴴ).toEuclideanLin =
            (M g * X).toEuclideanLin ∘ₗ (M g)ᴴ.toEuclideanLin := by
          simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) (M g * X) (M g)ᴴ
        have h2 : (M g * X).toEuclideanLin = (M g).toEuclideanLin ∘ₗ X.toEuclideanLin := by
          simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) (M g) X
        rw [h1, h2, LinearMap.comp_assoc]
      rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply]
      have hadj : (M g).toEuclideanLin = LinearMap.adjoint (M g)ᴴ.toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_conjTranspose]
      rw [hadj, LinearMap.adjoint_inner_right]
    have hsum_eq : ⟪x, (symCompressedPartialTrace t X).toEuclideanLin y⟫_𝕜 =
        ∑ g : Fin t → J,
          ⟪(M g)ᴴ.toEuclideanLin x, X.toEuclideanLin ((M g)ᴴ.toEuclideanLin y)⟫_𝕜 := by
      rw [hΦ_sum, map_sum, LinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun g _ ↦ hterm g
    have hle_sum : ‖⟪x, (symCompressedPartialTrace t X).toEuclideanLin y⟫_𝕜‖ ≤
        ‖X‖ * ∑ g : Fin t → J, ‖(M g)ᴴ.toEuclideanLin x‖ * ‖(M g)ᴴ.toEuclideanLin y‖ := by
      rw [hsum_eq, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
      calc ‖⟪(M g)ᴴ.toEuclideanLin x, X.toEuclideanLin ((M g)ᴴ.toEuclideanLin y)⟫_𝕜‖
          ≤ ‖(M g)ᴴ.toEuclideanLin x‖ * ‖X.toEuclideanLin ((M g)ᴴ.toEuclideanLin y)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖(M g)ᴴ.toEuclideanLin x‖ * (‖X‖ * ‖(M g)ᴴ.toEuclideanLin y‖) := by
            gcongr
            exact norm_toEuclideanLin_le_l2_opNorm X ((M g)ᴴ.toEuclideanLin y)
        _ = ‖X‖ * (‖(M g)ᴴ.toEuclideanLin x‖ * ‖(M g)ᴴ.toEuclideanLin y‖) := by ring
    have hsq : ‖⟪x, (symCompressedPartialTrace t X).toEuclideanLin y⟫_𝕜‖ ^ 2 ≤
        (C * ‖X‖ * ‖x‖ * ‖y‖) ^ 2 := by
      calc ‖⟪x, (symCompressedPartialTrace t X).toEuclideanLin y⟫_𝕜‖ ^ 2
          ≤ (‖X‖ * ∑ g : Fin t → J,
              ‖(M g)ᴴ.toEuclideanLin x‖ * ‖(M g)ᴴ.toEuclideanLin y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle_sum 2
        _ = ‖X‖ ^ 2 * (∑ g : Fin t → J,
              ‖(M g)ᴴ.toEuclideanLin x‖ * ‖(M g)ᴴ.toEuclideanLin y‖) ^ 2 := by ring
        _ ≤ ‖X‖ ^ 2 * ((∑ g : Fin t → J, ‖(M g)ᴴ.toEuclideanLin x‖ ^ 2) *
              (∑ g : Fin t → J, ‖(M g)ᴴ.toEuclideanLin y‖ ^ 2)) := by
            gcongr
            exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ ‖X‖ ^ 2 * ((C * ‖x‖ ^ 2) * (C * ‖y‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact mul_le_mul (hquad x) (hquad y)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (C * ‖X‖ * ‖x‖ * ‖y‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  change ‖(symCompressedPartialTrace t X).toEuclideanLin y‖ ≤ C * ‖X‖ * ‖y‖
  set v : EuclideanSpace 𝕜 (Fin t → I) := (symCompressedPartialTrace t X).toEuclideanLin y
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · rw [← hv0]; positivity
  · have hvsq : ‖v‖ ^ 2 ≤ (C * ‖X‖ * ‖y‖) * ‖v‖ := by
      calc ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_𝕜 := (inner_self_eq_norm_sq v).symm
        _ ≤ |RCLike.re ⟪v, v⟫_𝕜| := le_abs_self _
        _ ≤ ‖⟪v, v⟫_𝕜‖ := RCLike.abs_re_le_norm _
        _ ≤ C * ‖X‖ * ‖v‖ * ‖y‖ := hinner_bound v y
        _ = (C * ‖X‖ * ‖y‖) * ‖v‖ := by ring
    rw [sq] at hvsq
    exact le_of_mul_le_mul_right hvsq hvpos

/-- Spectral operator-norm (`p = ∞`) Lipschitz bound for the partial trace of an operator supported
on the bipartite symmetric subspace:
`‖symPartialTraceRight t O‖ ≤ ((Fintype.card J + t - 1).choose t : ℝ) * ‖O‖`. -/
theorem l2_opNorm_symPartialTraceRight_le {t : ℕ}
    {O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜}
    (hleft : symProjector 𝕜 (I × J) t * O = O)
    (hright : O * symProjector 𝕜 (I × J) t = O) :
    ‖symPartialTraceRight t O‖ ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) * ‖O‖ := by
  have hcomp : symCompressedPartialTrace t O = symPartialTraceRight t O := by
    rw [symCompressedPartialTrace, hleft, hright]
  rw [← hcomp]
  exact l2_opNorm_symCompressedPartialTrace_le t O

/-! ### 2. Schatten `p`-norm Lipschitz bound via dyadic interpolation and duality -/

end BipartiteProjector

section SchattenInterpolation

open Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜]

private def tensorLiftLeft (I J : Type*) [DecidableEq J] (t : ℕ)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    Matrix (Fin t → I × J) (Fin t → I × J) 𝕜 :=
  (Z ⊗ₖ (1 : Matrix (Fin t → J) (Fin t → J) 𝕜)).submatrix
    (tensorProdSplit I J t) (tensorProdSplit I J t)

private def symCompressor (I J : Type*) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (t : ℕ) (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    Matrix (Fin t → I × J) (Fin t → I × J) 𝕜 :=
  symProjector 𝕜 (I × J) t * tensorLiftLeft I J t Z * symProjector 𝕜 (I × J) t

private def rectLiftLeft {α : Type*} (I J : Type*) [DecidableEq J] (t : ℕ)
    (A : Matrix (Fin t → I) α 𝕜) :
    Matrix (Fin t → I × J) (α × (Fin t → J)) 𝕜 :=
  (A ⊗ₖ (1 : Matrix (Fin t → J) (Fin t → J) 𝕜)).submatrix
    (tensorProdSplit I J t) (Equiv.refl _)

private def rectLiftRight {α : Type*} (I J : Type*) [DecidableEq J] (t : ℕ)
    (B : Matrix α (Fin t → I) 𝕜) :
    Matrix (α × (Fin t → J)) (Fin t → I × J) 𝕜 :=
  (B ⊗ₖ (1 : Matrix (Fin t → J) (Fin t → J) 𝕜)).submatrix
    (Equiv.refl _) (tensorProdSplit I J t)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [Fintype J] in
private lemma tensorLiftLeft_conjTranspose (t : ℕ)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    (tensorLiftLeft I J t Z)ᴴ = tensorLiftLeft I J t Zᴴ := by
  ext p q
  simp only [conjTranspose_apply, tensorLiftLeft, submatrix_apply, tensorProdSplit_apply,
    kronecker_apply, Matrix.one_apply, star_mul']
  by_cases h : (fun r ↦ (q r).2) = fun r ↦ (p r).2
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [DecidableEq I] in
private lemma tensorLiftLeft_mul (t : ℕ)
    (Z₁ Z₂ : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    tensorLiftLeft I J t Z₁ * tensorLiftLeft I J t Z₂ = tensorLiftLeft I J t (Z₁ * Z₂) := by
  classical
  rw [tensorLiftLeft, tensorLiftLeft, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
  rfl

private lemma posSemidef_symCompressor (t : ℕ)
    {M : Matrix (Fin t → I) (Fin t → I) 𝕜} (hM : M.PosSemidef) :
    (symCompressor I J t M).PosSemidef := by
  have hL : (tensorLiftLeft I J t M).PosSemidef := by
    rw [tensorLiftLeft, posSemidef_submatrix_equiv]
    exact hM.kronecker PosSemidef.one
  have h1 := hL.mul_mul_conjTranspose_same (symProjector 𝕜 (I × J) t)
  rwa [symProjector_conjTranspose] at h1

omit [Fintype I] [DecidableEq I] [Fintype J] in
private lemma rectLiftLeft_conjTranspose {α : Type*} (t : ℕ)
    (A : Matrix (Fin t → I) α 𝕜) :
    (rectLiftLeft I J t A)ᴴ = rectLiftRight I J t Aᴴ := by
  rw [rectLiftLeft, rectLiftRight]
  ext p q
  change ((A ⊗ₖ (1 : Matrix (Fin t → J) (Fin t → J) 𝕜))ᴴ) p (tensorProdSplit I J t q) = _
  rw [conjTranspose_kronecker, conjTranspose_one]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] in
private lemma rectLiftRight_conjTranspose {α : Type*} (t : ℕ)
    (B : Matrix α (Fin t → I) 𝕜) :
    (rectLiftRight I J t B)ᴴ = rectLiftLeft I J t Bᴴ := by
  rw [rectLiftLeft, rectLiftRight]
  ext p q
  change ((B ⊗ₖ (1 : Matrix (Fin t → J) (Fin t → J) 𝕜))ᴴ) (tensorProdSplit I J t p) q = _
  rw [conjTranspose_kronecker, conjTranspose_one]
  rfl

omit [Fintype I] [DecidableEq I] in
private lemma rectLiftLeft_mul_rectLiftRight {α : Type*} [Fintype α] (t : ℕ)
    (A : Matrix (Fin t → I) α 𝕜) (B : Matrix α (Fin t → I) 𝕜) :
    rectLiftLeft I J t A * rectLiftRight I J t B = tensorLiftLeft I J t (A * B) := by
  rw [rectLiftLeft, rectLiftRight, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
  rfl

private lemma symCompressor_mul_eq {α : Type*} [Fintype α] (t : ℕ)
    (A : Matrix (Fin t → I) α 𝕜) (B : Matrix α (Fin t → I) 𝕜) :
    (symProjector 𝕜 (I × J) t * rectLiftLeft I J t A) *
        (rectLiftRight I J t B * symProjector 𝕜 (I × J) t) =
      symCompressor I J t (A * B) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rectLiftLeft I J t A), rectLiftLeft_mul_rectLiftRight]
  rw [symCompressor, Matrix.mul_assoc]

private lemma symCompressor_conjTranspose_self_left {α : Type*} [Fintype α] (t : ℕ)
    (A : Matrix (Fin t → I) α 𝕜) :
    (symProjector 𝕜 (I × J) t * rectLiftLeft I J t A) *
        (symProjector 𝕜 (I × J) t * rectLiftLeft I J t A)ᴴ =
      symCompressor I J t (A * Aᴴ) := by
  rw [conjTranspose_mul, symProjector_conjTranspose, rectLiftLeft_conjTranspose]
  exact symCompressor_mul_eq t A Aᴴ

private lemma symCompressor_conjTranspose_self_right {α : Type*} [Fintype α] (t : ℕ)
    (B : Matrix α (Fin t → I) 𝕜) :
    (rectLiftRight I J t B * symProjector 𝕜 (I × J) t)ᴴ *
        (rectLiftRight I J t B * symProjector 𝕜 (I × J) t) =
      symCompressor I J t (Bᴴ * B) := by
  rw [conjTranspose_mul, symProjector_conjTranspose, rectLiftRight_conjTranspose]
  exact symCompressor_mul_eq t Bᴴ B

private lemma trace_symCompressedPartialTrace_mul (t : ℕ)
    (X : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    (symCompressedPartialTrace t X * Z).trace = (X * symCompressor I J t Z).trace := by
  rw [symCompressedPartialTrace, symPartialTraceRight_def, trace_partialTraceRight_mul]
  have hZ : (Z ⊗ₖ (1 : Matrix (Fin t → J) (Fin t → J) 𝕜)) =
      (tensorLiftLeft I J t Z).submatrix (tensorProdSplit I J t).symm
        (tensorProdSplit I J t).symm := by
    ext ⟨f₁, g₁⟩ ⟨f₂, g₂⟩
    simp [tensorLiftLeft]
  rw [hZ, submatrix_mul_equiv]
  have htr_sub :
      (((symProjector 𝕜 (I × J) t * X * symProjector 𝕜 (I × J) t) *
        tensorLiftLeft I J t Z).submatrix
          (tensorProdSplit I J t).symm (tensorProdSplit I J t).symm).trace =
        ((symProjector 𝕜 (I × J) t * X * symProjector 𝕜 (I × J) t) *
          tensorLiftLeft I J t Z).trace := by
    simp only [trace, diag_apply, submatrix_apply]
    exact Fintype.sum_equiv (tensorProdSplit I J t).symm _ _ fun _ ↦ rfl
  rw [htr_sub]
  calc ((symProjector 𝕜 (I × J) t * X * symProjector 𝕜 (I × J) t) *
        tensorLiftLeft I J t Z).trace
      = (symProjector 𝕜 (I × J) t *
          (X * (symProjector 𝕜 (I × J) t * tensorLiftLeft I J t Z))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((X * (symProjector 𝕜 (I × J) t * tensorLiftLeft I J t Z)) *
          symProjector 𝕜 (I × J) t).trace := trace_mul_comm _ _
    _ = (X * symCompressor I J t Z).trace := by
          simp only [symCompressor, Matrix.mul_assoc]

private lemma l2_opNorm_tensorLiftLeft_le (t : ℕ)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    ‖tensorLiftLeft I J t Z‖ ≤ ‖Z‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun x ↦ ?_
  change ‖(tensorLiftLeft I J t Z).toEuclideanLin x‖ ≤ ‖Z‖ * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow]
  let col : (Fin t → J) → EuclideanSpace 𝕜 (Fin t → I) :=
    fun g ↦ WithLp.toLp 2 fun f ↦ x (fun r ↦ (f r, g r))
  have hnorm_x : ‖x‖ ^ 2 = ∑ g : Fin t → J, ‖col g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (tensorProdSplit I J t).symm,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have happly (f : Fin t → I) (g : Fin t → J) :
      ((tensorLiftLeft I J t Z).toEuclideanLin x) (fun r ↦ (f r, g r)) =
        (Z.toEuclideanLin (col g)) f := by
    simp only [toLpLin_apply, mulVec, dotProduct]
    rw [← Equiv.sum_comp (tensorProdSplit I J t).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g)]
    · have hs : (tensorProdSplit I J t).symm (f', g) = fun r ↦ (f' r, g r) := rfl
      rw [hs]
      simp [tensorLiftLeft, col]
    · intro g' _ hgg'
      simp [tensorLiftLeft, Ne.symm hgg']
  have hnorm_zx :
      ‖(tensorLiftLeft I J t Z).toEuclideanLin x‖ ^ 2 =
        ∑ g : Fin t → J, ‖Z.toEuclideanLin (col g)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (tensorProdSplit I J t).symm,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hp : (tensorProdSplit I J t).symm (f, g) = fun r ↦ (f r, g r) := rfl
    rw [hp, happly f g]
  rw [hnorm_zx, hnorm_x, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  have hle : ‖Z.toEuclideanLin (col g)‖ ≤ ‖Z‖ * ‖col g‖ :=
    norm_toEuclideanLin_le_l2_opNorm Z (col g)
  simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle

private lemma l2_opNorm_symCompressor_le (t : ℕ)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    ‖symCompressor I J t Z‖ ≤ ‖Z‖ := by
  rw [symCompressor]
  calc ‖symProjector 𝕜 (I × J) t * tensorLiftLeft I J t Z * symProjector 𝕜 (I × J) t‖
      ≤ ‖symProjector 𝕜 (I × J) t * tensorLiftLeft I J t Z‖ *
          ‖symProjector 𝕜 (I × J) t‖ := l2_opNorm_mul _ _
    _ ≤ (‖symProjector 𝕜 (I × J) t‖ * ‖tensorLiftLeft I J t Z‖) *
          ‖symProjector 𝕜 (I × J) t‖ := by
        gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * ‖Z‖) * 1 := by
        have hP := l2_opNorm_symProjector_le_one (𝕜 := 𝕜) (I := I × J) t
        have hL := l2_opNorm_tensorLiftLeft_le (I := I) (J := J) t Z
        exact mul_le_mul (mul_le_mul hP hL (norm_nonneg _) zero_le_one) hP
          (norm_nonneg _) (by positivity)
    _ = ‖Z‖ := by ring

private lemma schattenNorm_diagonal_rpow {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℝ} (v : α → ℝ) (hv : ∀ i, 0 ≤ v i) :
    schattenNorm q (diagonal (RCLike.ofReal ∘ v) : Matrix α α 𝕜) =
      (∑ i : α, v i ^ q) ^ (1 / q) := by
  have hpsd : (diagonal (RCLike.ofReal ∘ v) : Matrix α α 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by simp [hv i]
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd,
    CFC.rpow_eq_cfc_real hpsd.nonneg, cfc_diagonal_ofReal v fun x : ℝ ↦ x ^ q,
    trace_diagonal, map_sum]
  simp

private lemma diagonal_ofReal_mul_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℝ) :
    (diagonal (RCLike.ofReal ∘ f) : Matrix α α 𝕜) * diagonal (RCLike.ofReal ∘ g) =
      diagonal (RCLike.ofReal ∘ fun i ↦ f i * g i) := by
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [RCLike.ofReal_mul]
  · simp [hij]

private lemma diagonal_ofReal_conjTranspose {α : Type*} [DecidableEq α]
    (f : α → ℝ) :
    (diagonal (RCLike.ofReal ∘ f) : Matrix α α 𝕜)ᴴ = diagonal (RCLike.ofReal ∘ f) := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma exists_svd_factorization (t : ℕ)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    ∃ (W U : Matrix.unitaryGroup (Fin t → I) 𝕜) (s : (Fin t → I) → ℝ),
      (∀ i, 0 ≤ s i) ∧
      Z = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (U : Matrix _ _ 𝕜)ᴴ ∧
      (∀ q : ℝ, 0 < q → schattenNorm q Z = (∑ i, s i ^ q) ^ (1 / q)) := by
  let e := Fintype.equivFin (Fin t → I)
  let Z₀ := Z.submatrix e.symm e.symm
  obtain ⟨U₀, V₀, hZ₀⟩ := exists_unitary_mul_diagonal_mul_unitary Z₀
  let W : Matrix.unitaryGroup (Fin t → I) 𝕜 :=
    ⟨(U₀ : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr U₀.2⟩
  let V₁ : Matrix.unitaryGroup (Fin t → I) 𝕜 :=
    ⟨(V₀ : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr V₀.2⟩
  let U : Matrix.unitaryGroup (Fin t → I) 𝕜 := star V₁
  let s : (Fin t → I) → ℝ := fun x ↦ (toEuclideanLin Z₀).singularValues (e x)
  have hs : ∀ x, 0 ≤ s x := fun x ↦ (toEuclideanLin Z₀).singularValues_nonneg (e x)
  have hU_conj : (U : Matrix (Fin t → I) (Fin t → I) 𝕜)ᴴ =
      (V₀ : Matrix _ _ 𝕜).submatrix e e := by
    dsimp only [U]
    rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hZ : Z = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (U : Matrix _ _ 𝕜)ᴴ := by
    have hdiag : diagonal (RCLike.ofReal ∘ s) =
        (diagonal (fun i : Fin (Fintype.card (Fin t → I)) ↦
          ((toEuclideanLin Z₀).singularValues i : 𝕜))).submatrix e e := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [s]
      · simp [hab, e.injective.ne hab]
    rw [hU_conj, hdiag]
    dsimp only [W]
    rw [submatrix_mul_equiv, submatrix_mul_equiv, ← hZ₀,
      submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  refine ⟨W, U, s, hs, hZ, fun q _ ↦ ?_⟩
  conv_lhs => rw [hZ]
  rw [← star_eq_conjTranspose, ← Unitary.coe_star, schattenNorm_mul_unitary,
    schattenNorm_unitary_mul]
  exact schattenNorm_diagonal_rpow s hs

private lemma schattenNorm_one_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {Y : Matrix α α 𝕜} (hY : Y.PosSemidef) :
    schattenNorm 1 Y = RCLike.re Y.trace := by
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hY, CFC.rpow_one Y hY.nonneg,
    one_div_one, Real.rpow_one]

private lemma re_trace_symCompressor (t : ℕ)
    (M : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    RCLike.re (symCompressor I J t M).trace =
      RCLike.re (symPartialTraceRight t (symProjector 𝕜 (I × J) t) * M).trace := by
  have h1 := trace_symCompressedPartialTrace_mul (𝕜 := 𝕜) (I := I) (J := J) t 1 M
  simp only [Matrix.one_mul] at h1
  have hcp : symCompressedPartialTrace t (1 : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) =
      symPartialTraceRight t (symProjector 𝕜 (I × J) t) := by
    rw [symCompressedPartialTrace, Matrix.mul_one, symProjector_mul_self]
  rw [hcp] at h1
  exact (congrArg RCLike.re h1).symm

private lemma schattenNorm_symCompressor_one_pos (t : ℕ)
    {M : Matrix (Fin t → I) (Fin t → I) 𝕜} (hM : M.PosSemidef) :
    schattenNorm 1 (symCompressor I J t M) ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) * schattenNorm 1 M := by
  rw [schattenNorm_one_of_posSemidef (posSemidef_symCompressor t hM), re_trace_symCompressor]
  calc RCLike.re (symPartialTraceRight t (symProjector 𝕜 (I × J) t) * M).trace
      ≤ |RCLike.re (symPartialTraceRight t (symProjector 𝕜 (I × J) t) * M).trace| :=
        le_abs_self _
    _ ≤ ‖(symPartialTraceRight t (symProjector 𝕜 (I × J) t) * M).trace‖ :=
        RCLike.abs_re_le_norm _
    _ ≤ schattenNorm 1 (symPartialTraceRight t (symProjector 𝕜 (I × J) t) * M) :=
        norm_trace_le_schattenNorm_one _
    _ ≤ ‖symPartialTraceRight t (symProjector 𝕜 (I × J) t)‖ * schattenNorm 1 M :=
        (schattenNorm_mul_le_min le_rfl _ _).trans (min_le_right _ _)
    _ ≤ (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) * schattenNorm 1 M :=
        mul_le_mul_of_nonneg_right
          (l2_opNorm_symPartialTraceRight_symProjector_le (𝕜 := 𝕜) (I := I) (J := J) t)
          (schattenNorm_nonneg 1 M)

private lemma schattenNorm_symCompressor_one_of_fac (t : ℕ)
    (Z A B : Matrix (Fin t → I) (Fin t → I) 𝕜)
    (hAB : A * B = Z)
    (hAA_psd : (A * Aᴴ).PosSemidef) (hBB_psd : (Bᴴ * B).PosSemidef)
    (hAA_norm : schattenNorm 1 (A * Aᴴ) = schattenNorm 1 Z)
    (hBB_norm : schattenNorm 1 (Bᴴ * B) = schattenNorm 1 Z) :
    schattenNorm 1 (symCompressor I J t Z) ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) * schattenNorm 1 Z := by
  let C : ℝ := (((Fintype.card J + t - 1).choose t : ℕ) : ℝ)
  let P := symProjector 𝕜 (I × J) t * rectLiftLeft I J t A
  let Q := rectLiftRight I J t B * symProjector 𝕜 (I × J) t
  have hPQ : symCompressor I J t Z = P * Q := by
    rw [← hAB]
    exact (symCompressor_mul_eq t A B).symm
  have hP_id : P * Pᴴ = symCompressor I J t (A * Aᴴ) :=
    symCompressor_conjTranspose_self_left t A
  have hQ_id : Qᴴ * Q = symCompressor I J t (Bᴴ * B) :=
    symCompressor_conjTranspose_self_right t B
  have hP_sq : schattenNorm 2 P ^ 2 ≤ C * schattenNorm 1 Z := by
    have h2 : (2 : ℝ) * 1 = 2 := by ring
    calc schattenNorm 2 P ^ 2
        = schattenNorm (2 * 1) P ^ 2 := by rw [h2]
      _ = schattenNorm 1 (P * Pᴴ) :=
          schattenNorm_two_mul_sq_eq_mul_conjTranspose zero_lt_one P
      _ = schattenNorm 1 (symCompressor I J t (A * Aᴴ)) := by rw [hP_id]
      _ ≤ C * schattenNorm 1 (A * Aᴴ) := schattenNorm_symCompressor_one_pos t hAA_psd
      _ = C * schattenNorm 1 Z := by rw [hAA_norm]
  have hQ_sq : schattenNorm 2 Q ^ 2 ≤ C * schattenNorm 1 Z := by
    have h2 : (2 : ℝ) * 1 = 2 := by ring
    calc schattenNorm 2 Q ^ 2
        = schattenNorm (2 * 1) Q ^ 2 := by rw [h2]
      _ = schattenNorm 1 (Qᴴ * Q) :=
          schattenNorm_two_mul_sq_eq_conjTranspose_mul zero_lt_one Q
      _ = schattenNorm 1 (symCompressor I J t (Bᴴ * B)) := by rw [hQ_id]
      _ ≤ C * schattenNorm 1 (Bᴴ * B) := schattenNorm_symCompressor_one_pos t hBB_psd
      _ = C * schattenNorm 1 Z := by rw [hBB_norm]
  have hCZ : 0 ≤ C * schattenNorm 1 Z :=
    mul_nonneg (Nat.cast_nonneg _) (schattenNorm_nonneg 1 Z)
  have hP_le : schattenNorm 2 P ≤ Real.sqrt (C * schattenNorm 1 Z) :=
    Real.le_sqrt_of_sq_le hP_sq
  have hQ_le : schattenNorm 2 Q ≤ Real.sqrt (C * schattenNorm 1 Z) :=
    Real.le_sqrt_of_sq_le hQ_sq
  calc schattenNorm 1 (symCompressor I J t Z)
      = schattenNorm 1 (P * Q) := by rw [hPQ]
    _ ≤ schattenNorm 2 P * schattenNorm 2 Q :=
        schattenNorm_one_mul_le one_le_two one_le_two (by norm_num) P Q
    _ ≤ Real.sqrt (C * schattenNorm 1 Z) * Real.sqrt (C * schattenNorm 1 Z) :=
        mul_le_mul hP_le hQ_le (schattenNorm_nonneg 2 Q) (Real.sqrt_nonneg _)
    _ = C * schattenNorm 1 Z := Real.mul_self_sqrt hCZ

private lemma schattenNorm_symCompressor_one (t : ℕ)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    schattenNorm 1 (symCompressor I J t Z) ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) * schattenNorm 1 Z := by
  obtain ⟨W, U, s, hs, hZ, hnorm⟩ := exists_svd_factorization t Z
  let A : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
    (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i))
  let B : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
    diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) * (U : Matrix _ _ 𝕜)ᴴ
  have hsqrt : (fun i ↦ Real.sqrt (s i) * Real.sqrt (s i)) = s :=
    funext fun i ↦ Real.mul_self_sqrt (hs i)
  have hAB : A * B = Z := by
    rw [hZ]
    calc (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) *
          (diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) * (U : Matrix _ _ 𝕜)ᴴ)
        = (W : Matrix _ _ 𝕜) * (diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) *
            diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i))) * (U : Matrix _ _ 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (U : Matrix _ _ 𝕜)ᴴ := by
          rw [diagonal_ofReal_mul_diagonal_ofReal, hsqrt]
  have hAA : A * Aᴴ = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) *
      (W : Matrix _ _ 𝕜)ᴴ := by
    calc (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) *
          ((W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)))ᴴ
        = (W : Matrix _ _ 𝕜) * (diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) *
            (diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)))ᴴ) * (W : Matrix _ _ 𝕜)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (W : Matrix _ _ 𝕜)ᴴ := by
          rw [diagonal_ofReal_conjTranspose, diagonal_ofReal_mul_diagonal_ofReal, hsqrt]
  have hBB : Bᴴ * B = (U : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) *
      (U : Matrix _ _ 𝕜)ᴴ := by
    calc (diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) * (U : Matrix _ _ 𝕜)ᴴ)ᴴ *
          (diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)) * (U : Matrix _ _ 𝕜)ᴴ)
        = (U : Matrix _ _ 𝕜) * ((diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i)))ᴴ *
            diagonal (RCLike.ofReal ∘ fun i ↦ Real.sqrt (s i))) * (U : Matrix _ _ 𝕜)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (U : Matrix _ _ 𝕜)ᴴ := by
          rw [diagonal_ofReal_conjTranspose, diagonal_ofReal_mul_diagonal_ofReal, hsqrt]
  have hAA_psd : (A * Aᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using PosSemidef.one.mul_mul_conjTranspose_same A
  have hBB_psd : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  have hAA_norm : schattenNorm 1 (A * Aᴴ) = schattenNorm 1 Z := by
    rw [hAA, ← star_eq_conjTranspose, ← Unitary.coe_star, schattenNorm_mul_unitary,
      schattenNorm_unitary_mul, schattenNorm_diagonal_rpow s hs, hnorm 1 zero_lt_one]
  have hBB_norm : schattenNorm 1 (Bᴴ * B) = schattenNorm 1 Z := by
    rw [hBB, ← star_eq_conjTranspose, ← Unitary.coe_star, schattenNorm_mul_unitary,
      schattenNorm_unitary_mul, schattenNorm_diagonal_rpow s hs, hnorm 1 zero_lt_one]
  exact schattenNorm_symCompressor_one_of_fac t Z A B hAB hAA_psd hBB_psd hAA_norm hBB_norm

private lemma schattenNorm_symCompressor_doubling (t : ℕ) {C r : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 < r)
    (hrec : ∀ M : Matrix (Fin t → I) (Fin t → I) 𝕜,
      schattenNorm (1 / r) (symCompressor I J t M) ≤
        C ^ r * schattenNorm (1 / r) M)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    schattenNorm (1 / (r / 2)) (symCompressor I J t Z) ≤
      C ^ (r / 2) * schattenNorm (1 / (r / 2)) Z := by
  let q₀ : ℝ := 1 / r
  have hq₀ : 0 < q₀ := one_div_pos.mpr hr0
  have h1r : 1 / (r / 2) = 2 * q₀ := by
    dsimp only [q₀]; ring
  rw [h1r]
  have hloewner (x : EuclideanSpace 𝕜 (Fin t → I × J)) :
      RCLike.re ⟪((symCompressor I J t Z)ᴴ *
        symCompressor I J t Z).toEuclideanLin x, x⟫_𝕜 ≤
      RCLike.re ⟪(symCompressor I J t (Zᴴ * Z)).toEuclideanLin x, x⟫_𝕜 := by
    let Psym := symProjector 𝕜 (I × J) t
    let L := tensorLiftLeft I J t Z
    let y : EuclideanSpace 𝕜 (Fin t → I × J) := Psym.toEuclideanLin x
    have hadj_P : Psym.toEuclideanLin = LinearMap.adjoint Psym.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, symProjector_conjTranspose]
    have hcomp_S : (symCompressor I J t Z).toEuclideanLin x =
        Psym.toEuclideanLin (L.toEuclideanLin y) := by
      have h1 : (symCompressor I J t Z).toEuclideanLin =
          Psym.toEuclideanLin ∘ₗ (L.toEuclideanLin ∘ₗ Psym.toEuclideanLin) := by
        have hS1 : (Psym * L * Psym).toEuclideanLin =
            (Psym * L).toEuclideanLin ∘ₗ Psym.toEuclideanLin := by
          simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) (Psym * L) Psym
        have hS2 : (Psym * L).toEuclideanLin = Psym.toEuclideanLin ∘ₗ L.toEuclideanLin := by
          simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Psym L
        rw [symCompressor, hS1, hS2, LinearMap.comp_assoc]
      rw [h1, LinearMap.comp_apply, LinearMap.comp_apply]
    have hlhs :
        RCLike.re ⟪((symCompressor I J t Z)ᴴ *
          symCompressor I J t Z).toEuclideanLin x, x⟫_𝕜 =
          ‖Psym.toEuclideanLin (L.toEuclideanLin y)‖ ^ 2 := by
      have hmul : ((symCompressor I J t Z)ᴴ *
          symCompressor I J t Z).toEuclideanLin =
          LinearMap.adjoint (symCompressor I J t Z).toEuclideanLin ∘ₗ
            (symCompressor I J t Z).toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint]
        simpa only [toEuclideanLin] using
          toLpLin_mul_same (p := 2) (symCompressor I J t Z)ᴴ
            (symCompressor I J t Z)
      rw [hmul, LinearMap.comp_apply, LinearMap.adjoint_inner_left, hcomp_S,
        inner_self_eq_norm_sq]
    have hrhs :
        RCLike.re ⟪(symCompressor I J t (Zᴴ * Z)).toEuclideanLin x, x⟫_𝕜 =
          ‖L.toEuclideanLin y‖ ^ 2 := by
      have hmul_comp : (symCompressor I J t (Zᴴ * Z)).toEuclideanLin =
          Psym.toEuclideanLin ∘ₗ ((Lᴴ * L).toEuclideanLin ∘ₗ Psym.toEuclideanLin) := by
        have hLL : Lᴴ * L = tensorLiftLeft I J t (Zᴴ * Z) := by
          rw [tensorLiftLeft_conjTranspose, tensorLiftLeft_mul]
        rw [symCompressor, ← hLL]
        have hS1 : (Psym * (Lᴴ * L) * Psym).toEuclideanLin =
            (Psym * (Lᴴ * L)).toEuclideanLin ∘ₗ Psym.toEuclideanLin := by
          simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) (Psym * (Lᴴ * L)) Psym
        have hS2 : (Psym * (Lᴴ * L)).toEuclideanLin =
            Psym.toEuclideanLin ∘ₗ (Lᴴ * L).toEuclideanLin := by
          simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Psym (Lᴴ * L)
        rw [hS1, hS2, LinearMap.comp_assoc]
      have hLL_comp : (Lᴴ * L).toEuclideanLin =
          LinearMap.adjoint L.toEuclideanLin ∘ₗ L.toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint]
        simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Lᴴ L
      rw [hmul_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        hadj_P, LinearMap.adjoint_inner_left, ← hadj_P, hLL_comp,
        LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    rw [hlhs, hrhs]
    have hP_le : ‖Psym.toEuclideanLin (L.toEuclideanLin y)‖ ≤ ‖L.toEuclideanLin y‖ := by
      calc ‖Psym.toEuclideanLin (L.toEuclideanLin y)‖
          ≤ ‖Psym‖ * ‖L.toEuclideanLin y‖ := norm_toEuclideanLin_le_l2_opNorm Psym _
        _ ≤ 1 * ‖L.toEuclideanLin y‖ := by
            gcongr; exact l2_opNorm_symProjector_le_one t
        _ = ‖L.toEuclideanLin y‖ := one_mul _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hP_le
  have hsq :
      schattenNorm (2 * q₀) (symCompressor I J t Z) ^ 2 ≤
        (C ^ (r / 2) * schattenNorm (2 * q₀) Z) ^ 2 := by
    calc schattenNorm (2 * q₀) (symCompressor I J t Z) ^ 2
        = schattenNorm q₀ ((symCompressor I J t Z)ᴴ *
            symCompressor I J t Z) :=
          schattenNorm_two_mul_sq_eq_conjTranspose_mul hq₀ _
      _ ≤ schattenNorm q₀ (symCompressor I J t (Zᴴ * Z)) :=
          schattenNorm_le_of_posSemidef_le hq₀ (posSemidef_conjTranspose_mul_self _)
            (posSemidef_symCompressor t (posSemidef_conjTranspose_mul_self Z)) hloewner
      _ ≤ C ^ r * schattenNorm q₀ (Zᴴ * Z) := hrec (Zᴴ * Z)
      _ = C ^ r * schattenNorm (2 * q₀) Z ^ 2 := by
          rw [schattenNorm_two_mul_sq_eq_conjTranspose_mul hq₀ Z]
      _ = (C ^ (r / 2) * schattenNorm (2 * q₀) Z) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (C ^ (r / 2)), Nat.cast_ofNat,
            ← Real.rpow_mul hC, div_mul_cancel₀ _ two_ne_zero]
  exact (sq_le_sq₀ (schattenNorm_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg hC _) (schattenNorm_nonneg _ _))).mp hsq

private lemma schattenNorm_symCompressor_midpoint (t : ℕ) {C r₀ r₁ : ℝ}
    (hC : 0 ≤ C) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hr₁ : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (h0 : ∀ M : Matrix (Fin t → I) (Fin t → I) 𝕜,
      schattenNorm (1 / r₀) (symCompressor I J t M) ≤
        C ^ r₀ * schattenNorm (1 / r₀) M)
    (h1 : ∀ M : Matrix (Fin t → I) (Fin t → I) 𝕜,
      schattenNorm (1 / r₁) (symCompressor I J t M) ≤
        C ^ r₁ * schattenNorm (1 / r₁) M)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    schattenNorm (1 / ((r₀ + r₁) / 2)) (symCompressor I J t Z) ≤
      C ^ ((r₀ + r₁) / 2) * schattenNorm (1 / ((r₀ + r₁) / 2)) Z := by
  obtain ⟨W, U, s, hs, hZ, hnorm⟩ := exists_svd_factorization t Z
  let r : ℝ := (r₀ + r₁) / 2
  let q₀ : ℝ := 1 / r₀
  let q₁ : ℝ := 1 / r₁
  let q : ℝ := 1 / r
  let α : ℝ := r₀ / (r₀ + r₁)
  let β : ℝ := r₁ / (r₀ + r₁)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by dsimp only [r]; linarith
  have hq₀_1 : 1 ≤ q₀ := one_le_one_div hr₀ hr₀1
  have hq₁_1 : 1 ≤ q₁ := one_le_one_div hr₁ hr₁1
  have hq_1 : 1 ≤ q := one_le_one_div hr_pos hr_le
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans_le hq₀_1
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁_1
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_1
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hsum_pos : r₀ + r₁ ≠ 0 := by linarith
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hsum_pos]
  have hinv_add : 1 / (2 * q₀) + 1 / (2 * q₁) = 1 / q := by
    dsimp only [q₀, q₁, q, r]; field_simp
  let A : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
    (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α)
  let B : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
    diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β) * (U : Matrix _ _ 𝕜)ᴴ
  have hAB_fun : (fun i ↦ s i ^ α * s i ^ β) = s := by
    funext i
    rcases eq_or_lt_of_le (hs i) with hsi0 | hsipos
    · rw [← hsi0, Real.zero_rpow hα_pos.ne', Real.zero_rpow hβ_pos.ne', mul_zero]
    · rw [← Real.rpow_add hsipos, hαβ, Real.rpow_one]
  have hA_sq_fun : (fun i ↦ s i ^ α * s i ^ α) = fun i ↦ s i ^ (2 * α) := by
    funext i
    rcases eq_or_lt_of_le (hs i) with hsi0 | hsipos
    · rw [← hsi0, Real.zero_rpow hα_pos.ne', Real.zero_rpow (by positivity), mul_zero]
    · rw [← Real.rpow_add hsipos, ← two_mul]
  have hB_sq_fun : (fun i ↦ s i ^ β * s i ^ β) = fun i ↦ s i ^ (2 * β) := by
    funext i
    rcases eq_or_lt_of_le (hs i) with hsi0 | hsipos
    · rw [← hsi0, Real.zero_rpow hβ_pos.ne', Real.zero_rpow (by positivity), mul_zero]
    · rw [← Real.rpow_add hsipos, ← two_mul]
  have hAB : A * B = Z := by
    rw [hZ]
    calc (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α) *
          (diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β) * (U : Matrix _ _ 𝕜)ᴴ)
        = (W : Matrix _ _ 𝕜) * (diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α) *
            diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β)) * (U : Matrix _ _ 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (U : Matrix _ _ 𝕜)ᴴ := by
          rw [diagonal_ofReal_mul_diagonal_ofReal, hAB_fun]
  have hAA_norm : schattenNorm q₀ (A * Aᴴ) = schattenNorm q Z ^ (2 * α) := by
    have hAA : A * Aᴴ = (W : Matrix _ _ 𝕜) *
        diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ (2 * α)) * (W : Matrix _ _ 𝕜)ᴴ := by
      calc (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α) *
            ((W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α))ᴴ
          = (W : Matrix _ _ 𝕜) * (diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α) *
              (diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ α))ᴴ) * (W : Matrix _ _ 𝕜)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ (2 * α)) *
              (W : Matrix _ _ 𝕜)ᴴ := by
            rw [diagonal_ofReal_conjTranspose, diagonal_ofReal_mul_diagonal_ofReal, hA_sq_fun]
    rw [hAA, ← star_eq_conjTranspose, ← Unitary.coe_star, schattenNorm_mul_unitary,
      schattenNorm_unitary_mul,
      schattenNorm_diagonal_rpow _ (fun i ↦ Real.rpow_nonneg (hs i) _)]
    have hterm : ∑ i, (s i ^ (2 * α)) ^ q₀ = ∑ i, s i ^ q := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hs i)]
      congr 1
      dsimp only [α, q₀, q, r]
      field_simp [hr₀.ne', hsum_pos]
    rw [hterm, hnorm q hq_pos]
    set S := ∑ i, s i ^ q
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hs i) q
    rw [← Real.rpow_mul hS0]
    congr 1
    dsimp only [q₀, q, r, α]
    field_simp [hr₀.ne', hsum_pos]
  have hBB_norm : schattenNorm q₁ (Bᴴ * B) = schattenNorm q Z ^ (2 * β) := by
    have hBB : Bᴴ * B = (U : Matrix _ _ 𝕜) *
        diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ (2 * β)) * (U : Matrix _ _ 𝕜)ᴴ := by
      calc (diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β) * (U : Matrix _ _ 𝕜)ᴴ)ᴴ *
            (diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β) * (U : Matrix _ _ 𝕜)ᴴ)
          = (U : Matrix _ _ 𝕜) * ((diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β))ᴴ *
              diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ β)) * (U : Matrix _ _ 𝕜)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (U : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ (2 * β)) *
              (U : Matrix _ _ 𝕜)ᴴ := by
            rw [diagonal_ofReal_conjTranspose, diagonal_ofReal_mul_diagonal_ofReal, hB_sq_fun]
    rw [hBB, ← star_eq_conjTranspose, ← Unitary.coe_star, schattenNorm_mul_unitary,
      schattenNorm_unitary_mul,
      schattenNorm_diagonal_rpow _ (fun i ↦ Real.rpow_nonneg (hs i) _)]
    have hterm : ∑ i, (s i ^ (2 * β)) ^ q₁ = ∑ i, s i ^ q := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hs i)]
      congr 1
      dsimp only [β, q₁, q, r]
      field_simp [hr₁.ne', hsum_pos]
    rw [hterm, hnorm q hq_pos]
    set S := ∑ i, s i ^ q
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hs i) q
    rw [← Real.rpow_mul hS0]
    congr 1
    dsimp only [q₁, q, r, β]
    field_simp [hr₁.ne', hsum_pos]
  let P := symProjector 𝕜 (I × J) t * rectLiftLeft I J t A
  let Q := rectLiftRight I J t B * symProjector 𝕜 (I × J) t
  have hPQ : symCompressor I J t Z = P * Q := by
    rw [← hAB]
    exact (symCompressor_mul_eq t A B).symm
  have hP_rhs_nn : 0 ≤ C ^ (r₀ / 2) * schattenNorm q Z ^ α :=
    mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg (schattenNorm_nonneg q Z) _)
  have hQ_rhs_nn : 0 ≤ C ^ (r₁ / 2) * schattenNorm q Z ^ β :=
    mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg (schattenNorm_nonneg q Z) _)
  have hP_sq : schattenNorm (2 * q₀) P ^ 2 ≤ (C ^ (r₀ / 2) * schattenNorm q Z ^ α) ^ 2 := by
    calc schattenNorm (2 * q₀) P ^ 2
        = schattenNorm q₀ (P * Pᴴ) :=
          schattenNorm_two_mul_sq_eq_mul_conjTranspose hq₀_pos P
      _ = schattenNorm q₀ (symCompressor I J t (A * Aᴴ)) := by
          rw [symCompressor_conjTranspose_self_left]
      _ ≤ C ^ r₀ * schattenNorm q₀ (A * Aᴴ) := h0 (A * Aᴴ)
      _ = C ^ r₀ * schattenNorm q Z ^ (2 * α) := by rw [hAA_norm]
      _ = (C ^ (r₀ / 2) * schattenNorm q Z ^ α) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (C ^ (r₀ / 2)),
            ← Real.rpow_natCast (schattenNorm q Z ^ α), Nat.cast_ofNat,
            ← Real.rpow_mul hC, ← Real.rpow_mul (schattenNorm_nonneg q Z),
            div_mul_cancel₀ _ two_ne_zero, mul_comm α 2]
  have hQ_sq : schattenNorm (2 * q₁) Q ^ 2 ≤ (C ^ (r₁ / 2) * schattenNorm q Z ^ β) ^ 2 := by
    calc schattenNorm (2 * q₁) Q ^ 2
        = schattenNorm q₁ (Qᴴ * Q) :=
          schattenNorm_two_mul_sq_eq_conjTranspose_mul hq₁_pos Q
      _ = schattenNorm q₁ (symCompressor I J t (Bᴴ * B)) := by
          rw [symCompressor_conjTranspose_self_right]
      _ ≤ C ^ r₁ * schattenNorm q₁ (Bᴴ * B) := h1 (Bᴴ * B)
      _ = C ^ r₁ * schattenNorm q Z ^ (2 * β) := by rw [hBB_norm]
      _ = (C ^ (r₁ / 2) * schattenNorm q Z ^ β) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (C ^ (r₁ / 2)),
            ← Real.rpow_natCast (schattenNorm q Z ^ β), Nat.cast_ofNat,
            ← Real.rpow_mul hC, ← Real.rpow_mul (schattenNorm_nonneg q Z),
            div_mul_cancel₀ _ two_ne_zero, mul_comm β 2]
  have hP_le : schattenNorm (2 * q₀) P ≤ C ^ (r₀ / 2) * schattenNorm q Z ^ α :=
    (sq_le_sq₀ (schattenNorm_nonneg _ _) hP_rhs_nn).mp hP_sq
  have hQ_le : schattenNorm (2 * q₁) Q ≤ C ^ (r₁ / 2) * schattenNorm q Z ^ β :=
    (sq_le_sq₀ (schattenNorm_nonneg _ _) hQ_rhs_nn).mp hQ_sq
  calc schattenNorm q (symCompressor I J t Z)
      = schattenNorm q (P * Q) := by rw [hPQ]
    _ ≤ schattenNorm (2 * q₀) P * schattenNorm (2 * q₁) Q :=
        schattenNorm_mul_le_of_inv_add_inv (by linarith) (by linarith) hq_1 hinv_add P Q
    _ ≤ (C ^ (r₀ / 2) * schattenNorm q Z ^ α) * (C ^ (r₁ / 2) * schattenNorm q Z ^ β) :=
        mul_le_mul hP_le hQ_le (schattenNorm_nonneg _ _) hP_rhs_nn
    _ = (C ^ (r₀ / 2) * C ^ (r₁ / 2)) * (schattenNorm q Z ^ α * schattenNorm q Z ^ β) := by
        ring
    _ = C ^ r * schattenNorm q Z := by
        have hC_pow : C ^ (r₀ / 2) * C ^ (r₁ / 2) = C ^ r := by
          rcases eq_or_lt_of_le hC with rfl | hCpos
          · rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
              Real.zero_rpow hr_pos.ne', mul_zero]
          · rw [← Real.rpow_add hCpos]; congr 1; dsimp only [r]; ring
        have hZ_pow : schattenNorm q Z ^ α * schattenNorm q Z ^ β = schattenNorm q Z := by
          rcases eq_or_lt_of_le (schattenNorm_nonneg q Z) with hZ0 | hZpos
          · rw [← hZ0, Real.zero_rpow hα_pos.ne', Real.zero_rpow hβ_pos.ne', mul_zero]
          · rw [← Real.rpow_add hZpos, hαβ, Real.rpow_one]
        rw [hC_pow, hZ_pow]

private lemma schattenNorm_symCompressor_dyadic (t : ℕ) (n m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ 2 ^ n) (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    let C : ℝ := (((Fintype.card J + t - 1).choose t : ℕ) : ℝ)
    let r : ℝ := (m : ℝ) / (2 : ℝ) ^ n
    schattenNorm (1 / r) (symCompressor I J t Z) ≤
      C ^ r * schattenNorm (1 / r) Z := by
  intro C
  induction n generalizing m Z with
  | zero =>
    have hm_eq : m = 1 := by omega
    subst hm_eq
    simpa [C] using schattenNorm_symCompressor_one (I := I) (J := J) t Z
  | succ n ih =>
    have hC0 : 0 ≤ C := Nat.cast_nonneg _
    by_cases hm_one : m = 1
    · subst hm_one
      have hdiv : ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = ((1 : ℝ) / (2 : ℝ) ^ n) / 2 := by
        rw [Nat.cast_one, pow_succ]; ring
      dsimp only
      rw [hdiv]
      exact schattenNorm_symCompressor_doubling t hC0 (by positivity)
        (fun M ↦ by simpa using ih 1 le_rfl Nat.one_le_two_pow M) Z
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk1 : 1 ≤ k := by omega
        have hk_le : k ≤ 2 ^ n := by
          have : 2 * k ≤ 2 * 2 ^ n := by rw [← pow_succ']; omega
          omega
        have hdiv : (m : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
          subst hk
          rw [Nat.cast_add, pow_succ]
          ring
        dsimp only
        rw [hdiv]
        exact ih k hk1 hk_le Z
      · have hk1 : 1 ≤ k := by omega
        have hk_le : k + 1 ≤ 2 ^ n := by
          have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
          omega
        have hk_le' : k ≤ 2 ^ n := Nat.le_trans (Nat.le_succ k) hk_le
        let r₀ : ℝ := (k : ℝ) / (2 : ℝ) ^ n
        let r₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hr₀_pos : 0 < r₀ := by positivity
        have hr₀_le : r₀ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hk_le'
        have hr₁_pos : 0 < r₁ := by positivity
        have hr₁_le : r₁ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast hk_le
        have hmid : (m : ℝ) / (2 : ℝ) ^ (n + 1) = (r₀ + r₁) / 2 := by
          subst hk
          dsimp only [r₀, r₁]
          push_cast
          rw [pow_succ]
          ring
        dsimp only
        rw [hmid]
        exact schattenNorm_symCompressor_midpoint t hC0 hr₀_pos hr₀_le hr₁_pos hr₁_le
          (fun M ↦ ih k hk1 hk_le' M)
          (fun M ↦ ih (k + 1) (Nat.le_add_left 1 k) hk_le M) Z

private lemma schattenNorm_symCompressor_le (t : ℕ) [Nonempty (Fin t → J)]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (Z : Matrix (Fin t → I) (Fin t → I) 𝕜) :
    let C : ℝ := (((Fintype.card J + t - 1).choose t : ℕ) : ℝ)
    schattenNorm (1 / r) (symCompressor I J t Z) ≤
      C ^ r * schattenNorm (1 / r) Z := by
  intro C
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact_mod_cast Nat.choose_pos (by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · omega
      · have hJ : 0 < Fintype.card J := by
          have : Nonempty J := ⟨Classical.arbitrary (Fin t → J) ⟨0, ht⟩⟩
          exact Fintype.card_pos
        omega)
  let m : ℕ → ℕ := fun n ↦ Nat.ceil (r * (2 : ℝ) ^ n)
  let d : ℕ → ℝ := fun n ↦ (m n : ℝ) / (2 : ℝ) ^ n
  have hm_bounds (n : ℕ) : 1 ≤ m n ∧ m n ≤ 2 ^ n := by
    refine ⟨Nat.ceil_pos.mpr (by positivity), ?_⟩
    rw [Nat.ceil_le]
    calc r * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := by gcongr
      _ = ((2 ^ n : ℕ) : ℝ) := by simp
  have hd_tendsto : Tendsto d atTop (𝓝 r) := by
    have hhalf : Tendsto (fun n : ℕ ↦ r + (1 / 2 : ℝ) ^ n) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [add_zero] at hhalf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf ?_ ?_
    · intro n
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    · intro n
      rw [div_le_iff₀ (by positivity), add_mul, div_pow, one_pow,
        div_mul_cancel₀ _ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
  have hinv_cont (A : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
      ContinuousAt (fun x : ℝ ↦ schattenNorm (1 / x) A) r := by
    have hco : ContinuousOn (fun x : ℝ ↦ schattenNorm (1 / x) A) (Set.Ioi 0) :=
      (continuousOn_schattenNorm A).comp
        (continuousOn_const.div continuousOn_id fun x (hx : 0 < x) ↦ hx.ne')
        (fun x (hx : 0 < x) ↦ one_div_pos.mpr hx)
    exact hco.continuousAt (isOpen_Ioi.mem_nhds hr0)
  have hinv_cont_Z : ContinuousAt (fun x : ℝ ↦ schattenNorm (1 / x) Z) r := by
    have hco : ContinuousOn (fun x : ℝ ↦ schattenNorm (1 / x) Z) (Set.Ioi 0) :=
      (continuousOn_schattenNorm Z).comp
        (continuousOn_const.div continuousOn_id fun x (hx : 0 < x) ↦ hx.ne')
        (fun x (hx : 0 < x) ↦ one_div_pos.mpr hx)
    exact hco.continuousAt (isOpen_Ioi.mem_nhds hr0)
  have hrhs_cont : ContinuousAt (fun x : ℝ ↦ C ^ x * schattenNorm (1 / x) Z) r :=
    (Real.continuousAt_const_rpow hC_pos.ne').mul hinv_cont_Z
  exact le_of_tendsto_of_tendsto'
    ((hinv_cont (symCompressor I J t Z)).tendsto.comp hd_tendsto)
    (hrhs_cont.tendsto.comp hd_tendsto)
    fun n ↦ schattenNorm_symCompressor_dyadic t n (m n) (hm_bounds n).1 (hm_bounds n).2 Z

private lemma schattenNorm_symCompressedPartialTrace_le (t : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (X : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜) :
    schattenNorm p (symCompressedPartialTrace t X) ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) ^ ((p - 1) / p) *
        schattenNorm p X := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty (Fin t → I) with hI | hI
  · rw [Subsingleton.elim (symCompressedPartialTrace t X) 0, schattenNorm_zero hp0]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg p X)
  rcases isEmpty_or_nonempty (Fin t → J) with hJ | hJ
  · have hX0 : X = 0 := by
      ext f
      exact (IsEmpty.false (fun r ↦ (f r).2)).elim
    simp [hX0, symCompressedPartialTrace, hp0]
  let C : ℝ := (((Fintype.card J + t - 1).choose t : ℕ) : ℝ)
  let M : Matrix (Fin t → I) (Fin t → I) 𝕜 := symCompressedPartialTrace t X
  obtain ⟨W, U, s, hs, hM, hnorm⟩ := exists_svd_factorization t M
  let D : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
    diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ (p - 1))
  let Z : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
    (U : Matrix _ _ 𝕜) * D * (W : Matrix _ _ 𝕜)ᴴ
  have htr : (M * Z).trace = ((schattenNorm p M ^ p : ℝ) : 𝕜) := by
    have hMZ : M * Z =
        (W : Matrix _ _ 𝕜) * (diagonal (RCLike.ofReal ∘ s) * D) * (W : Matrix _ _ 𝕜)ᴴ := by
      rw [hM]
      dsimp only [Z]
      calc (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) * (U : Matrix _ _ 𝕜)ᴴ *
            ((U : Matrix _ _ 𝕜) * D * (W : Matrix _ _ 𝕜)ᴴ)
          = (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ s) *
              ((U : Matrix _ _ 𝕜)ᴴ * (U : Matrix _ _ 𝕜)) * D * (W : Matrix _ _ 𝕜)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = (W : Matrix _ _ 𝕜) * (diagonal (RCLike.ofReal ∘ s) * D) *
              (W : Matrix _ _ 𝕜)ᴴ := by
            rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have hsp_fun : (fun i ↦ s i * s i ^ (p - 1)) = fun i ↦ s i ^ p := by
      funext i
      rcases eq_or_lt_of_le (hs i) with hsi0 | hsipos
      · rw [← hsi0, zero_mul, Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_one_add' hsipos.le (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
    have hdiag : diagonal (RCLike.ofReal ∘ s) * D =
        diagonal (RCLike.ofReal ∘ fun i ↦ s i ^ p) := by
      dsimp only [D]
      rw [diagonal_ofReal_mul_diagonal_ofReal, hsp_fun]
    rw [hMZ, hdiag, trace_mul_cycle, ← star_eq_conjTranspose, Unitary.coe_star_mul_self,
      Matrix.one_mul, trace_diagonal]
    simp only [Function.comp_apply, ← RCLike.ofReal_sum]
    congr 1
    rw [hnorm p hp0]
    have hS0 : 0 ≤ ∑ i : Fin t → I, s i ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hs i) p
    rw [← Real.rpow_mul hS0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have htr_re : schattenNorm p M ^ p = RCLike.re (X * symCompressor I J t Z).trace := by
    have h1 := congrArg RCLike.re htr
    rw [RCLike.ofReal_re, trace_symCompressedPartialTrace_mul] at h1
    exact h1.symm
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hD1 : D = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [D, Matrix.one_apply, hij]
    have hZ_norm : ‖Z‖ ≤ 1 := by
      have hZ1 : Z = (U : Matrix (Fin t → I) (Fin t → I) 𝕜) *
          (W : Matrix (Fin t → I) (Fin t → I) 𝕜)ᴴ := by
        simp [Z, hD1]
      have hU1 : ‖(U : Matrix (Fin t → I) (Fin t → I) 𝕜)‖ ≤ 1 := by
        have hsq : ‖(U : Matrix (Fin t → I) (Fin t → I) 𝕜)‖ ^ 2 ≤ 1 := by
          rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
            Unitary.coe_star_mul_self]
          exact l2_opNorm_one_le
        nlinarith [norm_nonneg (U : Matrix (Fin t → I) (Fin t → I) 𝕜)]
      have hW1 : ‖(W : Matrix (Fin t → I) (Fin t → I) 𝕜)ᴴ‖ ≤ 1 := by
        rw [l2_opNorm_conjTranspose]
        have hsq : ‖(W : Matrix (Fin t → I) (Fin t → I) 𝕜)‖ ^ 2 ≤ 1 := by
          rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
            Unitary.coe_star_mul_self]
          exact l2_opNorm_one_le
        nlinarith [norm_nonneg (W : Matrix (Fin t → I) (Fin t → I) 𝕜)]
      rw [hZ1]
      calc ‖(U : Matrix (Fin t → I) (Fin t → I) 𝕜) *
            (W : Matrix (Fin t → I) (Fin t → I) 𝕜)ᴴ‖
          ≤ ‖(U : Matrix (Fin t → I) (Fin t → I) 𝕜)‖ *
              ‖(W : Matrix (Fin t → I) (Fin t → I) 𝕜)ᴴ‖ := l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hU1 hW1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hcomp_norm : ‖symCompressor I J t Z‖ ≤ 1 :=
      (l2_opNorm_symCompressor_le t Z).trans hZ_norm
    calc schattenNorm 1 M
        = schattenNorm 1 M ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = RCLike.re (X * symCompressor I J t Z).trace := htr_re
      _ ≤ |RCLike.re (X * symCompressor I J t Z).trace| := le_abs_self _
      _ ≤ ‖(X * symCompressor I J t Z).trace‖ := RCLike.abs_re_le_norm _
      _ ≤ schattenNorm 1 (X * symCompressor I J t Z) := norm_trace_le_schattenNorm_one _
      _ ≤ schattenNorm 1 X * ‖symCompressor I J t Z‖ :=
          schattenNorm_mul_le_mul_l2_opNorm zero_lt_one X _
      _ ≤ schattenNorm 1 X * 1 := mul_le_mul_of_nonneg_left hcomp_norm (schattenNorm_nonneg 1 X)
      _ = C ^ ((1 - 1 : ℝ) / 1) * schattenNorm 1 X := by simp
  · let q : ℝ := p / (p - 1)
    let r : ℝ := (p - 1) / p
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hq1 : 1 ≤ q := (one_le_div hp_sub).mpr (by linarith)
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hr0 : 0 < r := div_pos hp_sub hp0
    have hr1 : r ≤ 1 := (div_le_one hp0).mpr (by linarith)
    have h1r : 1 / r = q := by
      dsimp only [r, q]; rw [one_div_div]
    have hpq : 1 / p + 1 / q = 1 := by
      dsimp only [q]
      field_simp [hp0.ne', hp_sub.ne']
      ring
    have hZ_norm : schattenNorm q Z = schattenNorm p M ^ (p - 1) := by
      dsimp only [Z, D]
      rw [← star_eq_conjTranspose, ← Unitary.coe_star, schattenNorm_mul_unitary,
        schattenNorm_unitary_mul,
        schattenNorm_diagonal_rpow _ (fun i ↦ Real.rpow_nonneg (hs i) _)]
      have hterm : ∑ i : Fin t → I, (s i ^ (p - 1)) ^ q = ∑ i : Fin t → I, s i ^ p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (hs i)]
        congr 1
        dsimp only [q]
        field_simp [hp_sub.ne']
      rw [hterm, hnorm p hp0]
      set S := ∑ i : Fin t → I, s i ^ p
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hs i) p
      rw [← Real.rpow_mul hS0]
      congr 1
      dsimp only [q]
      field_simp [hp0.ne', hp_sub.ne']
    have hcomp_le :
        schattenNorm q (symCompressor I J t Z) ≤ C ^ r * schattenNorm q Z := by
      rw [← h1r]
      exact schattenNorm_symCompressor_le t hr0 hr1 Z
    have hmain : schattenNorm p M ^ p ≤ C ^ r * schattenNorm p X * schattenNorm p M ^ (p - 1) := by
      calc schattenNorm p M ^ p
          = RCLike.re (X * symCompressor I J t Z).trace := htr_re
        _ ≤ |RCLike.re (X * symCompressor I J t Z).trace| := le_abs_self _
        _ ≤ schattenNorm p X * schattenNorm q (symCompressor I J t Z) :=
            abs_re_trace_mul_le_schattenNorm hp hq1 hpq X _
        _ ≤ schattenNorm p X * (C ^ r * schattenNorm q Z) :=
            mul_le_mul_of_nonneg_left hcomp_le (schattenNorm_nonneg p X)
        _ = C ^ r * schattenNorm p X * schattenNorm p M ^ (p - 1) := by
            rw [hZ_norm]; ring
    rcases eq_or_lt_of_le (schattenNorm_nonneg p M) with hM0 | hMpos
    · rw [← hM0]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg p X)
    · have hMp1_pos : 0 < schattenNorm p M ^ (p - 1) := Real.rpow_pos_of_pos hMpos (p - 1)
      have hMp_eq : schattenNorm p M ^ p = schattenNorm p M * schattenNorm p M ^ (p - 1) := by
        rw [← Real.rpow_one_add' hMpos.le (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
      rw [hMp_eq] at hmain
      exact le_of_mul_le_mul_right hmain hMp1_pos

/-- Rastegin's symmetric-subspace partial-trace Lipschitz inequality: if `O` is two-sidedly
supported on the bipartite symmetric subspace (`Π * O = O` and `O * Π = O`), then for `1 ≤ p`:
`‖symPartialTraceRight t O‖_p ≤ ((Fintype.card J + t - 1).choose t : ℝ) ^ ((p - 1) / p) * ‖O‖_p`. -/
theorem schattenNorm_symPartialTraceRight_le {t : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {O : Matrix (Fin t → I × J) (Fin t → I × J) 𝕜}
    (hleft : symProjector 𝕜 (I × J) t * O = O)
    (hright : O * symProjector 𝕜 (I × J) t = O) :
    schattenNorm p (symPartialTraceRight t O) ≤
      (((Fintype.card J + t - 1).choose t : ℕ) : ℝ) ^ ((p - 1) / p) * schattenNorm p O := by
  have hcomp : symCompressedPartialTrace t O = symPartialTraceRight t O := by
    rw [symCompressedPartialTrace, hleft, hright]
  rw [← hcomp]
  exact schattenNorm_symCompressedPartialTrace_le t hp O

end SchattenInterpolation

end SymPartialTrace

end Matrix
