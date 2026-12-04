module

public import PaperLib.Analysis.OperatorAlgebras.WoronowiczHaar
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Woronowicz Peter–Weyl Representation Theory and Kac–Schur Orthogonality

This module establishes Woronowicz's Peter–Weyl representation theory for compact matrix quantum
group C*-algebras `(A, u)`:

1. **Adjoint slice symmetry, Schur's lemma, and complete reducibility (Peter–Weyl Part 1)**:
   proves `(corepSliceOp φ v)† = corepSliceOp (antipodeConjDual φ) v`, deduces orthogonal-complement
   stability of corepresentation-invariant subspaces, establishes Schur's lemma over `ℂ`, and proves
   that every finite-dimensional unitary corepresentation is unitarily conjugate over `ℂ` to a block
   direct sum of irreducible unitary corepresentations (`exists_unitary_blockDiag_irreducible`).
2. **Kac–Schur orthogonality and Peter–Weyl Parts 2–4**: constructs the Haar intertwiners
   `M^{(p,q)}_{a,r} = ∫_G v_{ap} w_{rq}^*`, proves Kac–Schur matrix-coefficient orthogonality
   `∫_G v_{ij} v_{kl}^* = δ_{ik} δ_{jl} / dim(v)` and `dim_ℂ 𝒞(v) = dim(v)^2`, embeds every
   irreducible corepresentation into a colored tensor power `u^{⊗ c}`
   (`exists_coloredTensor_embedding_of_irreducible`), deduces automatic algebraic regularity
   `v_{ij} ∈ W.coordAlgebra` (`corep_mem_coordAlgebra`), establishes the decomposition of
   `W.coordAlgebra` into irreducible coefficient spaces, and proves character orthonormality.

## Main declarations

- `CStarAlgebra.WoronowiczAlgebra.IsCorepInvariant`,
  `CStarAlgebra.WoronowiczAlgebra.IsIrreducibleCorep`,
  `CStarAlgebra.WoronowiczAlgebra.Intertwines`,
  `CStarAlgebra.WoronowiczAlgebra.AreEquivalentCoreps`,
  `CStarAlgebra.WoronowiczAlgebra.intertwines_eq_zero_or_bijective`,
  `CStarAlgebra.WoronowiczAlgebra.intertwines_self_eq_smul_id`,
  `CStarAlgebra.WoronowiczAlgebra.exists_unitary_blockDiag_irreducible`: Schur's lemma and complete
  reducibility of finite-dimensional corepresentations.
- `CStarAlgebra.WoronowiczAlgebra.haarState_irreducible_mul_star_of_not_equiv`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_irreducible_mul_star_self`,
  `CStarAlgebra.WoronowiczAlgebra.finrank_coeffSubmodule_eq_sq`,
  `CStarAlgebra.WoronowiczAlgebra.exists_coloredTensor_embedding_of_irreducible`,
  `CStarAlgebra.WoronowiczAlgebra.corep_mem_coordAlgebra`,
  `CStarAlgebra.WoronowiczAlgebra.span_irreducible_coeffSubmodule_eq_coordAlgebra`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_corepChar_mul_star_self`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_corepChar_mul_star_of_not_equiv`: Kac–Schur
  orthogonality and Peter–Weyl Parts 2–4.
-/

@[expose] public section

open Filter Function Set Topology
open scoped CStarAlgebra InnerProductSpace Matrix

namespace CStarAlgebra.WoronowiczAlgebra

universe u

variable {N : ℕ} (W : WoronowiczAlgebra.{u} N)

/-! ### 1. Adjoint slice symmetry, Schur's lemma, and complete reducibility -/

section CompleteReducibility

/-- Continuous linear functionals in `StrongDual ℂ W.A` separate points of `W.A`. -/
theorem eq_of_forall_strongDual_eq {a b : W.A}
    (h : ∀ φ : StrongDual ℂ W.A, φ a = φ b) : a = b := by
  by_contra hab
  have hnorm : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ (a - b) hnorm
  have hg0 : g (a - b) = 0 := by rw [map_sub, h g, sub_self]
  exact hnorm (Complex.ofReal_eq_zero.mp (hg.symm.trans hg0))

/-- Antipode-conjugate dual functional `φ̃(a) = conj (φ (S (a*)))` on `W.A`. -/
noncomputable def antipodeConjDual (φ : StrongDual ℂ W.A) : StrongDual ℂ W.A where
  toFun a := star (φ (W.antipodeLin (star a)))
  map_add' a b := by simp
  map_smul' c a := by simp
  cont :=
    have hS_cont : Continuous W.antipodeLin :=
      MulOpposite.continuous_unop.comp
        (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
          W.antipode.toNonUnitalStarAlgHom)
    continuous_star.comp (φ.continuous.comp (hS_cont.comp continuous_star))

@[simp]
theorem antipodeConjDual_corep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v)
    (φ : StrongDual ℂ W.A) (i j : ι) :
    W.antipodeConjDual φ (v i j) = star (φ (v j i)) := by
  change star (φ (W.antipodeLin (star (v i j)))) = star (φ (v j i))
  have hS : W.antipodeLin (star (v i j)) = v j i := by
    rw [W.antipodeLin_star]
    change star (MulOpposite.unop (W.antipode (v i j))) = v j i
    rw [hv.2.2.2 i j, MulOpposite.unop_op, star_star]
  rw [hS]

/-- For every corepresentation `v`, the Hilbert-space adjoint of `W.corepSliceOp φ v` is
`W.corepSliceOp (W.antipodeConjDual φ) v`. -/
theorem adjoint_corepSliceOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) (φ : StrongDual ℂ W.A) :
    (W.corepSliceOp φ v).adjoint = W.corepSliceOp (W.antipodeConjDual φ) v := by
  apply ContinuousLinearMap.ext
  intro ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [corepSliceOp_apply, W.antipodeConjDual_corep hv, RCLike.inner_apply',
    ← Complex.star_def, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- A subspace `U ≤ EuclideanSpace ℂ ι` is **invariant** under `v : Matrix ι ι W.A` if it is
preserved by every slice operator `W.corepSliceOp φ v`. -/
def IsCorepInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Matrix ι ι W.A) (U : Submodule ℂ (EuclideanSpace ℂ ι)) : Prop :=
  ∀ (φ : StrongDual ℂ W.A), ∀ ξ ∈ U, W.corepSliceOp φ v ξ ∈ U

/-- Orthogonal-complement stability: if `v` is a corepresentation and `U` is `v`-invariant, then
`Uᗮ` is also `v`-invariant. -/
theorem isCorepInvariant_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v)
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} (hU : W.IsCorepInvariant v U) :
    W.IsCorepInvariant v Uᗮ := by
  intro φ η hη ξ hξ
  change ⟪ξ, W.corepSliceOp φ v η⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, W.adjoint_corepSliceOp hv]
  exact hη _ (hU (W.antipodeConjDual φ) ξ hξ)

/-- Conjugation `Qᴴ * v * Q` of `v : Matrix ι ι W.A` by a scalar matrix `Q : Matrix ι ι ℂ`. -/
noncomputable def conjByScalar {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (v : Matrix ι ι W.A) : Matrix ι ι W.A :=
  (Qᴴ.map (algebraMap ℂ W.A)) * v * (Q.map (algebraMap ℂ W.A))

theorem conjByScalar_apply {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (v : Matrix ι ι W.A) (r s : ι) :
    W.conjByScalar Q v r s = ∑ i : ι, ∑ j : ι, (star (Q i r) * Q j s) • v i j := by
  simp only [conjByScalar, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

@[simp]
theorem conjByScalar_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι W.A) :
    W.conjByScalar 1 v = v := by
  ext r s
  rw [W.conjByScalar_apply]
  simp only [Matrix.one_apply]
  rw [Fintype.sum_eq_single r (fun i hi ↦ by simp [hi])]
  rw [Fintype.sum_eq_single s (fun j hj ↦ by simp [hj])]
  simp

theorem conjByScalar_mul {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℂ) (v : Matrix ι ι W.A) :
    W.conjByScalar (Q₁ * Q₂) v = W.conjByScalar Q₂ (W.conjByScalar Q₁ v) := by
  simp only [conjByScalar, Matrix.conjTranspose_mul, Matrix.map_mul, Matrix.mul_assoc]

theorem conjByScalar_conjTranspose_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitary (Matrix ι ι ℂ)) (v : Matrix ι ι W.A) :
    W.conjByScalar Qᴴ (W.conjByScalar Q v) = v := by
  have hQ₂ : Q * Qᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ).2
  rw [← W.conjByScalar_mul, hQ₂, W.conjByScalar_one]

/-- Unitary scalar conjugation preserves `IsCorepresentation`. -/
theorem isCorepresentation_conjByScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitary (Matrix ι ι ℂ))
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    W.IsCorepresentation (W.conjByScalar Q v) := by
  have hQ₁ : Qᴴ * Q = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ).1
  have hQ₂ : Q * Qᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ).2
  have hQ_col (r s : ι) : ∑ i : ι, star (Q i r) * Q i s = if r = s then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQ₁ r) s
  have hQ_row (k l : ι) : ∑ t : ι, Q k t * star (Q l t) = if k = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQ₂ k) l
  have hQ_star : star (Q.map (algebraMap ℂ W.A)) = Qᴴ.map (algebraMap ℂ W.A) := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one]
  have hQA_unit : Q.map (algebraMap ℂ W.A) ∈ unitary (Matrix ι ι W.A) := by
    rw [Unitary.mem_iff, hQ_star, ← Matrix.map_mul, ← Matrix.map_mul, hQ₁, hQ₂]
    constructor <;> ext i j <;> simp [Matrix.one_apply, apply_ite (algebraMap ℂ W.A)]
  have hQAh_unit : Qᴴ.map (algebraMap ℂ W.A) ∈ unitary (Matrix ι ι W.A) :=
    hQ_star ▸ Unitary.star_mem hQA_unit
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hQAh_unit hv.1) hQA_unit,
    fun r s ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_⟩
  · rw [W.conjByScalar_apply, map_sum]
    simp_rw [map_sum, map_smul, hv.2.1, Finset.smul_sum]
    symm
    calc ∑ t : ι, SpatialTensorProduct.tmul W.A W.A
            (W.conjByScalar Q v r t) (W.conjByScalar Q v t s)
        = ∑ t, ∑ i, ∑ k, ∑ p, ∑ j,
            (star (Q i r) * Q j s * (Q k t * star (Q p t))) •
              SpatialTensorProduct.tmul W.A W.A (v i k) (v p j) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [W.conjByScalar_apply, W.conjByScalar_apply, LinearMap.map_sum₂]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.map_sum₂]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [LinearMap.map_smul₂, map_smul, smul_smul]; congr 1; ring
      _ = ∑ i, ∑ k, ∑ p, ∑ j,
            (star (Q i r) * Q j s * ∑ t, Q k t * star (Q p t)) •
              SpatialTensorProduct.tmul W.A W.A (v i k) (v p j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_smul, ← Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k,
            (star (Q i r) * Q j s) • SpatialTensorProduct.tmul W.A W.A (v i k) (v k j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcol_k : (∑ k, ∑ p, ∑ j,
                  (star (Q i r) * Q j s * ∑ t, Q k t * star (Q p t)) •
                    SpatialTensorProduct.tmul W.A W.A (v i k) (v p j)) =
                ∑ k, ∑ j, (star (Q i r) * Q j s) •
                  SpatialTensorProduct.tmul W.A W.A (v i k) (v k j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp_rw [hQ_row k]
              rw [Fintype.sum_eq_single k (fun p hp ↦ by simp [Ne.symm hp])]
              simp
            rw [hcol_k, Finset.sum_comm]
  · rw [W.conjByScalar_apply, map_sum]
    simp_rw [map_sum, map_smul, hv.2.2.1, smul_eq_mul]
    have hinner (i : ι) :
        ∑ j : ι, star (Q i r) * Q j s * (if i = j then (1 : ℂ) else 0) =
          star (Q i r) * Q i s := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Ne.symm hj])]
      simp
    simp_rw [hinner]
    exact hQ_col r s
  · apply MulOpposite.unop_injective
    change W.antipodeLin (W.conjByScalar Q v r s) = star (W.conjByScalar Q v s r)
    rw [W.conjByScalar_apply, W.conjByScalar_apply, map_sum, star_sum]
    simp_rw [map_sum, map_smul, star_sum, star_smul, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hvS : W.antipodeLin (v i j) = star (v j i) := by
      change MulOpposite.unop (W.antipode (v i j)) = star (v j i)
      rw [hv.2.2.2 i j, MulOpposite.unop_op]
    rw [hvS, mul_comm]

/-- Compression matrix `(⟨f_r, v f_s⟩)_{r,s}` of `v : Matrix ι ι W.A` along a vector family
`f : κ → EuclideanSpace ℂ ι`. -/
def subCorep {ι κ : Type*} [Fintype ι] (v : Matrix ι ι W.A)
    (f : κ → EuclideanSpace ℂ ι) : Matrix κ κ W.A :=
  Matrix.of fun r s ↦ ∑ i : ι, ∑ j : ι, (star (f r i) * f s j) • v i j

theorem apply_subCorep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (v : Matrix ι ι W.A) (f : κ → EuclideanSpace ℂ ι)
    (φ : StrongDual ℂ W.A) (r s : κ) :
    φ (W.subCorep v f r s) = ⟪f r, W.corepSliceOp φ v (f s)⟫_ℂ := by
  simp only [subCorep, Matrix.of_apply, map_sum, map_smul, smul_eq_mul, PiLp.inner_apply,
    corepSliceOp_apply, RCLike.inner_apply', ← Complex.star_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Both diagonal blocks of a block-diagonal corepresentation `W.sumCorep v₁ v₂` are
corepresentations. -/
theorem isCorepresentation_of_sumCorep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v₁ : Matrix ι ι W.A} {v₂ : Matrix κ κ W.A}
    (h : W.IsCorepresentation (W.sumCorep v₁ v₂)) :
    W.IsCorepresentation v₁ ∧ W.IsCorepresentation v₂ := by
  obtain ⟨hu₁, hu₂⟩ := Unitary.mem_iff.mp h.1
  change (Matrix.fromBlocks v₁ 0 0 v₂)ᴴ * Matrix.fromBlocks v₁ 0 0 v₂ = 1 at hu₁
  change Matrix.fromBlocks v₁ 0 0 v₂ * (Matrix.fromBlocks v₁ 0 0 v₂)ᴴ = 1 at hu₂
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at hu₁ hu₂
  have h1_eq : (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) W.A) = Matrix.fromBlocks 1 0 0 1 :=
    (Matrix.fromBlocks_one).symm
  rw [h1_eq] at hu₁ hu₂
  have hb₁ := Matrix.fromBlocks_inj.mp hu₁
  have hb₂ := Matrix.fromBlocks_inj.mp hu₂
  refine ⟨⟨Unitary.mem_iff.mpr ⟨by simpa [Matrix.star_eq_conjTranspose] using hb₁.1,
      by simpa [Matrix.star_eq_conjTranspose] using hb₂.1⟩,
    fun i j ↦ ?_, fun i j ↦ by simpa [W.sumCorep_def] using h.2.2.1 (Sum.inl i) (Sum.inl j),
    fun i j ↦ by simpa [W.sumCorep_def] using h.2.2.2 (Sum.inl i) (Sum.inl j)⟩,
    ⟨Unitary.mem_iff.mpr ⟨by simpa [Matrix.star_eq_conjTranspose] using hb₁.2.2.2,
      by simpa [Matrix.star_eq_conjTranspose] using hb₂.2.2.2⟩,
    fun i j ↦ ?_, fun i j ↦ by simpa [W.sumCorep_def] using h.2.2.1 (Sum.inr i) (Sum.inr j),
    fun i j ↦ by simpa [W.sumCorep_def] using h.2.2.2 (Sum.inr i) (Sum.inr j)⟩⟩
  · simpa [W.sumCorep_def, Fintype.sum_sum_type] using h.2.1 (Sum.inl i) (Sum.inl j)
  · simpa [W.sumCorep_def, Fintype.sum_sum_type] using h.2.1 (Sum.inr i) (Sum.inr j)

/-- Indexed block-diagonal direct sum `⨁_{a : Fin r} w_a` on `Σ a : Fin r, Fin (d a)`. -/
def sigmaSumCorep {r : ℕ} {d : Fin r → ℕ}
    (w : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) W.A) :
    Matrix (Σ a : Fin r, Fin (d a)) (Σ a : Fin r, Fin (d a)) W.A :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then w p.1 p.2 (h ▸ q.2) else 0

theorem sigmaSumCorep_apply {r : ℕ} {d : Fin r → ℕ}
    (w : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) W.A) (p q : Σ a : Fin r, Fin (d a)) :
    W.sigmaSumCorep w p q = if h : p.1 = q.1 then w p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

theorem isCorepresentation_sigmaSumCorep {r : ℕ} {d : Fin r → ℕ}
    {w : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) W.A}
    (hw : ∀ a : Fin r, W.IsCorepresentation (w a)) :
    W.IsCorepresentation (W.sigmaSumCorep w) := by
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      sigmaSumCorep, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_sigma]
    by_cases hab : a = b
    · subst hab
      rw [Fintype.sum_eq_single a (fun c hc ↦ by simp [hc])]
      simpa [Matrix.mul_apply, Matrix.one_apply, Sigma.mk.inj_iff] using
        congrFun (congrFun (Unitary.mem_iff.mp (hw a).1).1 i) j
    · have hne : (⟨a, i⟩ : Σ c, Fin (d c)) ≠ ⟨b, j⟩ := fun h ↦ hab (congrArg Sigma.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hca : c = a
      · subst hca; simp [hab]
      · simp [hca]
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      sigmaSumCorep, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_sigma]
    by_cases hab : a = b
    · subst hab
      rw [Fintype.sum_eq_single a (fun c hc ↦ by simp [Ne.symm hc])]
      simpa [Matrix.mul_apply, Matrix.one_apply, Sigma.mk.inj_iff] using
        congrFun (congrFun (Unitary.mem_iff.mp (hw a).1).2 i) j
    · have hne : (⟨a, i⟩ : Σ c, Fin (d c)) ≠ ⟨b, j⟩ := fun h ↦ hab (congrArg Sigma.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hac : a = c
      · subst hac; simp [Ne.symm hab]
      · simp [hac]
  · rintro ⟨a, i⟩ ⟨b, j⟩
    simp only [sigmaSumCorep, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceDIte]
      rw [(hw a).2.1 i j, Fintype.sum_eq_single a (fun c hc ↦ by simp [Ne.symm hc])]
      simp
    · simp only [hab, ↓reduceDIte, map_zero]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hac : a = c
      · subst hac; simp [hab]
      · simp [hac]
  · rintro ⟨a, i⟩ ⟨b, j⟩
    simp only [sigmaSumCorep, Matrix.of_apply, Sigma.mk.inj_iff]
    by_cases hab : a = b
    · subst hab; simpa using (hw a).2.2.1 i j
    · simp [hab]
  · rintro ⟨a, i⟩ ⟨b, j⟩
    simp only [sigmaSumCorep, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simpa using (hw a).2.2.2 i j
    · simp [hab, Ne.symm hab]

/-- Continuous linear operator on `EuclideanSpace ℂ ι` induced by a scalar matrix `Q`. -/
noncomputable def scalarMatrixCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (Q : Matrix κ ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)

@[simp]
theorem scalarMatrixCLM_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (Q : Matrix κ ι ℂ) (ξ : EuclideanSpace ℂ ι) (r : κ) :
    scalarMatrixCLM Q ξ r = ∑ i : ι, Q r i * ξ i := by
  simp [scalarMatrixCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- A finite-dimensional corepresentation `v` on `ℂ^ι` is **irreducible** if `ι` is nonempty and
the only `v`-invariant subspaces of `EuclideanSpace ℂ ι` are `⊥` and `⊤`. -/
def IsIrreducibleCorep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Matrix ι ι W.A) : Prop :=
  W.IsCorepresentation v ∧ Nonempty ι ∧
    ∀ U : Submodule ℂ (EuclideanSpace ℂ ι), W.IsCorepInvariant v U → U = ⊥ ∨ U = ⊤

/-- A continuous linear map `T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ` **intertwines**
`v` and `w` if `T ∘ (id ⊗ φ)(v) = (id ⊗ φ)(w) ∘ T` for every `φ ∈ StrongDual ℂ W.A`. -/
def Intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : Matrix ι ι W.A) (w : Matrix κ κ W.A)
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) : Prop :=
  ∀ φ : StrongDual ℂ W.A,
    T.comp (W.corepSliceOp φ v) = (W.corepSliceOp φ w).comp T

/-- Two finite-dimensional corepresentations `v` and `w` are **unitarily/linearly equivalent** if
there exists a bijective intertwiner `T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ`. -/
def AreEquivalentCoreps {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : Matrix ι ι W.A) (w : Matrix κ κ W.A) : Prop :=
  ∃ T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ, Bijective T ∧ W.Intertwines v w T

theorem isCorepInvariant_ker_of_intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ} (hT : W.Intertwines v w T) :
    W.IsCorepInvariant v (LinearMap.ker T.toLinearMap) := by
  intro φ ξ hξ
  change T (W.corepSliceOp φ v ξ) = 0
  have h := congrArg (fun S ↦ S ξ) (hT φ)
  dsimp only [ContinuousLinearMap.comp_apply] at h
  have h0 : T ξ = 0 := hξ
  rw [h, h0, map_zero]

theorem isCorepInvariant_range_of_intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ} (hT : W.Intertwines v w T) :
    W.IsCorepInvariant w (LinearMap.range T.toLinearMap) := by
  rintro φ _ ⟨ξ, rfl⟩
  refine ⟨W.corepSliceOp φ v ξ, ?_⟩
  have h := congrArg (fun S ↦ S ξ) (hT φ)
  exact h

/-- **Schur's Lemma (Part A)**: any intertwiner between irreducible corepresentations is either `0`
or bijective. -/
theorem intertwines_eq_zero_or_bijective {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsIrreducibleCorep v) (hw : W.IsIrreducibleCorep w)
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ} (hT : W.Intertwines v w T) :
    T = 0 ∨ Bijective T := by
  rcases hv.2.2 _ (W.isCorepInvariant_ker_of_intertwines hT) with hker | hker
  · right
    have hinj : Injective T := LinearMap.ker_eq_bot.mp hker
    rcases hw.2.2 _ (W.isCorepInvariant_range_of_intertwines hT) with hrange | hrange
    · obtain ⟨i₀⟩ := hv.2.1
      have hne : EuclideanSpace.single i₀ (1 : ℂ) ≠ 0 := by
        intro h0
        have := congrArg (fun x : EuclideanSpace ℂ ι ↦ x i₀) h0
        simp at this
      have hT0 : T (EuclideanSpace.single i₀ (1 : ℂ)) = 0 := by
        have hmem : T (EuclideanSpace.single i₀ (1 : ℂ)) ∈ LinearMap.range T.toLinearMap :=
          ⟨_, rfl⟩
        rwa [hrange, Submodule.mem_bot] at hmem
      exact False.elim (hne (hinj (hT0.trans T.map_zero.symm)))
    · exact ⟨hinj, LinearMap.range_eq_top.mp hrange⟩
  · left
    apply ContinuousLinearMap.ext
    intro ξ
    have hmem : ξ ∈ LinearMap.ker T.toLinearMap := hker ▸ Submodule.mem_top
    exact hmem

/-- **Schur's Lemma (Part B)**: every self-intertwiner of an irreducible corepresentation over `ℂ`
is a scalar multiple of the identity operator. -/
theorem intertwines_self_eq_smul_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsIrreducibleCorep v)
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hT : W.Intertwines v v T) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  obtain ⟨i₀⟩ := hv.2.1
  have hnt : Nontrivial (EuclideanSpace ℂ ι) :=
    ⟨EuclideanSpace.single i₀ (1 : ℂ), 0, fun h0 ↦ by
      have := congrArg (fun x : EuclideanSpace ℂ ι ↦ x i₀) h0
      simp at this⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨ξ, hξ_mem, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  have hξ_eq : T ξ = c • ξ := Module.End.mem_eigenspace_iff.mp hξ_mem
  let S := T - c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)
  have hS_int : W.Intertwines v v S := fun φ ↦ by
    apply ContinuousLinearMap.ext
    intro η
    simp only [S, ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
    have h := congrArg (fun L ↦ L η) (hT φ)
    simpa using congrArg (· - c • W.corepSliceOp φ v η) h
  rcases W.intertwines_eq_zero_or_bijective hv hv hS_int with hS0 | hSbij
  · exact ⟨c, sub_eq_zero.mp hS0⟩
  · have hSξ : S ξ = 0 := by simp [S, hξ_eq]
    exact False.elim (hξ_ne (hSbij.1 (hSξ.trans S.map_zero.symm)))

/-- Canonical matrix of `T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ` in the standard
orthonormal bases. -/
noncomputable def clmToMatrix {ι κ : Type*} [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) : Matrix κ ι ℂ :=
  Matrix.of fun r i ↦ T (EuclideanSpace.single i (1 : ℂ)) r

theorem clmToMatrix_apply {ι κ : Type*} [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) (r : κ) (i : ι) :
    clmToMatrix T r i = T (EuclideanSpace.single i (1 : ℂ)) r :=
  rfl

@[simp]
theorem scalarMatrixCLM_clmToMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    scalarMatrixCLM (clmToMatrix T) = T := by
  ext ξ r
  have hξ : ξ = ∑ i : ι, ξ i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    have hsum := map_sum (WithLp.linearEquiv 2 ℂ (ι → ℂ))
      (fun i : ι ↦ ξ i • EuclideanSpace.single i (1 : ℂ)) Finset.univ
    change ξ j = (WithLp.linearEquiv 2 ℂ (ι → ℂ)
      (∑ i : ι, ξ i • EuclideanSpace.single i (1 : ℂ))) j
    rw [hsum, Finset.sum_apply]
    simp [Pi.single_apply]
  let evK : EuclideanSpace ℂ κ →+ ℂ :=
    { toFun := fun x ↦ x r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  calc scalarMatrixCLM (clmToMatrix T) ξ r
      = ∑ i : ι, T (EuclideanSpace.single i (1 : ℂ)) r * ξ i := by
          simp [scalarMatrixCLM_apply, clmToMatrix]
    _ = evK (T (∑ i : ι, ξ i • EuclideanSpace.single i (1 : ℂ))) := by
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change _ = (T (ξ i • EuclideanSpace.single i (1 : ℂ))) r
            rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    _ = T ξ r := by rw [← hξ]; rfl

@[simp]
theorem clmToMatrix_scalarMatrixCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (Q : Matrix κ ι ℂ) :
    clmToMatrix (scalarMatrixCLM Q) = Q := by
  ext r i
  simp [clmToMatrix, scalarMatrixCLM_apply, PiLp.single_apply]

theorem scalarMatrixCLM_mul {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ]
    (A : Matrix μ κ ℂ) (B : Matrix κ ι ℂ) :
    scalarMatrixCLM (A * B) = (scalarMatrixCLM A).comp (scalarMatrixCLM B) := by
  ext ξ r
  simp only [scalarMatrixCLM_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp]
theorem scalarMatrixCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    scalarMatrixCLM (1 : Matrix ι ι ℂ) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext ξ r
  simp [scalarMatrixCLM_apply, Matrix.one_apply]

theorem clmToMatrix_comp {ι κ μ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ μ)
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    clmToMatrix (S.comp T) = clmToMatrix S * clmToMatrix T := by
  ext m i
  simp only [clmToMatrix, Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  let ξ := T (EuclideanSpace.single i (1 : ℂ))
  have hξ : ξ = ∑ k : κ, ξ k • EuclideanSpace.single k (1 : ℂ) := by
    ext k'
    have hsum := map_sum (WithLp.linearEquiv 2 ℂ (κ → ℂ))
      (fun k : κ ↦ ξ k • EuclideanSpace.single k (1 : ℂ)) Finset.univ
    change ξ k' = (WithLp.linearEquiv 2 ℂ (κ → ℂ)
      (∑ k : κ, ξ k • EuclideanSpace.single k (1 : ℂ))) k'
    rw [hsum, Finset.sum_apply]
    simp [Pi.single_apply]
  let evM : EuclideanSpace ℂ μ →+ ℂ :=
    { toFun := fun y ↦ y m, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change evM (S ξ) = ∑ k : κ, S (EuclideanSpace.single k (1 : ℂ)) m * ξ k
  conv_lhs => rw [hξ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change (S (ξ k • EuclideanSpace.single k (1 : ℂ))) m = _
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

@[simp]
theorem clmToMatrix_id {ι : Type*} [DecidableEq ι] :
    clmToMatrix (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) = 1 := by
  ext r i
  by_cases hri : r = i <;> simp [clmToMatrix, Matrix.one_apply, PiLp.single_apply, hri]

theorem map_conjByScalar {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (v : Matrix ι ι W.A) (φ : StrongDual ℂ W.A) :
    (W.conjByScalar Q v).map φ = Qᴴ * v.map φ * Q := by
  ext r s
  simp only [Matrix.map_apply, W.conjByScalar_apply, map_sum, map_smul, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem corepSliceOp_eq_scalarMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : StrongDual ℂ W.A) (v : Matrix ι ι W.A) :
    W.corepSliceOp φ v = scalarMatrixCLM (v.map φ) := rfl

theorem intertwines_iff_map_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : Matrix ι ι W.A) (w : Matrix κ κ W.A)
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    W.Intertwines v w T ↔
      ∀ φ : StrongDual ℂ W.A, clmToMatrix T * v.map φ = w.map φ * clmToMatrix T := by
  refine ⟨fun h φ ↦ ?_, fun h φ ↦ ?_⟩
  · have hφ := congrArg clmToMatrix (h φ)
    rwa [clmToMatrix_comp, clmToMatrix_comp, W.corepSliceOp_eq_scalarMatrixCLM,
      W.corepSliceOp_eq_scalarMatrixCLM, clmToMatrix_scalarMatrixCLM,
      clmToMatrix_scalarMatrixCLM] at hφ
  · rw [← scalarMatrixCLM_clmToMatrix T, W.corepSliceOp_eq_scalarMatrixCLM,
      W.corepSliceOp_eq_scalarMatrixCLM, ← scalarMatrixCLM_mul, ← scalarMatrixCLM_mul, h φ]

theorem AreEquivalentCoreps.refl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Matrix ι ι W.A) : W.AreEquivalentCoreps v v :=
  ⟨ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι), bijective_id, fun _ ↦ rfl⟩

theorem AreEquivalentCoreps.symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (h : W.AreEquivalentCoreps v w) : W.AreEquivalentCoreps w v := by
  obtain ⟨T, hbij, hT⟩ := h
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ κ :=
    LinearEquiv.ofBijective T.toLinearMap hbij
  let S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hST : S.comp T = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    apply ContinuousLinearMap.ext; intro ξ; exact e.symm_apply_apply ξ
  have hTS : T.comp S = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ) := by
    apply ContinuousLinearMap.ext; intro η; exact e.apply_symm_apply η
  refine ⟨S, e.symm.bijective, fun φ ↦ ?_⟩
  calc S.comp (W.corepSliceOp φ w)
      = S.comp ((W.corepSliceOp φ w).comp (T.comp S)) := by
          rw [hTS, ContinuousLinearMap.comp_id]
    _ = S.comp ((T.comp (W.corepSliceOp φ v)).comp S) := by
          rw [← ContinuousLinearMap.comp_assoc (W.corepSliceOp φ w), ← hT φ]
    _ = ((S.comp T).comp (W.corepSliceOp φ v)).comp S := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (W.corepSliceOp φ v).comp S := by
          rw [hST, ContinuousLinearMap.id_comp]

theorem AreEquivalentCoreps.trans {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {u' : Matrix ι ι W.A} {v : Matrix κ κ W.A} {w : Matrix μ μ W.A}
    (h₁ : W.AreEquivalentCoreps u' v) (h₂ : W.AreEquivalentCoreps v w) :
    W.AreEquivalentCoreps u' w := by
  obtain ⟨T₁, hb₁, hT₁⟩ := h₁
  obtain ⟨T₂, hb₂, hT₂⟩ := h₂
  refine ⟨T₂.comp T₁, hb₂.comp hb₁, fun φ ↦ ?_⟩
  rw [ContinuousLinearMap.comp_assoc, hT₁ φ, ← ContinuousLinearMap.comp_assoc, hT₂ φ,
    ContinuousLinearMap.comp_assoc]

theorem intertwines_conjByScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitary (Matrix ι ι ℂ)) (v : Matrix ι ι W.A) :
    W.Intertwines (W.conjByScalar Q v) v (scalarMatrixCLM Q) := by
  intro φ
  have hQ₂ : Q * Qᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ).2
  rw [W.corepSliceOp_eq_scalarMatrixCLM, W.corepSliceOp_eq_scalarMatrixCLM,
    W.map_conjByScalar, ← scalarMatrixCLM_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hQ₂, Matrix.one_mul, scalarMatrixCLM_mul]

theorem bijective_scalarMatrixCLM_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitary (Matrix ι ι ℂ)) :
    Bijective (scalarMatrixCLM Q) := by
  have hQ₁ : Qᴴ * Q = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ).1
  have hQ₂ : Q * Qᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ).2
  refine Function.bijective_iff_has_inverse.mpr ⟨scalarMatrixCLM Qᴴ, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · change (scalarMatrixCLM Qᴴ).comp (scalarMatrixCLM Q) ξ = ξ
    rw [← scalarMatrixCLM_mul, hQ₁, scalarMatrixCLM_one]; rfl
  · change (scalarMatrixCLM Q).comp (scalarMatrixCLM Qᴴ) ξ = ξ
    rw [← scalarMatrixCLM_mul, hQ₂, scalarMatrixCLM_one]; rfl

/-- Coordinate permutation operator on `EuclideanSpace ℂ ι` along `e : ι ≃ κ`. -/
noncomputable def reindexCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ :=
  scalarMatrixCLM (Matrix.of fun k i ↦ if e i = k then 1 else 0)

@[simp]
theorem reindexCLM_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (ξ : EuclideanSpace ℂ ι) (k : κ) :
    reindexCLM e ξ k = ξ (e.symm k) := by
  rw [reindexCLM, scalarMatrixCLM_apply]
  rw [Fintype.sum_eq_single (e.symm k)]
  · simp
  · intro i hi
    have hne : e i ≠ k := fun h ↦ hi (by rw [← h, e.symm_apply_apply])
    simp [hne]

theorem bijective_reindexCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) : Bijective (reindexCLM e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨reindexCLM e.symm, fun ξ ↦ by ext i; simp, fun η ↦ by ext k; simp⟩

theorem intertwines_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (v : Matrix ι ι W.A) :
    W.Intertwines v (Matrix.reindex e e v) (reindexCLM e) := by
  intro φ
  ext ξ k
  simp only [ContinuousLinearMap.comp_apply, reindexCLM_apply, corepSliceOp_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (e.symm.sum_comp (fun i ↦ φ (v (e.symm k) i) * ξ i)).symm

/-- Irreducibility is preserved across any bijective intertwiner between corepresentations. -/
theorem isIrreducibleCorep_of_bijective_intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsIrreducibleCorep v) (hw : W.IsCorepresentation w)
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ} (hbij : Bijective T)
    (hT : W.Intertwines v w T) : W.IsIrreducibleCorep w := by
  have hκ : Nonempty κ := by
    by_contra hκ0
    rw [not_nonempty_iff] at hκ0
    obtain ⟨i₀⟩ := hv.2.1
    have hne : EuclideanSpace.single i₀ (1 : ℂ) ≠ 0 := fun h0 ↦ by
      simpa [PiLp.single_apply] using congrArg (fun x : EuclideanSpace ℂ ι ↦ x i₀) h0
    have hT0 : T (EuclideanSpace.single i₀ (1 : ℂ)) = T 0 := by
      ext k; exact isEmptyElim k
    exact hne (hbij.1 hT0)
  refine ⟨hw, hκ, fun V hV ↦ ?_⟩
  let U : Submodule ℂ (EuclideanSpace ℂ ι) := V.comap T.toLinearMap
  have hU : W.IsCorepInvariant v U := fun φ ξ hξ ↦ by
    change T (W.corepSliceOp φ v ξ) ∈ V
    have h := congrArg (fun L ↦ L ξ) (hT φ)
    dsimp only [ContinuousLinearMap.comp_apply] at h
    rw [h]
    exact hV φ (T ξ) hξ
  rcases hv.2.2 U hU with hU0 | hUtop
  · left
    rw [eq_bot_iff]
    intro η hη
    obtain ⟨ξ, rfl⟩ := hbij.2 η
    have hξU : ξ ∈ U := hη
    rw [hU0, Submodule.mem_bot] at hξU
    simp [hξU]
  · right
    rw [eq_top_iff]
    intro η _
    obtain ⟨ξ, rfl⟩ := hbij.2 η
    have hξU : ξ ∈ U := hUtop ▸ Submodule.mem_top
    exact hξU

theorem isIrreducibleCorep_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {v : Matrix ι ι W.A}
    (hv : W.IsIrreducibleCorep v) : W.IsIrreducibleCorep (Matrix.reindex e e v) :=
  W.isIrreducibleCorep_of_bijective_intertwines hv (W.isCorepresentation_reindex e hv.1)
    (bijective_reindexCLM e) (W.intertwines_reindex e v)

theorem isIrreducibleCorep_conjByScalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitary (Matrix ι ι ℂ)) {v : Matrix ι ι W.A}
    (hv : W.IsIrreducibleCorep v) : W.IsIrreducibleCorep (W.conjByScalar Q v) := by
  have heqv : W.AreEquivalentCoreps (W.conjByScalar Q v) v :=
    ⟨scalarMatrixCLM Q, bijective_scalarMatrixCLM_of_unitary hQ, W.intertwines_conjByScalar hQ v⟩
  obtain ⟨S, hSbij, hSint⟩ := heqv.symm
  exact W.isIrreducibleCorep_of_bijective_intertwines hv
    (W.isCorepresentation_conjByScalar hQ hv.1) hSbij hSint

/-- Append two `sigmaSumCorep` decompositions into a single `sigmaSumCorep` over `Fin (r₁ + r₂)`. -/
theorem exists_sigmaSumCorep_append {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    {w₁ : (a : Fin r₁) → Matrix (Fin (d₁ a)) (Fin (d₁ a)) W.A}
    {w₂ : (b : Fin r₂) → Matrix (Fin (d₂ b)) (Fin (d₂ b)) W.A}
    (hw₁ : ∀ a, W.IsIrreducibleCorep (w₁ a)) (hw₂ : ∀ b, W.IsIrreducibleCorep (w₂ b)) :
    ∃ (d : Fin (r₁ + r₂) → ℕ)
      (w : (a : Fin (r₁ + r₂)) → Matrix (Fin (d a)) (Fin (d a)) W.A)
      (e : (Σ a : Fin (r₁ + r₂), Fin (d a)) ≃
        (Σ a : Fin r₁, Fin (d₁ a)) ⊕ (Σ b : Fin r₂, Fin (d₂ b))),
      (∀ a, W.IsIrreducibleCorep (w a)) ∧
      Matrix.reindex e e (W.sigmaSumCorep w) =
        W.sumCorep (W.sigmaSumCorep w₁) (W.sigmaSumCorep w₂) := by
  let d' : Fin r₁ ⊕ Fin r₂ → ℕ := Sum.elim d₁ d₂
  let w' : (s : Fin r₁ ⊕ Fin r₂) → Matrix (Fin (d' s)) (Fin (d' s)) W.A := fun s ↦
    match s with
    | Sum.inl a => w₁ a
    | Sum.inr b => w₂ b
  have hw' (s : Fin r₁ ⊕ Fin r₂) : W.IsIrreducibleCorep (w' s) := by
    rcases s with a | b
    · exact hw₁ a
    · exact hw₂ b
  have hw'_cast {s₁ s₂ : Fin r₁ ⊕ Fin r₂} (h : s₁ = s₂) (j₁ j₂ : Fin (d' s₁)) :
      w' s₂ (Fin.cast (congrArg d' h) j₁) (Fin.cast (congrArg d' h) j₂) = w' s₁ j₁ j₂ := by
    subst h; rfl
  let d : Fin (r₁ + r₂) → ℕ := fun c ↦ d' (finSumFinEquiv.symm c)
  let w : (c : Fin (r₁ + r₂)) → Matrix (Fin (d c)) (Fin (d c)) W.A :=
    fun c ↦ w' (finSumFinEquiv.symm c)
  have hs (s : Fin r₁ ⊕ Fin r₂) : d' s = d (finSumFinEquiv s) :=
    congrArg d' (finSumFinEquiv.symm_apply_apply s).symm
  let eSumSigma : (Σ a : Fin r₁, Fin (d₁ a)) ⊕ (Σ b : Fin r₂, Fin (d₂ b)) ≃
      Σ s : Fin r₁ ⊕ Fin r₂, Fin (d' s) :=
    { toFun := Sum.elim (fun ⟨a, k⟩ ↦ ⟨Sum.inl a, k⟩) (fun ⟨b, k⟩ ↦ ⟨Sum.inr b, k⟩)
      invFun := fun ⟨s, k⟩ ↦ match s with
        | Sum.inl a => Sum.inl ⟨a, k⟩
        | Sum.inr b => Sum.inr ⟨b, k⟩
      left_inv := by rintro (⟨a, k⟩ | ⟨b, k⟩) <;> rfl
      right_inv := by rintro ⟨a | b, k⟩ <;> rfl }
  let e : (Σ c : Fin (r₁ + r₂), Fin (d c)) ≃
      (Σ a : Fin r₁, Fin (d₁ a)) ⊕ (Σ b : Fin r₂, Fin (d₂ b)) :=
    ((eSumSigma.trans (Equiv.sigmaCongrRight fun s ↦ finCongr (hs s))).trans
      (Equiv.sigmaCongrLeft (β := fun c ↦ Fin (d c)) finSumFinEquiv)).symm
  refine ⟨d, w, e, fun c ↦ hw' (finSumFinEquiv.symm c), ?_⟩
  rw [W.sumCorep_def]
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases x with ⟨a₁, i₁⟩ | ⟨b₁, i₁⟩ <;> rcases y with ⟨a₂, i₂⟩ | ⟨b₂, i₂⟩
  · change W.sigmaSumCorep w ⟨finSumFinEquiv (Sum.inl a₁), Fin.cast (hs (Sum.inl a₁)) i₁⟩
        ⟨finSumFinEquiv (Sum.inl a₂), Fin.cast (hs (Sum.inl a₂)) i₂⟩ = _
    dsimp only [Matrix.fromBlocks_apply₁₁, sigmaSumCorep, Matrix.of_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceDIte]
      exact hw'_cast (finSumFinEquiv.symm_apply_apply (Sum.inl a₁)).symm i₁ i₂
    · have hne : (finSumFinEquiv (Sum.inl a₁) : Fin (r₁ + r₂)) ≠
          finSumFinEquiv (Sum.inl a₂) := fun h ↦
        ha (Sum.inl.inj (finSumFinEquiv.injective h))
      simp only [hne, ↓reduceDIte, ha]
  · change W.sigmaSumCorep w ⟨finSumFinEquiv (Sum.inl a₁), Fin.cast (hs (Sum.inl a₁)) i₁⟩
        ⟨finSumFinEquiv (Sum.inr b₂), Fin.cast (hs (Sum.inr b₂)) i₂⟩ = _
    dsimp only [Matrix.fromBlocks_apply₁₂, sigmaSumCorep, Matrix.of_apply]
    have hne : (finSumFinEquiv (Sum.inl a₁) : Fin (r₁ + r₂)) ≠
        finSumFinEquiv (Sum.inr b₂) := by
      intro h; cases finSumFinEquiv.injective h
    simp only [hne, ↓reduceDIte, Matrix.zero_apply]
  · change W.sigmaSumCorep w ⟨finSumFinEquiv (Sum.inr b₁), Fin.cast (hs (Sum.inr b₁)) i₁⟩
        ⟨finSumFinEquiv (Sum.inl a₂), Fin.cast (hs (Sum.inl a₂)) i₂⟩ = _
    dsimp only [Matrix.fromBlocks_apply₂₁, sigmaSumCorep, Matrix.of_apply]
    have hne : (finSumFinEquiv (Sum.inr b₁) : Fin (r₁ + r₂)) ≠
        finSumFinEquiv (Sum.inl a₂) := by
      intro h; cases finSumFinEquiv.injective h
    simp only [hne, ↓reduceDIte, Matrix.zero_apply]
  · change W.sigmaSumCorep w ⟨finSumFinEquiv (Sum.inr b₁), Fin.cast (hs (Sum.inr b₁)) i₁⟩
        ⟨finSumFinEquiv (Sum.inr b₂), Fin.cast (hs (Sum.inr b₂)) i₂⟩ = _
    dsimp only [Matrix.fromBlocks_apply₂₂, sigmaSumCorep, Matrix.of_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceDIte]
      exact hw'_cast (finSumFinEquiv.symm_apply_apply (Sum.inr b₁)).symm i₁ i₂
    · have hne : (finSumFinEquiv (Sum.inr b₁) : Fin (r₁ + r₂)) ≠
          finSumFinEquiv (Sum.inr b₂) := fun h ↦
        hb (Sum.inr.inj (finSumFinEquiv.injective h))
      simp only [hne, ↓reduceDIte, hb]

/-- **Woronowicz Peter–Weyl Theorem (Part 1: Complete Reducibility)**: every finite-dimensional
unitary corepresentation `v : Matrix ι ι W.A` is unitarily conjugate over `ℂ` to a block-diagonal
direct sum of irreducible unitary corepresentations. -/
theorem exists_unitary_blockDiag_irreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    ∃ (r : ℕ) (d : Fin r → ℕ)
      (w : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) W.A)
      (e : (Σ a : Fin r, Fin (d a)) ≃ ι)
      (Q : Matrix ι ι ℂ),
      Q ∈ unitary (Matrix ι ι ℂ) ∧
      (∀ a : Fin r, W.IsIrreducibleCorep (w a)) ∧
      W.conjByScalar Q v = Matrix.reindex e e (W.sigmaSumCorep w) := by
  have hmain : ∀ (n : ℕ) (v' : Matrix (Fin n) (Fin n) W.A), W.IsCorepresentation v' →
      ∃ (r : ℕ) (d : Fin r → ℕ)
        (w : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) W.A)
        (e : (Σ a : Fin r, Fin (d a)) ≃ Fin n)
        (Q : Matrix (Fin n) (Fin n) ℂ),
        Q ∈ unitary (Matrix (Fin n) (Fin n) ℂ) ∧
        (∀ a : Fin r, W.IsIrreducibleCorep (w a)) ∧
        W.conjByScalar Q v' = Matrix.reindex e e (W.sigmaSumCorep w) := by
    intro n
    refine Nat.strongRecOn n fun n ih v' hv' ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, Equiv.equivOfIsEmpty _ _, 1, Submonoid.one_mem _,
        fun a ↦ Fin.elim0 a, ?_⟩
      ext i; exact Fin.elim0 i
    · have hκ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      by_cases hirr : W.IsIrreducibleCorep v'
      · let d : Fin 1 → ℕ := fun _ ↦ n
        let w : (a : Fin 1) → Matrix (Fin (d a)) (Fin (d a)) W.A := fun _ ↦ v'
        let e : (Σ a : Fin 1, Fin (d a)) ≃ Fin n :=
          { toFun := fun p ↦ p.2
            invFun := fun i ↦ ⟨0, i⟩
            left_inv := fun ⟨a, k⟩ ↦ Sigma.ext (Subsingleton.elim 0 a) HEq.rfl
            right_inv := fun _ ↦ rfl }
        refine ⟨1, d, w, e, 1, Submonoid.one_mem _, fun _ ↦ hirr, ?_⟩
        rw [W.conjByScalar_one]
        ext i j
        simp [e, w, sigmaSumCorep]
      · have hnot : ¬ ∀ U : Submodule ℂ (EuclideanSpace ℂ (Fin n)),
            W.IsCorepInvariant v' U → U = ⊥ ∨ U = ⊤ := fun hall ↦ hirr ⟨hv', hκ, hall⟩
        push Not at hnot
        obtain ⟨U, hU, hU_bot, hU_top⟩ := hnot
        have hUperp : W.IsCorepInvariant v' Uᗮ := W.isCorepInvariant_orthogonal hv' hU
        have hUperp_bot : Uᗮ ≠ ⊥ := fun h0 ↦ hU_top (U.orthogonal_eq_bot_iff.mp h0)
        let n₁ := Module.finrank ℂ U
        let n₂ := Module.finrank ℂ Uᗮ
        have hn₁_ne : n₁ ≠ 0 := Submodule.finrank_eq_zero.not.mpr hU_bot
        have hn₂_ne : n₂ ≠ 0 := Submodule.finrank_eq_zero.not.mpr hUperp_bot
        have hsum : n₁ + n₂ = n :=
          U.finrank_add_finrank_orthogonal.trans
            (finrank_euclideanSpace.trans (Fintype.card_fin n))
        have hn₁_lt : n₁ < n := by omega
        have hn₂_lt : n₂ < n := by omega
        let b₁ := stdOrthonormalBasis ℂ U
        let b₂ := stdOrthonormalBasis ℂ Uᗮ
        let f : Fin n₁ ⊕ Fin n₂ → EuclideanSpace ℂ (Fin n) :=
          Sum.elim (fun k ↦ (b₁ k : EuclideanSpace ℂ (Fin n)))
            (fun l ↦ (b₂ l : EuclideanSpace ℂ (Fin n)))
        have hf_ortho (p q : Fin n₁ ⊕ Fin n₂) :
            ⟪f p, f q⟫_ℂ = if p = q then 1 else 0 := by
          rcases p with k | l <;> rcases q with k' | l'
          · simpa [f] using b₁.inner_eq_ite k k'
          · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
            exact (b₂ l').2 (b₁ k).1 (b₁ k).2
          · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
            rw [← inner_conj_symm, (b₂ l).2 (b₁ k').1 (b₁ k').2, map_zero]
          · simpa [f] using b₂.inner_eq_ite l l'
        let eSum : Fin n₁ ⊕ Fin n₂ ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
        let Q₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ f (eSum.symm j) i
        have hQ₀_left : Q₀ᴴ * Q₀ = 1 := by
          ext j₁ j₂
          have hinner := hf_ortho (eSum.symm j₁) (eSum.symm j₂)
          rw [PiLp.inner_apply] at hinner
          simp only [RCLike.inner_apply', ← Complex.star_def, eSum.symm.injective.eq_iff] at hinner
          simpa [Q₀, Matrix.mul_apply, Matrix.one_apply] using hinner
        have hQ₀ : Q₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
          Unitary.mem_iff.mpr ⟨by rw [Matrix.star_eq_conjTranspose]; exact hQ₀_left,
            by
              rw [Matrix.star_eq_conjTranspose]
              exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ₀_left⟩
        let v₁ : Matrix (Fin n₁) (Fin n₁) W.A := W.subCorep v' (f ∘ Sum.inl)
        let v₂ : Matrix (Fin n₂) (Fin n₂) W.A := W.subCorep v' (f ∘ Sum.inr)
        have hreind : Matrix.reindex eSum.symm eSum.symm (W.conjByScalar Q₀ v') =
            W.sumCorep v₁ v₂ := by
          ext p q
          have hsub : (Matrix.reindex eSum.symm eSum.symm (W.conjByScalar Q₀ v')) p q =
              W.subCorep v' f p q := by
            simp [Matrix.reindex_apply, W.conjByScalar_apply, Q₀, subCorep]
          rw [hsub, W.sumCorep_def]
          rcases p with k | l <;> rcases q with k' | l'
          · rfl
          · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            refine W.eq_of_forall_strongDual_eq fun φ ↦ ?_
            rw [map_zero, W.apply_subCorep]
            exact (hUperp φ (b₂ l') (b₂ l').2) (b₁ k) (b₁ k).2
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            refine W.eq_of_forall_strongDual_eq fun φ ↦ ?_
            rw [map_zero, W.apply_subCorep]
            dsimp only [f, Sum.elim_inr, Sum.elim_inl]
            rw [← inner_conj_symm, (b₂ l).2 _ (hU φ (b₁ k') (b₁ k').2), map_zero]
          · rfl
        have hsumCorep : W.IsCorepresentation (W.sumCorep v₁ v₂) :=
          hreind ▸ W.isCorepresentation_reindex eSum.symm
            (W.isCorepresentation_conjByScalar hQ₀ hv')
        obtain ⟨hv₁, hv₂⟩ := W.isCorepresentation_of_sumCorep hsumCorep
        obtain ⟨r₁, d₁, w₁, e₁, Q₁, hQ₁, hw₁, heq₁⟩ := ih n₁ hn₁_lt v₁ hv₁
        obtain ⟨r₂, d₂, w₂, e₂, Q₂, hQ₂, hw₂, heq₂⟩ := ih n₂ hn₂_lt v₂ hv₂
        obtain ⟨d, w, eApp, hw, hApp⟩ := W.exists_sigmaSumCorep_append hw₁ hw₂
        let Qblk : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ := Matrix.fromBlocks Q₁ 0 0 Q₂
        have hQ₁_l : Q₁ᴴ * Q₁ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ₁).1
        have hQ₂_l : Q₂ᴴ * Q₂ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ₂).1
        have hQblk_left : Qblkᴴ * Qblk = 1 := by
          rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
          simp [hQ₁_l, hQ₂_l, Matrix.fromBlocks_one]
        let Q₁₂ : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex eSum eSum Qblk
        have hQ₁₂_left : Q₁₂ᴴ * Q₁₂ = 1 := by
          ext i j
          simp only [Q₁₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.one_apply]
          rw [eSum.symm.sum_comp (fun p ↦ star (Qblk p (eSum.symm i)) * Qblk p (eSum.symm j))]
          simpa [Matrix.mul_apply, Matrix.one_apply, eSum.symm.injective.eq_iff] using
            congrFun (congrFun hQblk_left (eSum.symm i)) (eSum.symm j)
        have hQ₁₂ : Q₁₂ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
          Unitary.mem_iff.mpr ⟨by rw [Matrix.star_eq_conjTranspose]; exact hQ₁₂_left,
            by
              rw [Matrix.star_eq_conjTranspose]
              exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ₁₂_left⟩
        let eFinal : (Σ a : Fin (r₁ + r₂), Fin (d a)) ≃ Fin n :=
          (eApp.trans (Equiv.sumCongr e₁ e₂)).trans eSum
        refine ⟨r₁ + r₂, d, w, eFinal, Q₀ * Q₁₂, Submonoid.mul_mem _ hQ₀ hQ₁₂, hw, ?_⟩
        rw [W.conjByScalar_mul]
        ext i j
        have hLHS : W.conjByScalar Q₁₂ (W.conjByScalar Q₀ v') i j =
            W.conjByScalar Qblk (W.sumCorep v₁ v₂) (eSum.symm i) (eSum.symm j) := by
          rw [W.conjByScalar_apply, W.conjByScalar_apply]
          rw [← eSum.sum_comp]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← eSum.sum_comp]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hvpq : W.conjByScalar Q₀ v' (eSum p) (eSum q) = W.sumCorep v₁ v₂ p q := by
            simpa [Matrix.reindex_apply] using congrFun (congrFun hreind p) q
          simp [Q₁₂, hvpq]
        rw [hLHS]
        have hBlk : W.conjByScalar Qblk (W.sumCorep v₁ v₂) =
            W.sumCorep (W.conjByScalar Q₁ v₁) (W.conjByScalar Q₂ v₂) := by
          simp only [conjByScalar, Qblk, W.sumCorep_def, Matrix.fromBlocks_conjTranspose,
            Matrix.conjTranspose_zero]
          have hmap1 : (Matrix.fromBlocks Q₁ᴴ 0 0 Q₂ᴴ).map (algebraMap ℂ W.A) =
              Matrix.fromBlocks (Q₁ᴴ.map (algebraMap ℂ W.A)) 0 0
                (Q₂ᴴ.map (algebraMap ℂ W.A)) := by
            ext p q; rcases p with _ | _ <;> rcases q with _ | _ <;> simp
          have hmap2 : (Matrix.fromBlocks Q₁ 0 0 Q₂).map (algebraMap ℂ W.A) =
              Matrix.fromBlocks (Q₁.map (algebraMap ℂ W.A)) 0 0
                (Q₂.map (algebraMap ℂ W.A)) := by
            ext p q; rcases p with _ | _ <;> rcases q with _ | _ <;> simp
          rw [hmap1, hmap2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp
        rw [hBlk, heq₁, heq₂]
        have hReSum : W.sumCorep (Matrix.reindex e₁ e₁ (W.sigmaSumCorep w₁))
              (Matrix.reindex e₂ e₂ (W.sigmaSumCorep w₂)) =
            Matrix.reindex (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂)
              (W.sumCorep (W.sigmaSumCorep w₁) (W.sigmaSumCorep w₂)) := by
          ext p q
          rcases p with _ | _ <;> rcases q with _ | _ <;> simp [W.sumCorep_def]
        rw [hReSum, ← hApp]
        rfl
  let e₀ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨r, d, w, e', Q', hQ', hw, heq'⟩ :=
    hmain (Fintype.card ι) (Matrix.reindex e₀ e₀ v) (W.isCorepresentation_reindex e₀ hv)
  let Q : Matrix ι ι ℂ := Matrix.reindex e₀.symm e₀.symm Q'
  have hQ'_l : Q'ᴴ * Q' = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hQ').1
  have hQ_l : Qᴴ * Q = 1 := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
    rw [e₀.sum_comp (fun k' ↦ star (Q' k' (e₀ i)) * Q' k' (e₀ j))]
    simpa [Matrix.mul_apply, Matrix.one_apply, e₀.injective.eq_iff] using
      congrFun (congrFun hQ'_l (e₀ i)) (e₀ j)
  have hQ : Q ∈ unitary (Matrix ι ι ℂ) :=
    Unitary.mem_iff.mpr ⟨by rw [Matrix.star_eq_conjTranspose]; exact hQ_l,
      by
        rw [Matrix.star_eq_conjTranspose]
        exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ_l⟩
  refine ⟨r, d, w, e'.trans e₀.symm, Q, hQ, hw, ?_⟩
  ext i j
  have hrel : W.conjByScalar Q v i j =
      W.conjByScalar Q' (Matrix.reindex e₀ e₀ v) (e₀ i) (e₀ j) := by
    rw [W.conjByScalar_apply, W.conjByScalar_apply]
    rw [← e₀.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← e₀.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Q]
  rw [hrel, heq']
  rfl

end CompleteReducibility

/-! ### 2. Kac–Schur orthogonality and Peter–Weyl Parts 2–4 -/

section KacSchurAndPeterWeyl

/-- Scalar matrix `(∫_G v_{ap} w_{rq}^*)_{a, r}` of the Haar intertwiner between `w` and `v`. -/
noncomputable def haarIntertwinerMatrix {ι κ : Type*}
    (v : Matrix ι ι W.A) (w : Matrix κ κ W.A) (p : ι) (q : κ) : Matrix ι κ ℂ :=
  Matrix.of fun a r ↦ W.haarState (v a p * star (w r q))

/-- Continuous linear map on `EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι` induced by
`W.haarIntertwinerMatrix v w p q`. -/
noncomputable def haarIntertwiner {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (v : Matrix ι ι W.A) (w : Matrix κ κ W.A) (p : ι) (q : κ) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
  scalarMatrixCLM (W.haarIntertwinerMatrix v w p q)

/-- For any two corepresentations `v` and `w`, `W.haarIntertwiner v w p q` intertwines `w` with
`v`. -/
theorem intertwines_haarIntertwiner {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsCorepresentation v) (hw : W.IsCorepresentation w) (p : ι) (q : κ) :
    W.Intertwines w v (W.haarIntertwiner v w p q) := by
  have hw_col (r t : κ) : ∑ s : κ, star (w s r) * w s t = if r = t then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Unitary.mem_iff.mp hw.1).1 r) t
  have hrel (a : ι) (s : κ) :
      ∑ b : ι, ∑ r : κ,
          W.haarState (v b p * star (w r q)) • (v a b * star (w s r)) =
        W.haarState (v a p * star (w s q)) • (1 : W.A) := by
    rw [← W.sliceRight_haarState_comul (v a p * star (w s q)), map_mul, map_star, hv.2.1 a p,
      hw.2.1 s q, star_sum, Finset.sum_mul]
    simp_rw [SpatialTensorProduct.star_tmul, Finset.mul_sum, SpatialTensorProduct.tmul_mul_tmul,
      map_sum, SpatialTensorProduct.sliceRight_tmul]
  have hident (a : ι) (t : κ) :
      ∑ b : ι, W.haarState (v b p * star (w t q)) • v a b =
        ∑ s : κ, W.haarState (v a p * star (w s q)) • w s t := by
    calc ∑ b : ι, W.haarState (v b p * star (w t q)) • v a b
        = ∑ b : ι, ∑ r : κ, W.haarState (v b p * star (w r q)) •
            (v a b * ∑ s : κ, star (w s r) * w s t) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp_rw [hw_col]
            rw [Fintype.sum_eq_single t (fun r hr ↦ by simp [hr])]
            simp
      _ = ∑ s : κ, (∑ b : ι, ∑ r : κ, W.haarState (v b p * star (w r q)) •
            (v a b * star (w s r))) * w s t := by
            have hstep : (∑ b : ι, ∑ r : κ, W.haarState (v b p * star (w r q)) •
                  (v a b * ∑ s : κ, star (w s r) * w s t)) =
                ∑ b : ι, ∑ s : κ, ∑ r : κ,
                  (W.haarState (v b p * star (w r q)) • (v a b * star (w s r))) * w s t := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum, Finset.smul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_mul_assoc, mul_assoc]
            rw [hstep, Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ by simp_rw [← Finset.sum_mul]
      _ = ∑ s : κ, W.haarState (v a p * star (w s q)) • w s t := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hrel a s, smul_mul_assoc, one_mul]
  rw [W.intertwines_iff_map_mul]
  intro φ
  rw [haarIntertwiner, clmToMatrix_scalarMatrixCLM]
  ext a t
  have hφ := congrArg φ (hident a t)
  simp only [map_sum, map_smul, smul_eq_mul] at hφ
  simpa [Matrix.mul_apply, haarIntertwinerMatrix, mul_comm] using hφ.symm

/-- **Kac–Schur Orthogonality (Inequivalent Case)**: matrix coefficients of inequivalent
irreducible corepresentations are pairwise orthogonal in `L²(W.haarState)`. -/
theorem haarState_irreducible_mul_star_of_not_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsIrreducibleCorep v) (hw : W.IsIrreducibleCorep w)
    (hne : ¬ W.AreEquivalentCoreps v w) (i j : ι) (k l : κ) :
    W.haarState (v i j * star (w k l)) = 0 := by
  have hne' : ¬ W.AreEquivalentCoreps w v := fun heq ↦ hne heq.symm
  rcases W.intertwines_eq_zero_or_bijective hw hv
      (W.intertwines_haarIntertwiner hv.1 hw.1 j l) with h0 | hbij
  · have hmat := congrArg clmToMatrix h0
    rw [haarIntertwiner, clmToMatrix_scalarMatrixCLM] at hmat
    have hentry := congrFun (congrFun hmat i) k
    simpa [haarIntertwinerMatrix, clmToMatrix] using hentry
  · exact False.elim (hne' ⟨_, hbij, W.intertwines_haarIntertwiner hv.1 hw.1 j l⟩)

/-- **Kac–Schur Orthogonality (Self Case)**: for any irreducible corepresentation `v` on `ℂ^ι`,
`∫_G v_{ij} v_{kl}^* = δ_{ik} δ_{jl} / |ι|`. -/
theorem haarState_irreducible_mul_star_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsIrreducibleCorep v) (i j k l : ι) :
    W.haarState (v i j * star (v k l)) =
      if i = k ∧ j = l then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  obtain ⟨c, hc⟩ := W.intertwines_self_eq_smul_id hv
    (W.intertwines_haarIntertwiner hv.1 hv.1 j l)
  have hmat := congrArg clmToMatrix hc
  rw [haarIntertwiner, clmToMatrix_scalarMatrixCLM] at hmat
  have hentry (a r : ι) :
      W.haarState (v a j * star (v r l)) = if a = r then c else 0 := by
    have h := congrFun (congrFun hmat a) r
    simpa [haarIntertwinerMatrix, clmToMatrix, PiLp.single_apply, eq_comm] using h
  have hsumL : ∑ a : ι, W.haarState (v a j * star (v a l)) = (Fintype.card ι : ℂ) * c := by
    simp [hentry]
  have hsumR : ∑ a : ι, W.haarState (v a j * star (v a l)) = if j = l then 1 else 0 := by
    calc ∑ a : ι, W.haarState (v a j * star (v a l))
        = ∑ a : ι, W.haarState (star (v a l) * v a j) :=
            Finset.sum_congr rfl fun a _ ↦ W.haarState_mul_comm _ _
      _ = W.haarState (∑ a : ι, star (v a l) * v a j) := (map_sum W.haarState _ _).symm
      _ = W.haarState (if l = j then 1 else 0) := by
            congr 1
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrFun (congrFun (Unitary.mem_iff.mp hv.1.1).1 l) j
      _ = if j = l then 1 else 0 := by
            by_cases hjl : j = l
            · simp [hjl, W.isCStarState_haarState.2]
            · have hlj : l ≠ j := Ne.symm hjl
              simp [hjl, hlj]
  have : Nonempty ι := hv.2.1
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_val : c = if j = l then (Fintype.card ι : ℂ)⁻¹ else 0 := by
    have hmul : (Fintype.card ι : ℂ) * c = if j = l then 1 else 0 := hsumL.symm.trans hsumR
    by_cases hjl : j = l
    · simp only [hjl, ↓reduceIte] at hmul ⊢
      exact eq_inv_of_mul_eq_one_right hmul
    · simp only [hjl, ↓reduceIte] at hmul ⊢
      exact (mul_eq_zero.mp hmul).resolve_left hcard_ne
  rw [hentry i k, hc_val]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- Coefficient subspace `𝒞(v) = span_ℂ {v_{ij} | i, j ∈ ι} ≤ W.A` of `v : Matrix ι ι W.A`. -/
noncomputable def coeffSubmodule {ι : Type*} (v : Matrix ι ι W.A) : Submodule ℂ W.A :=
  Submodule.span ℂ (Set.range fun p : ι × ι ↦ v p.1 p.2)

/-- The `(Fintype.card ι)^2` matrix entries `v_{ij}` of an irreducible corepresentation `v` are
linearly independent over `ℂ`. -/
theorem linearIndependent_irreducible_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsIrreducibleCorep v) :
    LinearIndependent ℂ (fun p : ι × ι ↦ v p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have : Nonempty ι := hv.2.1
  have hcard_ne : (Fintype.card ι : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h0 : W.haarState ((∑ p : ι × ι, g p • v p.1 p.2) * star (v q.1 q.2)) = 0 := by
    rw [hg, zero_mul, map_zero]
  rw [Finset.sum_mul, map_sum] at h0
  simp only [smul_mul_assoc, map_smul, smul_eq_mul, W.haarState_irreducible_mul_star_self hv,
    ← Prod.ext_iff] at h0
  rw [Fintype.sum_eq_single q (fun p hp ↦ by simp [hp])] at h0
  simp only [↓reduceIte] at h0
  exact (mul_eq_zero.mp h0).resolve_right hcard_ne

/-- **Peter–Weyl Dimension Formula**: for any irreducible corepresentation `v` on `ℂ^ι`,
`dim_ℂ 𝒞(v) = |ι|^2`. -/
theorem finrank_coeffSubmodule_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsIrreducibleCorep v) :
    Module.finrank ℂ (W.coeffSubmodule v) = Fintype.card ι ^ 2 := by
  let b := Module.Basis.span (W.linearIndependent_irreducible_entries hv)
  rw [coeffSubmodule, Module.finrank_eq_card_basis b, Fintype.card_prod, sq]

/-- Isometric block inclusion of the `a`-th summand into `EuclideanSpace ℂ (Σ b, Fin (d b))`. -/
noncomputable def sigmaBlockInclCLM {r : ℕ} (d : Fin r → ℕ) (a : Fin r) :
    EuclideanSpace ℂ (Fin (d a)) →L[ℂ] EuclideanSpace ℂ (Σ b : Fin r, Fin (d b)) :=
  scalarMatrixCLM (Matrix.of fun p k ↦ if h : p.1 = a then if (h ▸ p.2) = k then 1 else 0 else 0)

theorem sigmaBlockInclCLM_apply {r : ℕ} (d : Fin r → ℕ) (a : Fin r)
    (ξ : EuclideanSpace ℂ (Fin (d a))) (p : Σ b : Fin r, Fin (d b)) :
    sigmaBlockInclCLM d a ξ p = if h : p.1 = a then ξ (h ▸ p.2) else 0 := by
  rw [sigmaBlockInclCLM, scalarMatrixCLM_apply]
  simp only [Matrix.of_apply]
  by_cases hp : p.1 = a
  · simp only [hp, ↓reduceDIte]
    rw [Fintype.sum_eq_single (hp ▸ p.2)]
    · simp
    · intro k hk; simp [Ne.symm hk]
  · simp [hp]

theorem injective_sigmaBlockInclCLM {r : ℕ} (d : Fin r → ℕ) (a : Fin r) :
    Injective (sigmaBlockInclCLM d a) := by
  intro ξ η h
  ext k
  have hk := congrArg (fun x : EuclideanSpace ℂ (Σ b : Fin r, Fin (d b)) ↦ x ⟨a, k⟩) h
  simpa [sigmaBlockInclCLM_apply] using hk

theorem intertwines_sigmaBlockInclCLM {r : ℕ} {d : Fin r → ℕ}
    (w : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) W.A) (a : Fin r) :
    W.Intertwines (w a) (W.sigmaSumCorep w) (sigmaBlockInclCLM d a) := by
  intro φ
  ext ξ ⟨b, k⟩
  simp only [ContinuousLinearMap.comp_apply, sigmaBlockInclCLM_apply, corepSliceOp_apply,
    sigmaSumCorep, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceDIte]
    rw [Fintype.sum_eq_single b (fun c hc ↦ by simp [Ne.symm hc])]
    simp
  · simp only [hba, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hca : c = a
    · subst hca; simp [hba]
    · simp [hca]

/-- **Woronowicz Peter–Weyl Theorem (Part 2: Colored Tensor Embedding)**: every irreducible
corepresentation `v` embeds via an injective intertwiner into a colored tensor power
`W.coloredTensorCorep c`. -/
theorem exists_coloredTensor_embedding_of_irreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsIrreducibleCorep v) :
    ∃ (k : ℕ) (c : Fin k → Bool)
      (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)),
      Injective T ∧ W.Intertwines v (W.coloredTensorCorep c) T := by
  by_contra hno
  push Not at hno
  have : Nonempty ι := hv.2.1
  obtain ⟨i₀⟩ := hv.2.1
  have hcol0 : ∀ (k : ℕ) (c : Fin k → Bool) (p q : Fin k → Fin N),
      W.haarState (v i₀ i₀ * star (W.coloredProd c p q)) = 0 := by
    intro k c p q
    obtain ⟨r, d, w, e, Q, hQ, hw, heq⟩ :=
      W.exists_unitary_blockDiag_irreducible (W.isCorepresentation_coloredTensorCorep c)
    have hnot_equiv (a : Fin r) : ¬ W.AreEquivalentCoreps v (w a) := by
      rintro ⟨S, hSbij, hSint⟩
      let T₁ := (sigmaBlockInclCLM d a).comp S
      have hT₁_inj : Injective T₁ := (injective_sigmaBlockInclCLM d a).comp hSbij.1
      have hT₁_int : W.Intertwines v (W.sigmaSumCorep w) T₁ := fun φ ↦ by
        rw [ContinuousLinearMap.comp_assoc, hSint φ, ← ContinuousLinearMap.comp_assoc,
          W.intertwines_sigmaBlockInclCLM w a φ, ContinuousLinearMap.comp_assoc]
      let T₂ := (reindexCLM e).comp T₁
      have hT₂_inj : Injective T₂ := (bijective_reindexCLM e).1.comp hT₁_inj
      have hT₂_int : W.Intertwines v (W.conjByScalar Q (W.coloredTensorCorep c)) T₂ := fun φ ↦ by
        rw [heq, ContinuousLinearMap.comp_assoc, hT₁_int φ, ← ContinuousLinearMap.comp_assoc,
          W.intertwines_reindex e _ φ, ContinuousLinearMap.comp_assoc]
      let T₃ := (scalarMatrixCLM Q).comp T₂
      have hT₃_inj : Injective T₃ := (bijective_scalarMatrixCLM_of_unitary hQ).1.comp hT₂_inj
      have hT₃_int : W.Intertwines v (W.coloredTensorCorep c) T₃ := fun φ ↦ by
        rw [ContinuousLinearMap.comp_assoc, hT₂_int φ, ← ContinuousLinearMap.comp_assoc,
          W.intertwines_conjByScalar hQ _ φ, ContinuousLinearMap.comp_assoc]
      exact hno k c T₃ hT₃_inj hT₃_int
    have hblock0 (x y : Fin k → Fin N) :
        W.haarState (v i₀ i₀ * star ((Matrix.reindex e e (W.sigmaSumCorep w)) x y)) = 0 := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sigmaSumCorep, Matrix.of_apply]
      split_ifs with hxy
      · exact W.haarState_irreducible_mul_star_of_not_equiv hv (hw _) (hnot_equiv _) _ _ _ _
      · simp
    have hrec : W.coloredProd c p q =
        W.conjByScalar Qᴴ (Matrix.reindex e e (W.sigmaSumCorep w)) p q := by
      rw [← heq, W.conjByScalar_conjTranspose_cancel hQ]
      rfl
    rw [hrec, W.conjByScalar_apply, star_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [star_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [star_smul, mul_smul_comm, map_smul, hblock0 x y, smul_zero]
  have hcoord0 : ∀ x ∈ W.coordAlgebra, W.haarState (v i₀ i₀ * star x) = 0 := by
    intro x hx
    have hmem : x ∈ W.coordAlgebra.toSubalgebra.toSubmodule := hx
    rw [← W.span_coloredProd_eq_coordAlgebra] at hmem
    refine Submodule.span_induction
      (p := fun y _ ↦ W.haarState (v i₀ i₀ * star y) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨k, c, p, q, rfl⟩
      exact hcol0 k c p q
    · simp
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [star_add, mul_add, map_add, hy₁, hy₂, add_zero]
    · intro z y _ hy
      rw [star_smul, mul_smul_comm, map_smul, hy, smul_zero]
  have hall0 : ∀ y : W.A, W.haarState (v i₀ i₀ * y) = 0 := by
    have hcl : closure (W.coordAlgebra : Set W.A) ⊆
        {y : W.A | W.haarState (v i₀ i₀ * y) = 0} :=
      (isClosed_eq (W.haarState.continuous.comp (continuous_const.mul continuous_id))
        continuous_const).closure_subset_iff.mpr fun y hy ↦ by
          change W.haarState (v i₀ i₀ * y) = 0
          simpa only [star_star] using hcoord0 (star y) (star_mem hy)
    intro y
    refine hcl ?_
    rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
    trivial
  have hself := hall0 (star (v i₀ i₀))
  rw [W.haarState_irreducible_mul_star_self hv] at hself
  simp only [and_self, ↓reduceIte] at hself
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hself

private theorem irr_corep_mem_coordAlgebra {κ : Type*} [Fintype κ] [DecidableEq κ]
    {w : Matrix κ κ W.A} (hw : W.IsIrreducibleCorep w) (p q : κ) :
    w p q ∈ W.coordAlgebra := by
  obtain ⟨k, c, T, hTinj, hTint⟩ := W.exists_coloredTensor_embedding_of_irreducible hw
  obtain ⟨L₀, hL₀⟩ := T.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hTinj)
  let L : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ κ :=
    LinearMap.toContinuousLinearMap L₀
  have hLT : clmToMatrix L * clmToMatrix T = 1 := by
    rw [← clmToMatrix_comp]
    have hid : L.comp T = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ) := by
      apply ContinuousLinearMap.ext; intro ξ; exact LinearMap.congr_fun hL₀ ξ
    rw [hid, clmToMatrix_id]
  have hval : w p q =
      ∑ x : Fin k → Fin N, ∑ y : Fin k → Fin N,
        (clmToMatrix L p x * clmToMatrix T y q) • W.coloredProd c x y := by
    refine W.eq_of_forall_strongDual_eq fun φ ↦ ?_
    have hmap : w.map φ =
        clmToMatrix L * (W.coloredTensorCorep c).map φ * clmToMatrix T := by
      calc w.map φ = 1 * w.map φ := (Matrix.one_mul _).symm
        _ = clmToMatrix L * (clmToMatrix T * w.map φ) := by
              rw [← hLT, Matrix.mul_assoc]
        _ = clmToMatrix L * ((W.coloredTensorCorep c).map φ * clmToMatrix T) := by
              rw [(W.intertwines_iff_map_mul _ _ _).mp hTint φ]
        _ = clmToMatrix L * (W.coloredTensorCorep c).map φ * clmToMatrix T := by
              rw [Matrix.mul_assoc]
    have hpq := congrFun (congrFun hmap p) q
    simp only [Matrix.map_apply, Matrix.mul_apply, coloredTensorCorep_apply,
      Finset.sum_mul, map_sum, map_smul, smul_eq_mul] at hpq ⊢
    rw [hpq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hval]
  exact W.coordAlgebra.sum_mem fun x _ ↦ W.coordAlgebra.sum_mem fun y _ ↦
    W.coordAlgebra.smul_mem (W.coloredProd_mem_coordAlgebra c x y) _

/-- **Automatic Algebraic Regularity**: every matrix entry `v i j` of any finite-dimensional
unitary corepresentation `v` belongs to the dense coordinate Hopf `*`-algebra `W.coordAlgebra`. -/
theorem corep_mem_coordAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) (i j : ι) :
    v i j ∈ W.coordAlgebra := by
  obtain ⟨r, d, w, e, Q, hQ, hw, heq⟩ := W.exists_unitary_blockDiag_irreducible hv
  have hrec : v i j = W.conjByScalar Qᴴ (Matrix.reindex e e (W.sigmaSumCorep w)) i j := by
    rw [← heq, W.conjByScalar_conjTranspose_cancel hQ]
  rw [hrec, W.conjByScalar_apply]
  refine W.coordAlgebra.sum_mem fun x _ ↦ W.coordAlgebra.sum_mem fun y _ ↦
    W.coordAlgebra.smul_mem ?_ _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sigmaSumCorep, Matrix.of_apply]
  split_ifs
  · exact W.irr_corep_mem_coordAlgebra (hw _) _ _
  · exact W.coordAlgebra.zero_mem

/-- **Woronowicz Peter–Weyl Theorem (Part 3: Dense Coordinate Decomposition)**: `W.coordAlgebra`
equals the `ℂ`-linear span of the matrix-coefficient subspaces `W.coeffSubmodule w` over all
finite-dimensional irreducible corepresentations `w`. -/
theorem span_irreducible_coeffSubmodule_eq_coordAlgebra :
    (⨆ (d : ℕ) (w : {M : Matrix (Fin d) (Fin d) W.A // W.IsIrreducibleCorep M}),
      W.coeffSubmodule w.1) = W.coordAlgebra.toSubalgebra.toSubmodule := by
  let S := ⨆ (d : ℕ) (w : {M : Matrix (Fin d) (Fin d) W.A // W.IsIrreducibleCorep M}),
    W.coeffSubmodule w.1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun d ↦ iSup_le fun w ↦ ?_
    rw [coeffSubmodule, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact W.corep_mem_coordAlgebra w.2.1 i j
  · rw [← W.span_coloredProd_eq_coordAlgebra, Submodule.span_le]
    rintro _ ⟨k, c, p, q, rfl⟩
    obtain ⟨r, d, w, e, Q, hQ, hw, heq⟩ :=
      W.exists_unitary_blockDiag_irreducible (W.isCorepresentation_coloredTensorCorep c)
    have hrec : W.coloredProd c p q =
        W.conjByScalar Qᴴ (Matrix.reindex e e (W.sigmaSumCorep w)) p q := by
      rw [← heq, W.conjByScalar_conjTranspose_cancel hQ]; rfl
    rw [hrec, W.conjByScalar_apply]
    refine S.sum_mem fun x _ ↦ S.sum_mem fun y _ ↦ S.smul_mem _ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sigmaSumCorep, Matrix.of_apply]
    split_ifs with hxy
    · exact Submodule.mem_iSup_of_mem (d (e.symm x).1)
        (Submodule.mem_iSup_of_mem ⟨w (e.symm x).1, hw (e.symm x).1⟩
          (Submodule.subset_span ⟨⟨(e.symm x).2, hxy ▸ (e.symm y).2⟩, rfl⟩))
    · exact S.zero_mem

/-- Character `χ_v = ∑_i v_{ii}` of a finite-dimensional corepresentation `v : Matrix ι ι W.A`. -/
def corepChar {ι : Type*} [Fintype ι] (v : Matrix ι ι W.A) : W.A :=
  Matrix.trace v

theorem corepChar_def {ι : Type*} [Fintype ι] (v : Matrix ι ι W.A) :
    W.corepChar v = Matrix.trace v :=
  rfl

theorem corepChar_mem_coordAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    W.corepChar v ∈ W.coordAlgebra :=
  W.coordAlgebra.sum_mem fun i _ ↦ W.corep_mem_coordAlgebra hv i i

/-- Equivalent corepresentations have equal characters in `W.A`. -/
theorem corepChar_eq_of_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (h : W.AreEquivalentCoreps v w) : W.corepChar v = W.corepChar w := by
  obtain ⟨T, hbij, hT⟩ := h
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ κ :=
    LinearEquiv.ofBijective T.toLinearMap hbij
  let S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hST : clmToMatrix S * clmToMatrix T = 1 := by
    rw [← clmToMatrix_comp]
    have hid : S.comp T = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
      apply ContinuousLinearMap.ext; intro ξ; exact e.symm_apply_apply ξ
    rw [hid, clmToMatrix_id]
  refine W.eq_of_forall_strongDual_eq fun φ ↦ ?_
  have htr : Matrix.trace (v.map φ) = Matrix.trace (w.map φ) := by
    calc Matrix.trace (v.map φ)
        = Matrix.trace ((clmToMatrix S * clmToMatrix T) * v.map φ) := by
            rw [hST, Matrix.one_mul]
      _ = Matrix.trace (clmToMatrix S * (w.map φ * clmToMatrix T)) := by
            rw [Matrix.mul_assoc, (W.intertwines_iff_map_mul _ _ _).mp hT φ]
      _ = Matrix.trace (clmToMatrix T * clmToMatrix S * w.map φ) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      _ = Matrix.trace (w.map φ) := by
            have hTS : clmToMatrix T * clmToMatrix S = 1 := by
              rw [← clmToMatrix_comp]
              have hid : T.comp S = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ) := by
                apply ContinuousLinearMap.ext; intro η; exact e.apply_symm_apply η
              rw [hid, clmToMatrix_id]
            rw [hTS, Matrix.one_mul]
  simpa [corepChar, Matrix.trace, Matrix.diag] using htr

/-- **Woronowicz Peter–Weyl Theorem (Part 4a: Character Normality)**: the character of any
irreducible corepresentation has unit `L²(W.haarState)` norm. -/
theorem haarState_corepChar_mul_star_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsIrreducibleCorep v) :
    W.haarState (W.corepChar v * star (W.corepChar v)) = 1 := by
  have : Nonempty ι := hv.2.1
  simp only [corepChar, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum,
    map_sum, W.haarState_irreducible_mul_star_self hv, and_self, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **Woronowicz Peter–Weyl Theorem (Part 4b: Character Orthogonality)**: characters of
inequivalent irreducible corepresentations are orthogonal in `L²(W.haarState)`. -/
theorem haarState_corepChar_mul_star_of_not_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsIrreducibleCorep v) (hw : W.IsIrreducibleCorep w)
    (hne : ¬ W.AreEquivalentCoreps v w) :
    W.haarState (W.corepChar v * star (W.corepChar w)) = 0 := by
  simp only [corepChar, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum,
    map_sum, W.haarState_irreducible_mul_star_of_not_equiv hv hw hne, Finset.sum_const_zero]

end KacSchurAndPeterWeyl

end CStarAlgebra.WoronowiczAlgebra
