module

public import PaperLib.NumericalAnalysis.LinearAlgebra.PalindromicPencil.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Anti-Triangular Schur Decomposition and Reciprocal Eigenvalue Ordering

This module establishes the anti-triangular Schur normal form for transpose-palindromic linear
matrix pencils $(M, M^\top)$ over $\mathbb{C}$ together with the algebraic determinant
factorization and reciprocal eigenvalue pairing for arbitrary anti-triangular pencils over
commutative rings and fields:

1. **Anti-triangular matrices (`Matrix`)**:
   `Matrix.IsAntiTriangular`, algebraic closure properties (transposition, entrywise maps, zero,
   addition, negation, subtraction, scalar multiplication), base cases $N \le 1$, and exact
   border-and-interior decomposition on `Fin (m + 2)`.
2. **Unitary anti-triangular transpose-congruence over $\mathbb{C}$ (`Matrix`)**:
   `Matrix.exists_unitary_transpose_mul_isAntiTriangular`, proving that every square complex
   matrix $M \in M_{N \times N}(\mathbb{C})$ admits a unitary matrix $U \in U(N)$ such that
   $U^\top M U$ is anti-triangular (strictly zero above the main anti-diagonal $i + j = N - 1$).
3. **Anti-diagonal determinant factorization and reciprocal eigenvalue ordering (`Matrix`)**:
   `Matrix.addPencilDet_of_isAntiTriangular`, `Matrix.antiTriangularEigenvalue`,
   `Matrix.antiTriangularEigenvalue_rev`, `Matrix.addPencilSpectrum_eq_of_isAntiTriangular`, and
   `Matrix.exists_unitary_addPencilSpectrum_eq_antiTriangularEigenvalue`.
4. **Non-degenerate `Fin 2` positive and negative witnesses (`Matrix`)**:
   `Matrix.antiTriangularWitness`, `Matrix.singularAntiTriangularWitness`, and verification of
   their regularity, spectral, and non-anti-triangular properties.

## Main declarations

* `Matrix.IsAntiTriangular`, `Matrix.isAntiTriangular_transpose_iff`,
  `Matrix.isAntiTriangular_succ_succ_iff`.
* `Matrix.exists_unitary_transpose_mul_isAntiTriangular`.
* `Matrix.addPencilDet_of_isAntiTriangular`, `Matrix.antiTriangularEigenvalue`,
  `Matrix.antiTriangularEigenvalue_rev`, `Matrix.addPencilSpectrum_eq_of_isAntiTriangular`,
  `Matrix.exists_unitary_addPencilSpectrum_eq_antiTriangularEigenvalue`.
* `Matrix.antiTriangularWitness`, `Matrix.isAntiTriangular_antiTriangularWitness`,
  `Matrix.addPencilSpectrum_antiTriangularWitness`, `Matrix.not_isAntiTriangular_one_fin_two`,
  `Matrix.singularAntiTriangularWitness`,
  `Matrix.isAntiTriangular_singularAntiTriangularWitness_and_not_regular`.
-/

public section

open scoped Polynomial Matrix OnePoint InnerProductSpace

namespace Matrix

/-! ### Anti-triangular matrices -/

section AntiTriangular

variable {N : ℕ} {R S α : Type*}

/-- A square matrix `Rmat : Matrix (Fin N) (Fin N) R` is *anti-triangular* if every entry strictly
above the main anti-diagonal vanishes: `Rmat i j = 0` whenever `i + j + 1 < N`. -/
@[expose] def IsAntiTriangular [Zero R] (Rmat : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, i.1 + j.1 + 1 < N → Rmat i j = 0

/-- Definitional expansion of `Matrix.IsAntiTriangular`. -/
theorem isAntiTriangular_def [Zero R] (Rmat : Matrix (Fin N) (Fin N) R) :
    IsAntiTriangular Rmat = ∀ i j : Fin N, i.1 + j.1 + 1 < N → Rmat i j = 0 := rfl

/-- Entrywise characterization of `Matrix.IsAntiTriangular`. -/
theorem isAntiTriangular_iff [Zero R] {Rmat : Matrix (Fin N) (Fin N) R} :
    IsAntiTriangular Rmat ↔ ∀ i j : Fin N, i.1 + j.1 + 1 < N → Rmat i j = 0 := Iff.rfl

/-- An anti-triangular matrix vanishes at `(i, j)` whenever `i + j + 1 < N`. -/
theorem IsAntiTriangular.apply_of_add_lt [Zero R] {Rmat : Matrix (Fin N) (Fin N) R}
    (h : IsAntiTriangular Rmat) {i j : Fin N} (hij : i.1 + j.1 + 1 < N) : Rmat i j = 0 :=
  h i j hij

/-- Transposition preserves anti-triangularity. -/
theorem IsAntiTriangular.transpose [Zero R] {Rmat : Matrix (Fin N) (Fin N) R}
    (h : IsAntiTriangular Rmat) : IsAntiTriangular Rmatᵀ :=
  fun i j hij ↦ h j i (by omega)

/-- A matrix transpose is anti-triangular if and only if the matrix itself is anti-triangular. -/
theorem isAntiTriangular_transpose_iff [Zero R] {Rmat : Matrix (Fin N) (Fin N) R} :
    IsAntiTriangular Rmatᵀ ↔ IsAntiTriangular Rmat :=
  ⟨fun h ↦ by simpa using h.transpose, IsAntiTriangular.transpose⟩

/-- Entrywise maps sending `0` to `0` preserve anti-triangularity. -/
theorem IsAntiTriangular.map {F : Type*} [Zero R] [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    (f : F) {Rmat : Matrix (Fin N) (Fin N) R} (h : IsAntiTriangular Rmat) :
    IsAntiTriangular (Rmat.map f) :=
  fun i j hij ↦ by rw [Matrix.map_apply, h i j hij, map_zero]

/-- The zero matrix is anti-triangular. -/
theorem isAntiTriangular_zero [Zero R] : IsAntiTriangular (0 : Matrix (Fin N) (Fin N) R) :=
  fun _ _ _ ↦ rfl

/-- The sum of two anti-triangular matrices is anti-triangular. -/
theorem IsAntiTriangular.add [AddZeroClass R] {A B : Matrix (Fin N) (Fin N) R}
    (hA : IsAntiTriangular A) (hB : IsAntiTriangular B) : IsAntiTriangular (A + B) :=
  fun i j hij ↦ by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

/-- The negation of an anti-triangular matrix is anti-triangular. -/
theorem IsAntiTriangular.neg [AddGroup R] {A : Matrix (Fin N) (Fin N) R}
    (hA : IsAntiTriangular A) : IsAntiTriangular (-A) :=
  fun i j hij ↦ by rw [Matrix.neg_apply, hA i j hij, neg_zero]

/-- The difference of two anti-triangular matrices is anti-triangular. -/
theorem IsAntiTriangular.sub [AddGroup R] {A B : Matrix (Fin N) (Fin N) R}
    (hA : IsAntiTriangular A) (hB : IsAntiTriangular B) : IsAntiTriangular (A - B) :=
  fun i j hij ↦ by rw [Matrix.sub_apply, hA i j hij, hB i j hij, sub_zero]

/-- Scalar multiplication preserves anti-triangularity. -/
theorem IsAntiTriangular.smul [Zero R] [SMulZeroClass α R] (c : α) {A : Matrix (Fin N) (Fin N) R}
    (hA : IsAntiTriangular A) : IsAntiTriangular (c • A) :=
  fun i j hij ↦ by rw [Matrix.smul_apply, hA i j hij, smul_zero]

/-- Every `N × N` matrix with `N ≤ 1` is vacuously anti-triangular. -/
theorem isAntiTriangular_of_le_one [Zero R] (hN : N ≤ 1) (Rmat : Matrix (Fin N) (Fin N) R) :
    IsAntiTriangular Rmat :=
  fun _ _ hij ↦ by omega

/-- Border-and-interior characterization of anti-triangularity on `Fin (m + 2)`: a matrix `M` is
anti-triangular if and only if its first column vanishes in rows `0, …, m`, its first row vanishes
in columns `0, …, m`, and its interior `m × m` submatrix on indices `1, …, m` is anti-triangular. -/
theorem isAntiTriangular_succ_succ_iff [Zero R] {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    IsAntiTriangular M ↔
      (∀ k : Fin (m + 1), M k.castSucc 0 = 0) ∧
      (∀ k : Fin (m + 1), M 0 k.castSucc = 0) ∧
      IsAntiTriangular
        (M.submatrix (fun i : Fin m ↦ i.succ.castSucc) (fun j : Fin m ↦ j.succ.castSucc)) := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hcol, hrow, hmid⟩ i j hij ↦ ?_⟩
  · intro k
    exact h k.castSucc 0 (by simp; omega)
  · intro k
    exact h 0 k.castSucc (by simp; omega)
  · intro i j hij
    exact h i.succ.castSucc j.succ.castSucc (by simp; omega)
  · by_cases hi : i = 0
    · subst hi
      have hj : j.1 < m + 1 := by simp at hij; omega
      simpa using hrow ⟨j.1, hj⟩
    · by_cases hj : j = 0
      · subst hj
        have hi' : i.1 < m + 1 := by simp at hij; omega
        simpa using hcol ⟨i.1, hi'⟩
      · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
        have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)
        have him : i.1 - 1 < m := by omega
        have hjm : j.1 - 1 < m := by omega
        have hid : (⟨i.1 - 1, him⟩ : Fin m).succ.castSucc = i := by ext; simp; omega
        have hjd : (⟨j.1 - 1, hjm⟩ : Fin m).succ.castSucc = j := by ext; simp; omega
        rw [← hid, ← hjd]
        exact hmid ⟨i.1 - 1, him⟩ ⟨j.1 - 1, hjm⟩ (by dsimp; omega)

/-- Anti-diagonal block preservation: if `M : Matrix (Fin (m + 2)) (Fin (m + 2)) R` has zeros in
`(k.castSucc, 0)` and `(0, k.castSucc)` for `k : Fin (m + 1)` and an anti-triangular interior
`m × m` submatrix, then `M` is anti-triangular. -/
theorem IsAntiTriangular.of_border_zero_and_middle [Zero R] {m : ℕ}
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) R}
    (hcol : ∀ k : Fin (m + 1), M k.castSucc 0 = 0)
    (hrow : ∀ k : Fin (m + 1), M 0 k.castSucc = 0)
    (hmid : IsAntiTriangular
      (M.submatrix (fun i : Fin m ↦ i.succ.castSucc) (fun j : Fin m ↦ j.succ.castSucc))) :
    IsAntiTriangular M :=
  (isAntiTriangular_succ_succ_iff M).mpr ⟨hcol, hrow, hmid⟩

end AntiTriangular

/-! ### Unitary anti-triangular transpose-congruence over `ℂ` -/

section UnitarySchur

private theorem exists_isotropic_collinear_of_det_transpose_eq_zero {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (hdet : Mᵀ.det = 0) :
    ∃ v : Fin N → ℂ, v ≠ 0 ∧ dotProduct v (M *ᵥ v) = 0 ∧
      ∃ w : Fin N → ℂ, (∃ a : ℂ, M *ᵥ v = a • w) ∧ (∃ b : ℂ, Mᵀ *ᵥ v = b • w) := by
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_, M *ᵥ v, ⟨1, (one_smul _ _).symm⟩, ⟨0, by simp [hMv]⟩⟩
  calc
    dotProduct v (M *ᵥ v) = dotProduct (v ᵥ* M) v := dotProduct_mulVec v M v
    _ = dotProduct (Mᵀ *ᵥ v) v := by rw [mulVec_transpose]
    _ = 0 := by simp [hMv]

private theorem exists_isotropic_collinear_of_hasEigenvalue_ne_one {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (hdet : Mᵀ.det ≠ 0) {μ : ℂ} (hμ : μ ≠ 1)
    (heig : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M) : Module.End ℂ _) μ) :
    ∃ v : Fin N → ℂ, v ≠ 0 ∧ dotProduct v (M *ᵥ v) = 0 ∧
      ∃ w : Fin N → ℂ, (∃ a : ℂ, M *ᵥ v = a • w) ∧ (∃ b : ℂ, Mᵀ *ᵥ v = b • w) := by
  have hMA : Mᵀ * (Mᵀ⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hdet), one_mul]
  rw [Module.End.hasEigenvalue_iff] at heig
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  rw [Module.End.mem_eigenspace_iff, Matrix.toLinAlgEquiv'_apply] at hv_mem
  have hMv : M *ᵥ v = μ • (Mᵀ *ᵥ v) := by
    calc
      M *ᵥ v = (Mᵀ * (Mᵀ⁻¹ * M)) *ᵥ v := by rw [hMA]
      _ = Mᵀ *ᵥ ((Mᵀ⁻¹ * M) *ᵥ v) := (Matrix.mulVec_mulVec v Mᵀ (Mᵀ⁻¹ * M)).symm
      _ = Mᵀ *ᵥ (μ • v) := by rw [hv_mem]
      _ = μ • (Mᵀ *ᵥ v) := Matrix.mulVec_smul Mᵀ μ v
  have hdot_symm : dotProduct v (M *ᵥ v) = dotProduct v (Mᵀ *ᵥ v) := by
    calc
      dotProduct v (M *ᵥ v) = dotProduct (v ᵥ* M) v := dotProduct_mulVec v M v
      _ = dotProduct (Mᵀ *ᵥ v) v := by rw [mulVec_transpose]
      _ = dotProduct v (Mᵀ *ᵥ v) := dotProduct_comm (Mᵀ *ᵥ v) v
  have hdot : dotProduct v (M *ᵥ v) = 0 := by
    have h1 : (1 - μ) * dotProduct v (M *ᵥ v) = 0 := by
      calc
        (1 - μ) * dotProduct v (M *ᵥ v)
            = dotProduct v (M *ᵥ v) - μ * dotProduct v (M *ᵥ v) := by ring
        _ = dotProduct v (M *ᵥ v) - μ * dotProduct v (Mᵀ *ᵥ v) := by rw [hdot_symm]
        _ = dotProduct v (M *ᵥ v) - dotProduct v (μ • (Mᵀ *ᵥ v)) := by
          rw [dotProduct_smul, smul_eq_mul]
        _ = 0 := by rw [← hMv, sub_self]
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hμ.symm)
  exact ⟨v, hv0, hdot, Mᵀ *ᵥ v, ⟨μ, hMv⟩, ⟨1, (one_smul _ _).symm⟩⟩

private theorem pow_card_sub_one_eq_zero_of_only_eigenvalue_one {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ)
    (honly : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ _) μ → μ = 1) :
    (A - 1) ^ N = 0 := by
  let p : ℂ[X] := A.charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic A
  have hp_deg : p.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hroots_one : ∀ μ ∈ p.roots, μ = 1 := by
    intro μ hμ
    have heval : (Matrix.scalar (Fin N) μ - A).det = 0 := by
      rw [← Matrix.eval_charpoly A μ]
      exact (Polynomial.mem_roots hp_monic.ne_zero).mp hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
    have hAv : A *ᵥ v = μ • v := by
      have hsub : μ • v - A *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv
      exact (sub_eq_zero.mp hsub).symm
    apply honly μ
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLinAlgEquiv' A : Module.End ℂ _) μ := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLinAlgEquiv'_apply]
      exact hAv
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv0 hv_mem
  have hcard_roots : p.roots.card = N := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hp_deg]
  have hp_eq : p = (Polynomial.X - 1) ^ N := by
    have hsplits : p.Splits := IsAlgClosed.splits p
    have hprod := hsplits.eq_prod_roots_of_monic hp_monic
    have hmap : p.roots.map (fun a ↦ Polynomial.X - Polynomial.C a) =
        Multiset.replicate p.roots.card (Polynomial.X - Polynomial.C (1 : ℂ)) := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun q hq ↦ ?_⟩
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hq
      rw [hroots_one μ hμ]
    rw [hprod, hmap, Multiset.prod_replicate, hcard_roots, Polynomial.C_1]
  have haeval : Polynomial.aeval A p = 0 := Matrix.aeval_self_charpoly A
  rw [hp_eq, map_pow, map_sub, Polynomial.aeval_X, map_one] at haeval
  exact haeval

private theorem exists_isotropic_quadratic_root (c₀₀ c₀₁ c₁₀ c₁₁ : ℂ) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ c₀₀ * x ^ 2 + (c₀₁ + c₁₀) * x * y + c₁₁ * y ^ 2 = 0 := by
  by_cases hc₀₀ : c₀₀ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc₀₀]⟩
  · let q : ℂ[X] :=
      Polynomial.C c₀₀ * Polynomial.X ^ 2 +
        Polynomial.C (c₀₁ + c₁₀) * Polynomial.X + Polynomial.C c₁₁
    have hcoeff2 : q.coeff 2 = c₀₀ := by
      simp [q, Polynomial.coeff_C_mul]
    have hdeg2 : q.natDegree = 2 := by
      have hle : q.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hcoeff2 ▸ hc₀₀))
    have hdeg_ne : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree
        (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)), hdeg2]
      simp
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hdeg_ne
    refine ⟨x, 1, Or.inr one_ne_zero, ?_⟩
    simpa [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using hx

private theorem exists_isotropic_collinear_of_finrank_ker_ge_two {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hdet : Mᵀ.det ≠ 0)
    (hker : 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1)))) :
    ∃ v : Fin (m + 2) → ℂ, v ≠ 0 ∧ dotProduct v (M *ᵥ v) = 0 ∧
      ∃ w : Fin (m + 2) → ℂ, (∃ a : ℂ, M *ᵥ v = a • w) ∧ (∃ b : ℂ, Mᵀ *ᵥ v = b • w) := by
  let g := Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1)
  change 2 ≤ Module.finrank ℂ (LinearMap.ker g) at hker
  have hMA : Mᵀ * (Mᵀ⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hdet), one_mul]
  let b := Module.finBasis ℂ (LinearMap.ker g)
  let i₀ : Fin (Module.finrank ℂ (LinearMap.ker g)) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ (LinearMap.ker g)) := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : Fin (m + 2) → ℂ := (b i₀ : Fin (m + 2) → ℂ)
  let e₁ : Fin (m + 2) → ℂ := (b i₁ : Fin (m + 2) → ℂ)
  obtain ⟨x, y, hxy, hquad⟩ := exists_isotropic_quadratic_root
    (dotProduct e₀ (M *ᵥ e₀)) (dotProduct e₀ (M *ᵥ e₁))
    (dotProduct e₁ (M *ᵥ e₀)) (dotProduct e₁ (M *ᵥ e₁))
  let v : Fin (m + 2) → ℂ := x • e₀ + y • e₁
  have hv0 : v ≠ 0 := by
    intro hv
    have hv_sub : x • b i₀ + y • b i₁ = 0 := Subtype.ext hv
    have hli := b.linearIndependent
    have h0 := Fintype.linearIndependent_iff.mp hli
      (fun i ↦ if i = i₀ then x else if i = i₁ then y else 0)
    have hsum : ∑ i, (if i = i₀ then x else if i = i₁ then y else 0) • b i =
        x • b i₀ + y • b i₁ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
          (if i = i₀ then x else if i = i₁ then y else 0) • b i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have h0' : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [h0', h1]
      simp only [↓reduceIte, hi_ne.symm, hrest, add_zero]
    rw [hsum] at h0
    rcases hxy with hx0 | hy0
    · exact hx0 (by simpa using h0 hv_sub i₀)
    · exact hy0 (by simpa [hi_ne.symm] using h0 hv_sub i₁)
  have hv_ker : v ∈ LinearMap.ker g :=
    Submodule.add_mem _ (Submodule.smul_mem _ x (b i₀).2) (Submodule.smul_mem _ y (b i₁).2)
  have hAv : (Mᵀ⁻¹ * M) *ᵥ v = v := by
    rw [LinearMap.mem_ker, Matrix.toLinAlgEquiv'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hv_ker
    exact hv_ker
  have hMv : M *ᵥ v = Mᵀ *ᵥ v := by
    calc
      M *ᵥ v = (Mᵀ * (Mᵀ⁻¹ * M)) *ᵥ v := by rw [hMA]
      _ = Mᵀ *ᵥ ((Mᵀ⁻¹ * M) *ᵥ v) := (Matrix.mulVec_mulVec v Mᵀ (Mᵀ⁻¹ * M)).symm
      _ = Mᵀ *ᵥ v := by rw [hAv]
  have hdot : dotProduct v (M *ᵥ v) = 0 := by
    have hexp : dotProduct (x • e₀ + y • e₁) (M *ᵥ (x • e₀ + y • e₁)) =
        dotProduct e₀ (M *ᵥ e₀) * x ^ 2 +
          (dotProduct e₀ (M *ᵥ e₁) + dotProduct e₁ (M *ᵥ e₀)) * x * y +
          dotProduct e₁ (M *ᵥ e₁) * y ^ 2 := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    simpa [v, hexp] using hquad
  exact ⟨v, hv0, hdot, M *ᵥ v, ⟨1, (one_smul _ _).symm⟩, ⟨1, by rw [one_smul, hMv]⟩⟩

private theorem exists_isotropic_collinear_of_finrank_ker_eq_one {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hdet : Mᵀ.det ≠ 0)
    (hnil : (Mᵀ⁻¹ * M - 1) ^ (m + 2) = 0)
    (hker : Module.finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1))) = 1) :
    ∃ v : Fin (m + 2) → ℂ, v ≠ 0 ∧ dotProduct v (M *ᵥ v) = 0 ∧
      ∃ w : Fin (m + 2) → ℂ, (∃ a : ℂ, M *ᵥ v = a • w) ∧ (∃ b : ℂ, Mᵀ *ᵥ v = b • w) := by
  classical
  let g : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 2) → ℂ) := Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1)
  change Module.finrank ℂ (LinearMap.ker g) = 1 at hker
  have hMA : Mᵀ * (Mᵀ⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hdet), one_mul]
  have hgnil : g ^ (m + 2) = 0 := by
    change (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1)) ^ (m + 2) = 0
    rw [← map_pow, hnil, map_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  rw [hker, Module.finrank_pi, Fintype.card_fin] at hrk
  have hrange_ne : LinearMap.range g ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hrk
    omega
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
  have hm2 : m + 1 + 1 = m + 2 := by omega
  have hgnil' : (g ^ (m + 1 + 1)) y₀ = 0 := by
    have hpow : g ^ (m + 1 + 1) = g ^ (m + 2) := congrArg (fun n ↦ g ^ n) hm2
    rw [hpow, hgnil, LinearMap.zero_apply]
  have hex_k : ∃ k : ℕ, (g ^ (k + 1)) y₀ = 0 := ⟨m + 1, hgnil'⟩
  have hk_spec0 : (g ^ (Nat.find hex_k + 1)) y₀ = 0 := Nat.find_spec hex_k
  have hk_min0 : ∀ j < Nat.find hex_k, (g ^ (j + 1)) y₀ ≠ 0 :=
    fun j hj ↦ Nat.find_min hex_k hj
  generalize Nat.find hex_k = k at hk_spec0 hk_min0
  let v : Fin (m + 2) → ℂ := (g ^ k) y₀
  have hv0 : v ≠ 0 := by
    cases k with
    | zero => simpa [v] using hy₀_ne
    | succ k' => exact hk_min0 k' (Nat.lt_succ_self k')
  have hv_ker : g v = 0 := by
    simpa [v, pow_succ'] using hk_spec0
  have hv_range : v ∈ LinearMap.range g := by
    dsimp only [v]
    induction k with
    | zero => simpa using hy₀_mem
    | succ k' _ =>
      rw [pow_succ']
      exact LinearMap.mem_range_self g _
  obtain ⟨u, hu⟩ := hv_range
  have hAv : (Mᵀ⁻¹ * M) *ᵥ v = v := by
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
    exact hv_ker
  have hMv : M *ᵥ v = Mᵀ *ᵥ v := by
    calc
      M *ᵥ v = (Mᵀ * (Mᵀ⁻¹ * M)) *ᵥ v := by rw [hMA]
      _ = Mᵀ *ᵥ ((Mᵀ⁻¹ * M) *ᵥ v) := (Matrix.mulVec_mulVec v Mᵀ (Mᵀ⁻¹ * M)).symm
      _ = Mᵀ *ᵥ v := by rw [hAv]
  have hMtv_u : Mᵀ *ᵥ v = (M - Mᵀ) *ᵥ u := by
    have hgu : (Mᵀ⁻¹ * M - 1) *ᵥ u = v := by
      rw [← Matrix.toLinAlgEquiv'_apply]
      exact hu
    calc
      Mᵀ *ᵥ v = Mᵀ *ᵥ ((Mᵀ⁻¹ * M - 1) *ᵥ u) := by rw [hgu]
      _ = (Mᵀ * (Mᵀ⁻¹ * M - 1)) *ᵥ u := Matrix.mulVec_mulVec u Mᵀ (Mᵀ⁻¹ * M - 1)
      _ = (Mᵀ * (Mᵀ⁻¹ * M) - Mᵀ * 1) *ᵥ u := by rw [Matrix.mul_sub]
      _ = (M - Mᵀ) *ᵥ u := by rw [hMA, Matrix.mul_one]
  have hdot : dotProduct v (M *ᵥ v) = 0 := by
    calc
      dotProduct v (M *ᵥ v) = dotProduct v (Mᵀ *ᵥ v) := by rw [hMv]
      _ = dotProduct v ((M - Mᵀ) *ᵥ u) := by rw [hMtv_u]
      _ = dotProduct (v ᵥ* (M - Mᵀ)) u := dotProduct_mulVec v (M - Mᵀ) u
      _ = dotProduct ((M - Mᵀ)ᵀ *ᵥ v) u := by rw [mulVec_transpose]
      _ = dotProduct ((Mᵀ - M) *ᵥ v) u := by rw [Matrix.transpose_sub, Matrix.transpose_transpose]
      _ = dotProduct (Mᵀ *ᵥ v - M *ᵥ v) u := by rw [Matrix.sub_mulVec]
      _ = 0 := by rw [hMv, sub_self, zero_dotProduct]
  exact ⟨v, hv0, hdot, M *ᵥ v, ⟨1, (one_smul _ _).symm⟩, ⟨1, by rw [one_smul, hMv]⟩⟩

private theorem exists_isotropic_collinear_vec {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    ∃ v : Fin (m + 2) → ℂ, v ≠ 0 ∧ dotProduct v (M *ᵥ v) = 0 ∧
      ∃ w : Fin (m + 2) → ℂ, (∃ a : ℂ, M *ᵥ v = a • w) ∧ (∃ b : ℂ, Mᵀ *ᵥ v = b • w) := by
  by_cases hdet : Mᵀ.det = 0
  · exact exists_isotropic_collinear_of_det_transpose_eq_zero M hdet
  · by_cases hex : ∃ μ : ℂ, μ ≠ 1 ∧
        Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M) : Module.End ℂ _) μ
    · obtain ⟨μ, hμ, heig⟩ := hex
      exact exists_isotropic_collinear_of_hasEigenvalue_ne_one M hdet hμ heig
    · have honly : ∀ μ : ℂ,
          Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M) : Module.End ℂ _) μ →
            μ = 1 := by
        intro μ hμ
        by_contra hne
        exact hex ⟨μ, hne, hμ⟩
      have hnil := pow_card_sub_one_eq_zero_of_only_eigenvalue_one (Mᵀ⁻¹ * M) honly
      let g : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 2) → ℂ) := Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1)
      have hgnil : g ^ (m + 2) = 0 := by
        change (Matrix.toLinAlgEquiv' (Mᵀ⁻¹ * M - 1)) ^ (m + 2) = 0
        rw [← map_pow, hnil, map_zero]
      have hker_ne : LinearMap.ker g ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hbot
        have hinj_pow : Function.Injective (g ^ (m + 2)) := by
          have hiter : ∀ n : ℕ, (⇑(g ^ n)) = (⇑g)^[n] := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              funext x
              rw [pow_succ', Function.iterate_succ']
              exact congrArg g (congrFun ih x)
          rw [hiter]
          exact hinj.iterate (m + 2)
        have h01 : (fun _ : Fin (m + 2) ↦ (1 : ℂ)) = 0 :=
          hinj_pow (by rw [hgnil]; simp)
        exact one_ne_zero (congr_fun h01 0)
      have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker g) := by
        by_contra! hlt
        exact hker_ne (Submodule.finrank_eq_zero.mp (by omega))
      by_cases hker2 : 2 ≤ Module.finrank ℂ (LinearMap.ker g)
      · exact exists_isotropic_collinear_of_finrank_ker_ge_two M hdet hker2
      · have hker1 : Module.finrank ℂ (LinearMap.ker g) = 1 := by omega
        exact exists_isotropic_collinear_of_finrank_ker_eq_one M hdet hnil hker1

private theorem exists_unitary_step_border_zero {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ,
      (∀ k : Fin (m + 1), (U₁ᵀ * M * U₁) k.castSucc 0 = 0) ∧
      (∀ k : Fin (m + 1), (U₁ᵀ * M * U₁) 0 k.castSucc = 0) := by
  classical
  obtain ⟨v, hv0, hdot, w, ⟨a, hMv⟩, ⟨b, hMtv⟩⟩ := exists_isotropic_collinear_vec M
  let E := EuclideanSpace ℂ (Fin (m + 2))
  let vE : E := WithLp.toLp 2 v
  have hvE0 : vE ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hnorm_v : ‖vE‖ ≠ 0 := norm_ne_zero_iff.mpr hvE0
  let c : ℂ := ((‖vE‖⁻¹ : ℝ) : ℂ)
  let u₀ : E := c • vE
  have hu₀_ne : u₀ ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm_v)) hvE0
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_v]
  have hu₀_dot : dotProduct (WithLp.ofLp u₀) (M *ᵥ WithLp.ofLp u₀) = 0 := by
    have hof : WithLp.ofLp u₀ = c • v := rfl
    rw [hof, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hdot, mul_zero, mul_zero]
  let wE : E := WithLp.toLp 2 (star w)
  let y₁ : E := WithLp.toLp 2 (star (M *ᵥ WithLp.ofLp u₀))
  let y₂ : E := WithLp.toLp 2 (star (Mᵀ *ᵥ WithLp.ofLp u₀))
  have hy₁_eq : y₁ = star (c * a) • wE := by
    ext i
    have hof : WithLp.ofLp u₀ = c • v := rfl
    simp only [y₁, wE, hof, Matrix.mulVec_smul, hMv, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul']
    exact (mul_assoc _ _ _).symm
  have hy₂_eq : y₂ = star (c * b) • wE := by
    ext i
    have hof : WithLp.ofLp u₀ = c • v := rfl
    simp only [y₂, wE, hof, Matrix.mulVec_smul, hMtv, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul']
    exact (mul_assoc _ _ _).symm
  have hy₁_orth : ⟪y₁, u₀⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hstar : star (WithLp.ofLp y₁) = M *ᵥ WithLp.ofLp u₀ := star_star _
    rw [hstar]
    exact hu₀_dot
  have hy₂_orth : ⟪y₂, u₀⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hstar : star (WithLp.ofLp y₂) = Mᵀ *ᵥ WithLp.ofLp u₀ := star_star _
    rw [hstar]
    calc
      dotProduct (WithLp.ofLp u₀) (Mᵀ *ᵥ WithLp.ofLp u₀)
          = dotProduct (WithLp.ofLp u₀ ᵥ* Mᵀ) (WithLp.ofLp u₀) :=
            dotProduct_mulVec (WithLp.ofLp u₀) Mᵀ (WithLp.ofLp u₀)
      _ = dotProduct (Mᵀᵀ *ᵥ WithLp.ofLp u₀) (WithLp.ofLp u₀) := by
            rw [mulVec_transpose]
      _ = dotProduct (M *ᵥ WithLp.ofLp u₀) (WithLp.ofLp u₀) := by
            rw [Matrix.transpose_transpose]
      _ = dotProduct (WithLp.ofLp u₀) (M *ᵥ WithLp.ofLp u₀) :=
            dotProduct_comm _ _
      _ = 0 := hu₀_dot
  have hex_uLast : ∃ uLast : E, ‖uLast‖ = 1 ∧ ⟪u₀, uLast⟫_ℂ = 0 ∧
      ∃ α β : ℂ, y₁ = α • uLast ∧ y₂ = β • uLast := by
    by_cases hboth : y₁ = 0 ∧ y₂ = 0
    · let K : Submodule ℂ E := Submodule.span ℂ ({u₀} : Set E)
      have hK_le : Module.finrank ℂ K ≤ 1 := (finrank_span_singleton hu₀_ne).le
      have hK_orth := Submodule.finrank_add_finrank_orthogonal K
      rw [finrank_euclideanSpace, Fintype.card_fin] at hK_orth
      have hK_orth_ne : Kᗮ ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hK_orth
        omega
      obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth_ne
      have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      let uLast : E := ((‖z‖⁻¹ : ℝ) : ℂ) • z
      have huLast_norm : ‖uLast‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hznorm]
      have hu₀_uLast : ⟪u₀, uLast⟫_ℂ = 0 := by
        have hzu₀ : ⟪z, u₀⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' K z).mp hz_mem u₀
            (Submodule.subset_span (Set.mem_singleton u₀))
        rw [inner_smul_right, ← inner_conj_symm, hzu₀, map_zero, mul_zero]
      exact ⟨uLast, huLast_norm, hu₀_uLast, 0, 0,
        by simp [hboth.1], by simp [hboth.2]⟩
    · have hwE0 : wE ≠ 0 := by
        intro hw0
        apply hboth
        exact ⟨by simp [hy₁_eq, hw0], by simp [hy₂_eq, hw0]⟩
      have hwE_orth : ⟪wE, u₀⟫_ℂ = 0 := by
        rw [not_and_or] at hboth
        rcases hboth with hy₁_ne | hy₂_ne
        · have hca : c * a ≠ 0 := fun h ↦ hy₁_ne (by simp [hy₁_eq, h])
          have h1 : (c * a) * ⟪wE, u₀⟫_ℂ = 0 := by
            calc
              (c * a) * ⟪wE, u₀⟫_ℂ = star (star (c * a)) * ⟪wE, u₀⟫_ℂ := by
                rw [star_star]
              _ = ⟪star (c * a) • wE, u₀⟫_ℂ := (inner_smul_left _ _ _).symm
              _ = ⟪y₁, u₀⟫_ℂ := by rw [← hy₁_eq]
              _ = 0 := hy₁_orth
          exact (mul_eq_zero.mp h1).resolve_left hca
        · have hcb : c * b ≠ 0 := fun h ↦ hy₂_ne (by simp [hy₂_eq, h])
          have h1 : (c * b) * ⟪wE, u₀⟫_ℂ = 0 := by
            calc
              (c * b) * ⟪wE, u₀⟫_ℂ = star (star (c * b)) * ⟪wE, u₀⟫_ℂ := by
                rw [star_star]
              _ = ⟪star (c * b) • wE, u₀⟫_ℂ := (inner_smul_left _ _ _).symm
              _ = ⟪y₂, u₀⟫_ℂ := by rw [← hy₂_eq]
              _ = 0 := hy₂_orth
          exact (mul_eq_zero.mp h1).resolve_left hcb
      have hwnorm : ‖wE‖ ≠ 0 := norm_ne_zero_iff.mpr hwE0
      let uLast : E := ((‖wE‖⁻¹ : ℝ) : ℂ) • wE
      have huLast_norm : ‖uLast‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hwnorm]
      have hu₀_uLast : ⟪u₀, uLast⟫_ℂ = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, hwE_orth, map_zero, mul_zero]
      have hwE_smul : wE = ((‖wE‖ : ℝ) : ℂ) • uLast := by
        dsimp only [uLast]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hwnorm, Complex.ofReal_one, one_smul]
      refine ⟨uLast, huLast_norm, hu₀_uLast,
        star (c * a) * ((‖wE‖ : ℝ) : ℂ), star (c * b) * ((‖wE‖ : ℝ) : ℂ), ?_, ?_⟩
      · rw [hy₁_eq]
        conv_lhs => rw [hwE_smul]
        exact smul_smul _ _ _
      · rw [hy₂_eq]
        conv_lhs => rw [hwE_smul]
        exact smul_smul _ _ _
  obtain ⟨uLast, huLast_norm, hu₀_uLast, α, β, hy₁_uLast, hy₂_uLast⟩ := hex_uLast
  let v₀ : Fin (m + 2) → E := fun i ↦ if i = 0 then u₀ else uLast
  let s : Set (Fin (m + 2)) := {0, Fin.last (m + 1)}
  have hlast_ne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by
    simp [Fin.ext_iff]
  have horth_s : Orthonormal ℂ (s.domRestrict v₀) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · simpa [v₀] using hu₀_norm
      · simpa [v₀, hlast_ne] using huLast_norm
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i ≠ j := fun h ↦ hij (Subtype.ext h)
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij'
      · simpa [v₀, hlast_ne] using hu₀_uLast
      · simpa [v₀, hlast_ne, inner_eq_zero_symm] using hu₀_uLast
      · exact absurd rfl hij'
  have hcard_E : Module.finrank ℂ E = Fintype.card (Fin (m + 2)) :=
    finrank_euclideanSpace
  obtain ⟨bas, hbas⟩ := horth_s.exists_orthonormalBasis_extension_of_card_eq hcard_E
  have hbas0 : bas 0 = u₀ := by
    have h := hbas 0 (Set.mem_insert 0 _)
    simpa [v₀] using h
  have hbasLast : bas (Fin.last (m + 1)) = uLast := by
    have h := hbas (Fin.last (m + 1)) (Set.mem_insert_of_mem 0 (Set.mem_singleton _))
    simpa [v₀, hlast_ne] using h
  let U₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    (EuclideanSpace.basisFun (Fin (m + 2)) ℂ).toBasis.toMatrix bas
  have hU₁_apply : ∀ r l : Fin (m + 2), U₁ r l = (WithLp.ofLp (bas l)) r := by
    intro r l
    simp [U₁, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  refine ⟨U₁, (EuclideanSpace.basisFun (Fin (m + 2)) ℂ).toMatrix_orthonormalBasis_mem_unitary bas,
    ?_, ?_⟩
  · intro k
    have hk_ne : k.castSucc ≠ Fin.last (m + 1) := by
      simp [Fin.ext_iff]
      omega
    have horth_k : ⟪bas (Fin.last (m + 1)), bas k.castSucc⟫_ℂ = 0 :=
      bas.orthonormal.2 hk_ne.symm
    have hentry : (U₁ᵀ * M * U₁) k.castSucc 0 =
        dotProduct (WithLp.ofLp (bas k.castSucc)) (M *ᵥ WithLp.ofLp (bas 0)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hU₁_apply, mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hentry, hbas0]
    have hinner :
        dotProduct (WithLp.ofLp (bas k.castSucc)) (M *ᵥ WithLp.ofLp u₀) =
          ⟪y₁, bas k.castSucc⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hstar : star (WithLp.ofLp y₁) = M *ᵥ WithLp.ofLp u₀ := star_star _
      rw [hstar]
    rw [hinner, hy₁_uLast, inner_smul_left, ← hbasLast, horth_k, mul_zero]
  · intro k
    have hk_ne : k.castSucc ≠ Fin.last (m + 1) := by
      simp [Fin.ext_iff]
      omega
    have horth_k : ⟪bas (Fin.last (m + 1)), bas k.castSucc⟫_ℂ = 0 :=
      bas.orthonormal.2 hk_ne.symm
    have hentry : (U₁ᵀ * M * U₁) 0 k.castSucc =
        dotProduct (WithLp.ofLp (bas 0)) (M *ᵥ WithLp.ofLp (bas k.castSucc)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hU₁_apply, mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hentry, hbas0]
    have hinner :
        dotProduct (WithLp.ofLp u₀) (M *ᵥ WithLp.ofLp (bas k.castSucc)) =
          ⟪y₂, bas k.castSucc⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hstar : star (WithLp.ofLp y₂) = Mᵀ *ᵥ WithLp.ofLp u₀ := star_star _
      rw [hstar]
      calc
        dotProduct (WithLp.ofLp u₀) (M *ᵥ WithLp.ofLp (bas k.castSucc))
            = dotProduct (WithLp.ofLp u₀ ᵥ* M) (WithLp.ofLp (bas k.castSucc)) :=
              dotProduct_mulVec (WithLp.ofLp u₀) M (WithLp.ofLp (bas k.castSucc))
        _ = dotProduct (Mᵀ *ᵥ WithLp.ofLp u₀) (WithLp.ofLp (bas k.castSucc)) := by
              rw [mulVec_transpose]
        _ = dotProduct (WithLp.ofLp (bas k.castSucc)) (Mᵀ *ᵥ WithLp.ofLp u₀) :=
              dotProduct_comm _ _
    rw [hinner, hy₂_uLast, inner_smul_left, ← hbasLast, horth_k, mul_zero]

private noncomputable def middleUnitaryEmbed {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j : Fin (m + 2) ↦
    if i = 0 ∧ j = 0 then 1
    else if i = Fin.last (m + 1) ∧ j = Fin.last (m + 1) then 1
    else if hi : 0 < i.1 ∧ i.1 < m + 1 then
      if hj : 0 < j.1 ∧ j.1 < m + 1 then
        V ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      else 0
    else 0

private theorem middleUnitaryEmbed_apply_zero_zero {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) :
    middleUnitaryEmbed V 0 0 = 1 := by
  simp [middleUnitaryEmbed]

private theorem middleUnitaryEmbed_apply_last_last {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) :
    middleUnitaryEmbed V (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
  have hne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
  simp [middleUnitaryEmbed, hne]

private theorem middleUnitaryEmbed_apply_succ_castSucc {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    middleUnitaryEmbed V i.succ.castSucc j.succ.castSucc = V i j := by
  simp [middleUnitaryEmbed]

private theorem middleUnitaryEmbed_apply_zero_right {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    {i : Fin (m + 2)} (hi : i ≠ 0) : middleUnitaryEmbed V i 0 = 0 := by
  have hlast : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  simp [middleUnitaryEmbed, hi, hlast]

private theorem middleUnitaryEmbed_apply_zero_left {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    {j : Fin (m + 2)} (hj : j ≠ 0) : middleUnitaryEmbed V 0 j = 0 := by
  have hlast : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  simp [middleUnitaryEmbed, hj, hlast]

private theorem middleUnitaryEmbed_apply_last_right {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    {i : Fin (m + 2)} (hi : i ≠ Fin.last (m + 1)) :
    middleUnitaryEmbed V i (Fin.last (m + 1)) = 0 := by
  simp [middleUnitaryEmbed, hi]

private theorem middleUnitaryEmbed_apply_last_left {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ)
    {j : Fin (m + 2)} (hj : j ≠ Fin.last (m + 1)) :
    middleUnitaryEmbed V (Fin.last (m + 1)) j = 0 := by
  simp [middleUnitaryEmbed, hj]

private theorem sum_fin_succ_succ {m : ℕ} (f : Fin (m + 2) → ℂ) :
    ∑ k : Fin (m + 2), f k =
      f 0 + f (Fin.last (m + 1)) + ∑ k : Fin m, f k.succ.castSucc := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero]
  ring

private theorem middleUnitaryEmbed_mem_unitaryGroup {m : ℕ} {V : Matrix (Fin m) (Fin m) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    middleUnitaryEmbed V ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hV ⊢
  have hlast0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin_succ_succ]
  simp only [Matrix.star_apply]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      have hmid0 : ∑ k : Fin m,
          middleUnitaryEmbed V 0 k.succ.castSucc *
            star (middleUnitaryEmbed V 0 k.succ.castSucc) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk0 : k.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
        simp only [middleUnitaryEmbed_apply_zero_left V hk0, zero_mul]
      simp only [middleUnitaryEmbed_apply_zero_zero, middleUnitaryEmbed_apply_zero_left V hlast0,
        hmid0]
      simp
    · have hmid0 : ∑ k : Fin m,
          middleUnitaryEmbed V 0 k.succ.castSucc *
            star (middleUnitaryEmbed V j k.succ.castSucc) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk0 : k.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
        simp only [middleUnitaryEmbed_apply_zero_left V hk0, zero_mul]
      simp only [middleUnitaryEmbed_apply_zero_right V hj0,
        middleUnitaryEmbed_apply_zero_left V hlast0, hmid0]
      simp [Ne.symm hj0]
  · by_cases hil : i = Fin.last (m + 1)
    · subst hil
      by_cases hjl : j = Fin.last (m + 1)
      · subst hjl
        have hmid0 : ∑ k : Fin m,
            middleUnitaryEmbed V (Fin.last (m + 1)) k.succ.castSucc *
              star (middleUnitaryEmbed V (Fin.last (m + 1)) k.succ.castSucc) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hkl : k.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
          simp only [middleUnitaryEmbed_apply_last_left V hkl, zero_mul]
        simp only [middleUnitaryEmbed_apply_last_left V hlast0.symm,
          middleUnitaryEmbed_apply_last_last, hmid0]
        simp
      · have hmid0 : ∑ k : Fin m,
            middleUnitaryEmbed V (Fin.last (m + 1)) k.succ.castSucc *
              star (middleUnitaryEmbed V j k.succ.castSucc) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hkl : k.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
          simp only [middleUnitaryEmbed_apply_last_left V hkl, zero_mul]
        simp only [middleUnitaryEmbed_apply_last_left V hlast0.symm,
          middleUnitaryEmbed_apply_last_right V hjl, hmid0]
        simp [Ne.symm hjl]
    · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi0)
      have hil1 : i.1 < m + 1 := by
        have := Fin.val_ne_of_ne hil
        simp at this
        omega
      let i' : Fin m := ⟨i.1 - 1, by omega⟩
      have hid : i'.succ.castSucc = i := by ext; simp [i']; omega
      simp only [middleUnitaryEmbed_apply_zero_right V hi0,
        middleUnitaryEmbed_apply_last_right V hil]
      by_cases hj0 : j = 0
      · subst hj0
        have hmid0 : ∑ k : Fin m,
            middleUnitaryEmbed V i k.succ.castSucc *
              star (middleUnitaryEmbed V 0 k.succ.castSucc) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hk0 : k.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
          simp only [middleUnitaryEmbed_apply_zero_left V hk0, star_zero, mul_zero]
        simp only [hmid0]
        simp [hi0]
      · by_cases hjl : j = Fin.last (m + 1)
        · subst hjl
          have hmid0 : ∑ k : Fin m,
              middleUnitaryEmbed V i k.succ.castSucc *
                star (middleUnitaryEmbed V (Fin.last (m + 1)) k.succ.castSucc) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hkl : k.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
            simp only [middleUnitaryEmbed_apply_last_left V hkl, star_zero, mul_zero]
          simp only [hmid0]
          simp [hil]
        · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj0)
          have hjl1 : j.1 < m + 1 := by
            have := Fin.val_ne_of_ne hjl
            simp at this
            omega
          let j' : Fin m := ⟨j.1 - 1, by omega⟩
          have hjd : j'.succ.castSucc = j := by ext; simp [j']; omega
          have hmid : ∑ k : Fin m,
              middleUnitaryEmbed V i k.succ.castSucc *
                star (middleUnitaryEmbed V j k.succ.castSucc) = (V * star V) i' j' := by
            rw [Matrix.mul_apply, ← hid, ← hjd]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Matrix.star_apply, middleUnitaryEmbed_apply_succ_castSucc]
          simp only [hmid, hV, Matrix.one_apply]
          have hij_iff : i = j ↔ i' = j' := by
            rw [← hid, ← hjd]
            simp [i', j', Fin.ext_iff]
          simp [hij_iff]

private theorem middleUnitaryEmbed_transpose_mul_mul_isAntiTriangular {m : ℕ}
    {M₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} {V : Matrix (Fin m) (Fin m) ℂ}
    (hcol : ∀ k : Fin (m + 1), M₁ k.castSucc 0 = 0)
    (hrow : ∀ k : Fin (m + 1), M₁ 0 k.castSucc = 0)
    (hmid : IsAntiTriangular
      (Vᵀ * M₁.submatrix (fun i : Fin m ↦ i.succ.castSucc) (fun j : Fin m ↦ j.succ.castSucc) * V)) :
    IsAntiTriangular ((middleUnitaryEmbed V)ᵀ * M₁ * middleUnitaryEmbed V) := by
  have hlast0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
  have hcol0 : ∀ r : Fin (m + 2), (M₁ * middleUnitaryEmbed V) r 0 = M₁ r 0 := by
    intro r
    rw [Matrix.mul_apply, sum_fin_succ_succ]
    have hmid0 : ∑ l : Fin m,
        M₁ r l.succ.castSucc * middleUnitaryEmbed V l.succ.castSucc 0 = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hl0 : l.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      simp only [middleUnitaryEmbed_apply_zero_right V hl0, mul_zero]
    simp only [middleUnitaryEmbed_apply_zero_zero, middleUnitaryEmbed_apply_zero_right V hlast0,
      hmid0]
    ring
  have hrow0 : ∀ l : Fin (m + 2), ((middleUnitaryEmbed V)ᵀ * M₁) 0 l = M₁ 0 l := by
    intro l
    rw [Matrix.mul_apply, sum_fin_succ_succ]
    simp only [Matrix.transpose_apply]
    have hmid0 : ∑ r : Fin m,
        middleUnitaryEmbed V r.succ.castSucc 0 * M₁ r.succ.castSucc l = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr0 : r.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      simp only [middleUnitaryEmbed_apply_zero_right V hr0, zero_mul]
    simp only [middleUnitaryEmbed_apply_zero_zero, middleUnitaryEmbed_apply_zero_right V hlast0,
      hmid0]
    ring
  refine IsAntiTriangular.of_border_zero_and_middle ?_ ?_ ?_
  · intro k
    rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fin_succ_succ]
    simp only [Matrix.transpose_apply, hcol0]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero]
      have hmid0 : ∑ r : Fin m,
          middleUnitaryEmbed V r.succ.castSucc 0 * M₁ r.succ.castSucc 0 = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr0 : r.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
        simp only [middleUnitaryEmbed_apply_zero_right V hr0, zero_mul]
      simp only [middleUnitaryEmbed_apply_zero_zero, middleUnitaryEmbed_apply_zero_right V hlast0,
        hmid0]
      simpa using hcol 0
    | succ i' =>
      have hi0 : i'.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      have hil : i'.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
      have hmid0 : ∑ r : Fin m,
          middleUnitaryEmbed V r.succ.castSucc i'.succ.castSucc * M₁ r.succ.castSucc 0 = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr : M₁ r.succ.castSucc 0 = 0 := by simpa using hcol r.succ
        simp only [hr, mul_zero]
      simp only [middleUnitaryEmbed_apply_zero_left V hi0,
        middleUnitaryEmbed_apply_last_left V hil, hmid0]
      ring
  · intro k
    rw [Matrix.mul_apply, sum_fin_succ_succ]
    simp only [hrow0]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero]
      have hmid0 : ∑ l : Fin m,
          M₁ 0 l.succ.castSucc * middleUnitaryEmbed V l.succ.castSucc 0 = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hl0 : l.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
        simp only [middleUnitaryEmbed_apply_zero_right V hl0, mul_zero]
      simp only [middleUnitaryEmbed_apply_zero_zero, middleUnitaryEmbed_apply_zero_right V hlast0,
        hmid0]
      simpa using hrow 0
    | succ j' =>
      have hj0 : j'.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      have hjl : j'.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
      have hmid0 : ∑ l : Fin m,
          M₁ 0 l.succ.castSucc * middleUnitaryEmbed V l.succ.castSucc j'.succ.castSucc = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hl : M₁ 0 l.succ.castSucc = 0 := by simpa using hrow l.succ
        simp only [hl, zero_mul]
      simp only [middleUnitaryEmbed_apply_zero_left V hj0,
        middleUnitaryEmbed_apply_last_left V hjl, hmid0]
      ring
  · have hsub_eq :
        ((middleUnitaryEmbed V)ᵀ * M₁ * middleUnitaryEmbed V).submatrix
          (fun i : Fin m ↦ i.succ.castSucc) (fun j : Fin m ↦ j.succ.castSucc) =
          Vᵀ * M₁.submatrix
            (fun i : Fin m ↦ i.succ.castSucc) (fun j : Fin m ↦ j.succ.castSucc) * V := by
      ext i' j'
      have hi0 : i'.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      have hil : i'.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
      have hj0 : j'.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      have hjl : j'.succ.castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [sum_fin_succ_succ]
      simp only [middleUnitaryEmbed_apply_zero_left V hj0,
        middleUnitaryEmbed_apply_last_left V hjl, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [sum_fin_succ_succ]
      simp only [middleUnitaryEmbed_apply_zero_left V hi0,
        middleUnitaryEmbed_apply_last_left V hil, zero_mul, zero_add,
        middleUnitaryEmbed_apply_succ_castSucc, Finset.sum_mul]
    rw [hsub_eq]
    exact hmid

/-- **Unitary anti-triangular Schur normal form**: for every `N : ℕ` and every complex square
matrix `M : Matrix (Fin N) (Fin N) ℂ`, there exists a unitary matrix
`U ∈ Matrix.unitaryGroup (Fin N) ℂ` such that `Uᵀ * M * U` is anti-triangular. -/
theorem exists_unitary_transpose_mul_isAntiTriangular (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, IsAntiTriangular (Uᵀ * M * U) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases N with _ | _ | m
    · exact ⟨1, one_mem _, isAntiTriangular_of_le_one (by omega) _⟩
    · exact ⟨1, one_mem _, isAntiTriangular_of_le_one (by omega) _⟩
    · obtain ⟨U₁, hU₁, hcol, hrow⟩ := exists_unitary_step_border_zero M
      let M₁ := U₁ᵀ * M * U₁
      let M_mid := M₁.submatrix (fun i : Fin m ↦ i.succ.castSucc) (fun j : Fin m ↦ j.succ.castSucc)
      obtain ⟨V, hV, hmid⟩ := ih m (by omega) M_mid
      let U₂ := middleUnitaryEmbed V
      have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ :=
        middleUnitaryEmbed_mem_unitaryGroup hV
      refine ⟨U₁ * U₂, mul_mem hU₁ hU₂, ?_⟩
      have hconj : (U₁ * U₂)ᵀ * M * (U₁ * U₂) = U₂ᵀ * M₁ * U₂ := by
        simp only [M₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hconj]
      exact middleUnitaryEmbed_transpose_mul_mul_isAntiTriangular hcol hrow hmid

end UnitarySchur

/-! ### Anti-diagonal determinant factorization and reciprocal eigenvalue ordering -/

section DetAndSpectrum

/-- Over any commutative ring `R`, the transpose-palindromic pencil determinant polynomial of an
anti-triangular matrix `Rmat : Matrix (Fin N) (Fin N) R` factors explicitly over its anti-diagonal
pairs `(Rmat (Fin.rev j) j, Rmat j (Fin.rev j))`. -/
theorem addPencilDet_of_isAntiTriangular {N : ℕ} {R : Type*} [CommRing R]
    {Rmat : Matrix (Fin N) (Fin N) R} (h : IsAntiTriangular Rmat) :
    addPencilDet Rmat Rmatᵀ =
      (-1 : R[X]) ^ (N * (N - 1) / 2) *
        ∏ j : Fin N,
          (Polynomial.C (Rmat (Fin.rev j) j) +
            Polynomial.C (Rmat j (Fin.rev j)) * Polynomial.X) := by
  let L : Matrix (Fin N) (Fin N) R[X] :=
    Rmat.map Polynomial.C + (Polynomial.X : R[X]) • Rmatᵀ.map Polynomial.C
  have hL_anti : IsAntiTriangular L :=
    (h.map Polynomial.C).add ((h.transpose.map Polynomial.C).smul Polynomial.X)
  let L' : Matrix (Fin N) (Fin N) R[X] := L.submatrix id (Fin.revPerm : Equiv.Perm (Fin N))
  have hL'_tri : L'.BlockTriangular (OrderDual.toDual : Fin N → (Fin N)ᵒᵈ) := by
    intro i j hij
    have hlt : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    have hrev : (Fin.revPerm j).1 = N - (j.1 + 1) := Fin.val_rev j
    exact hL_anti i (Fin.revPerm j) (by omega)
  have hL'_det : L'.det = ∏ j : Fin N, L' j j :=
    hL'_tri.det_eq_prod_diag OrderDual.toDual.injective
  have hperm : L'.det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : R[X]) * L.det := by
    simpa [L', Units.smul_def, zsmul_eq_mul] using
      Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin N)) L
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : R[X]) =
      (-1 : R[X]) ^ (N * (N - 1) / 2) := by
    rw [Fin.sign_revPerm, Nat.choose_two_right, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hsign_sq : ((-1 : R[X]) ^ (N * (N - 1) / 2)) * ((-1 : R[X]) ^ (N * (N - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hL_det : L.det = (-1 : R[X]) ^ (N * (N - 1) / 2) * ∏ j : Fin N, L' j j := by
    calc
      L.det = 1 * L.det := (one_mul _).symm
      _ = ((-1 : R[X]) ^ (N * (N - 1) / 2) * (-1 : R[X]) ^ (N * (N - 1) / 2)) * L.det := by
        rw [hsign_sq]
      _ = (-1 : R[X]) ^ (N * (N - 1) / 2) *
          (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : R[X]) * L.det) := by
        rw [hsign]; ring
      _ = (-1 : R[X]) ^ (N * (N - 1) / 2) * L'.det := by rw [← hperm]
      _ = (-1 : R[X]) ^ (N * (N - 1) / 2) * ∏ j : Fin N, L' j j := by rw [hL'_det]
  have hprod : ∏ j : Fin N, L' j j =
      ∏ j : Fin N,
        (Polynomial.C (Rmat (Fin.rev j) j) +
          Polynomial.C (Rmat j (Fin.rev j)) * Polynomial.X) := by
    refine Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin N)) _ _ fun j ↦ ?_
    simp only [L', L, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.rev_rev,
      Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      mul_comm]
  rw [addPencilDet_def]
  exact hL_det.trans (congrArg _ hprod)

/-- The `j`-th extended eigenvalue of an anti-triangular matrix `Rmat : Matrix (Fin N) (Fin N) K`
over a field `K`, given by `∞` if `Rmat j (Fin.rev j) = 0` and
`-Rmat (Fin.rev j) j / Rmat j (Fin.rev j)` otherwise. -/
@[expose] noncomputable def antiTriangularEigenvalue {N : ℕ} {K : Type*} [Field K]
    (Rmat : Matrix (Fin N) (Fin N) K) (j : Fin N) : OnePoint K :=
  @ite _ (Rmat j (Fin.rev j) = 0) (Classical.propDecidable _) ∞
    (((-Rmat (Fin.rev j) j / Rmat j (Fin.rev j) : K) : OnePoint K))

/-- Definitional expansion of `Matrix.antiTriangularEigenvalue`. -/
theorem antiTriangularEigenvalue_def {N : ℕ} {K : Type*} [Field K]
    (Rmat : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    antiTriangularEigenvalue Rmat j =
      @ite _ (Rmat j (Fin.rev j) = 0) (Classical.propDecidable _) ∞
        (((-Rmat (Fin.rev j) j / Rmat j (Fin.rev j) : K) : OnePoint K)) := rfl

/-- When `Rmat j (Fin.rev j) = 0`, the `j`-th anti-triangular eigenvalue is `∞`. -/
theorem antiTriangularEigenvalue_of_eq_zero {N : ℕ} {K : Type*} [Field K]
    {Rmat : Matrix (Fin N) (Fin N) K} {j : Fin N} (h : Rmat j (Fin.rev j) = 0) :
    antiTriangularEigenvalue Rmat j = ∞ := by
  classical simp [antiTriangularEigenvalue_def, h]

/-- When `Rmat j (Fin.rev j) ≠ 0`, the `j`-th anti-triangular eigenvalue is
`((-Rmat (Fin.rev j) j / Rmat j (Fin.rev j) : K) : OnePoint K)`. -/
theorem antiTriangularEigenvalue_of_ne_zero {N : ℕ} {K : Type*} [Field K]
    {Rmat : Matrix (Fin N) (Fin N) K} {j : Fin N} (h : Rmat j (Fin.rev j) ≠ 0) :
    antiTriangularEigenvalue Rmat j =
      ((-Rmat (Fin.rev j) j / Rmat j (Fin.rev j) : K) : OnePoint K) := by
  classical simp [antiTriangularEigenvalue_def, h]

/-- For a regular anti-triangular transpose-palindromic pencil `(Rmat, Rmatᵀ)` over a field `K`,
every anti-diagonal pair `(Rmat (Fin.rev j) j, Rmat j (Fin.rev j))` is nonzero and the
`Fin.rev j`-th eigenvalue is the projective reciprocal of the `j`-th eigenvalue. -/
theorem antiTriangularEigenvalue_rev {N : ℕ} {K : Type*} [Field K]
    {Rmat : Matrix (Fin N) (Fin N) K} (hreg : IsRegularAddPencil Rmat Rmatᵀ)
    (hanti : IsAntiTriangular Rmat) (j : Fin N) :
    (Rmat (Fin.rev j) j, Rmat j (Fin.rev j)) ≠ (0, 0) ∧
      antiTriangularEigenvalue Rmat (Fin.rev j) =
        OnePoint.reciprocal (antiTriangularEigenvalue Rmat j) := by
  have hdet : addPencilDet Rmat Rmatᵀ ≠ 0 := hreg
  rw [addPencilDet_of_isAntiTriangular hanti, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hdet
  have hfac : Polynomial.C (Rmat (Fin.rev j) j) +
      Polynomial.C (Rmat j (Fin.rev j)) * Polynomial.X ≠ 0 :=
    hdet.2 j (Finset.mem_univ j)
  have hpair : (Rmat (Fin.rev j) j, Rmat j (Fin.rev j)) ≠ (0, 0) := by
    intro hp
    have ha : Rmat (Fin.rev j) j = 0 := (Prod.mk.inj hp).1
    have hb : Rmat j (Fin.rev j) = 0 := (Prod.mk.inj hp).2
    apply hfac
    simp [ha, hb]
  refine ⟨hpair, ?_⟩
  by_cases hb : Rmat j (Fin.rev j) = 0
  · have ha : Rmat (Fin.rev j) j ≠ 0 := fun ha ↦ hpair (Prod.ext ha hb)
    have hrev_den : Rmat (Fin.rev j) (Fin.rev (Fin.rev j)) ≠ 0 := by simpa using ha
    rw [antiTriangularEigenvalue_of_eq_zero hb, OnePoint.reciprocal_infty,
      antiTriangularEigenvalue_of_ne_zero hrev_den]
    simp [hb]
  · rw [antiTriangularEigenvalue_of_ne_zero hb]
    by_cases ha : Rmat (Fin.rev j) j = 0
    · have hrev_den : Rmat (Fin.rev j) (Fin.rev (Fin.rev j)) = 0 := by simpa using ha
      rw [antiTriangularEigenvalue_of_eq_zero hrev_den]
      simp [ha]
    · have hrev_den : Rmat (Fin.rev j) (Fin.rev (Fin.rev j)) ≠ 0 := by simpa using ha
      have hquot : -Rmat (Fin.rev j) j / Rmat j (Fin.rev j) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr ha) hb
      rw [antiTriangularEigenvalue_of_ne_zero hrev_den,
        OnePoint.reciprocal_coe_of_ne_zero hquot]
      simp only [Fin.rev_rev, OnePoint.coe_eq_coe]
      field_simp [ha, hb]

private theorem linearFactor_roots_and_deg {K : Type*} [Field K] {a b : K}
    (hp : Polynomial.C a + Polynomial.C b * Polynomial.X ≠ 0) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 ∧
      ((Polynomial.C a + Polynomial.C b * Polynomial.X).roots.map
        (fun lam : K ↦ (lam : OnePoint K)) +
        Multiset.replicate
          (1 - (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree) ∞) =
      ({@ite _ (b = 0) (Classical.propDecidable _) ∞
          (((-a / b : K) : OnePoint K))} : Multiset (OnePoint K)) := by
  classical
  by_cases hb : b = 0
  · subst hb
    have hdeg : (Polynomial.C a).natDegree = 0 := Polynomial.natDegree_C a
    simp [hdeg]
  · have hfac : Polynomial.C a + Polynomial.C b * Polynomial.X =
        Polynomial.C b * (Polynomial.X - Polynomial.C (-a / b)) := by
      rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ hb, Polynomial.C_neg]
      ring
    have hdeg : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree = 1 := by
      rw [hfac, Polynomial.natDegree_C_mul hb, Polynomial.natDegree_X_sub_C]
    have hroots : (Polynomial.C a + Polynomial.C b * Polynomial.X).roots = {-a / b} := by
      rw [hfac, Polynomial.roots_C_mul _ hb, Polynomial.roots_X_sub_C]
    simp [hb, hdeg, hroots]

/-- Over any field `K`, if `(M, Mᵀ)` is regular and `U` is invertible with `Uᵀ * M * U`
anti-triangular, then `addPencilSpectrum M Mᵀ` equals the multiset of anti-triangular eigenvalues
`antiTriangularEigenvalue (Uᵀ * M * U) j` for `j : Fin N`. -/
theorem addPencilSpectrum_eq_of_isAntiTriangular {N : ℕ} {K : Type*} [Field K]
    {M U : Matrix (Fin N) (Fin N) K} (hreg : IsRegularAddPencil M Mᵀ)
    (hU : IsUnit U) (hanti : IsAntiTriangular (Uᵀ * M * U)) :
    Multiset.ofList (List.ofFn (antiTriangularEigenvalue (Uᵀ * M * U))) =
      addPencilSpectrum M Mᵀ := by
  let Rmat : Matrix (Fin N) (Fin N) K := Uᵀ * M * U
  have hUt : IsUnit Uᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hR_trans : Rmatᵀ = Uᵀ * Mᵀ * U := by
    simp [Rmat, Matrix.mul_assoc]
  have hspec_eq : addPencilSpectrum Rmat Rmatᵀ = addPencilSpectrum M Mᵀ := by
    rw [hR_trans]
    exact addPencilSpectrum_mul_mul hUt hU
  have hR_reg : IsRegularAddPencil Rmat Rmatᵀ := by
    rw [hR_trans]
    exact hreg.mul_mul hUt hU
  rw [← hspec_eq, hR_reg.addPencilSpectrum_eq, Fintype.card_fin]
  let p : Fin N → K[X] := fun j ↦
    Polynomial.C (Rmat (Fin.rev j) j) + Polynomial.C (Rmat j (Fin.rev j)) * Polynomial.X
  have hdet_eq : addPencilDet Rmat Rmatᵀ = (-1 : K[X]) ^ (N * (N - 1) / 2) * ∏ j : Fin N, p j :=
    addPencilDet_of_isAntiTriangular hanti
  have hc_ne : ((-1 : K[X]) ^ (N * (N - 1) / 2)) ≠ 0 := by simp
  have hprod_ne : (∏ j : Fin N, p j) ≠ 0 := by
    intro h0
    apply hR_reg
    rw [hdet_eq, h0, mul_zero]
  have hp_ne : ∀ j ∈ (Finset.univ : Finset (Fin N)), p j ≠ 0 :=
    (Finset.prod_ne_zero_iff).mp hprod_ne
  have hroots_prod : (addPencilDet Rmat Rmatᵀ).roots = ∑ j : Fin N, (p j).roots := by
    have hc_eq : ((-1 : K[X]) ^ (N * (N - 1) / 2)) =
        Polynomial.C ((-1 : K) ^ (N * (N - 1) / 2)) := by
      rw [Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    have hc_k : ((-1 : K) ^ (N * (N - 1) / 2)) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [hdet_eq, hc_eq, Polynomial.roots_C_mul _ hc_k, Polynomial.roots_prod _ _ hprod_ne]
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    simp [Finset.sum_insert ha, Multiset.ndinsert_of_notMem ha, ih]
  have hdeg_prod : (addPencilDet Rmat Rmatᵀ).natDegree = ∑ j : Fin N, (p j).natDegree := by
    have hc_deg : ((-1 : K[X]) ^ (N * (N - 1) / 2)).natDegree = 0 := by
      rcases neg_one_pow_eq_or K[X] (N * (N - 1) / 2) with h | h <;> simp [h]
    rw [hdet_eq, Polynomial.natDegree_mul hc_ne hprod_ne, hc_deg,
      zero_add, Polynomial.natDegree_prod _ _ hp_ne]
  have hdeg_le : ∀ j : Fin N, (p j).natDegree ≤ 1 := fun j ↦
    (linearFactor_roots_and_deg (hp_ne j (Finset.mem_univ j))).1
  have hsub_sum : N - ∑ j : Fin N, (p j).natDegree = ∑ j : Fin N, (1 - (p j).natDegree) := by
    have hN : N = ∑ _j : Fin N, 1 := by simp
    calc
      N - ∑ j : Fin N, (p j).natDegree = (∑ _j : Fin N, 1) - ∑ j : Fin N, (p j).natDegree := by
        rw [← hN]
      _ = ∑ j : Fin N, (1 - (p j).natDegree) :=
        (Finset.sum_tsub_distrib Finset.univ fun j _ ↦ hdeg_le j).symm
  have hmap_sum :
      Multiset.map (fun lam : K ↦ (lam : OnePoint K)) (∑ j : Fin N, (p j).roots) =
        ∑ j : Fin N, (p j).roots.map (fun lam : K ↦ (lam : OnePoint K)) := by
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    simp [Finset.sum_insert ha, Multiset.map_add, ih]
  have hrep_sum :
      Multiset.replicate (∑ j : Fin N, (1 - (p j).natDegree)) (∞ : OnePoint K) =
        ∑ j : Fin N, Multiset.replicate (1 - (p j).natDegree) (∞ : OnePoint K) := by
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    simp [Finset.sum_insert ha, Multiset.replicate_add, ih]
  rw [hroots_prod, hdeg_prod, hsub_sum, hmap_sum, hrep_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin N,
      ((p j).roots.map (fun lam : K ↦ (lam : OnePoint K)) +
        Multiset.replicate (1 - (p j).natDegree) ∞) =
      ({antiTriangularEigenvalue Rmat j} : Multiset (OnePoint K)) := by
    intro j
    rw [(linearFactor_roots_and_deg (hp_ne j (Finset.mem_univ j))).2, antiTriangularEigenvalue_def]
  simp_rw [hterm]
  have hsum_eq :
      (∑ x : Fin N, ({antiTriangularEigenvalue Rmat x} : Multiset (OnePoint K))) =
        Finset.univ.val.map (antiTriangularEigenvalue Rmat) := by
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    simp [Finset.sum_insert ha, Multiset.ndinsert_of_notMem ha, ih]
  have hlist_eq : (List.finRange N).map (antiTriangularEigenvalue Rmat) =
      List.ofFn (antiTriangularEigenvalue Rmat) := by
    refine List.ext_getElem (by simp) (by simp)
  rw [hsum_eq, Fin.univ_def, Multiset.map_coe, hlist_eq]

/-- Over `ℂ`, every regular transpose-palindromic pencil `(M, Mᵀ)` admits a unitary matrix
`U ∈ Matrix.unitaryGroup (Fin N) ℂ` such that `Rmat = Uᵀ * M * U` is anti-triangular and
`addPencilSpectrum M Mᵀ` equals the multiset of anti-triangular eigenvalues
`antiTriangularEigenvalue Rmat j` for `j : Fin N`. -/
theorem exists_unitary_addPencilSpectrum_eq_antiTriangularEigenvalue {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℂ} (hreg : IsRegularAddPencil M Mᵀ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      IsAntiTriangular (Uᵀ * M * U) ∧
      addPencilSpectrum M Mᵀ =
        Multiset.ofList (List.ofFn (antiTriangularEigenvalue (Uᵀ * M * U))) := by
  obtain ⟨U, hU, hanti⟩ := exists_unitary_transpose_mul_isAntiTriangular N M
  have hU_unit : IsUnit U :=
    Unitary.isUnit_coe (U := (⟨U, hU⟩ : Matrix.unitaryGroup (Fin N) ℂ))
  exact ⟨U, hU, hanti, (addPencilSpectrum_eq_of_isAntiTriangular hreg hU_unit hanti).symm⟩

end DetAndSpectrum

/-! ### Non-degenerate `Fin 2` positive and negative witnesses -/

section Witnesses

/-- Non-degenerate $2 \times 2$ anti-triangular witness matrix
$R = \bigl[\begin{smallmatrix} 0 & 2 \\ 3 & 1 \end{smallmatrix}\bigr]$ with nonzero lower
anti-triangular corner `R 1 1 = 1` and distinct nonzero anti-diagonal entries `R 0 1 = 2`,
`R 1 0 = 3`. -/
@[expose] def antiTriangularWitness (R : Type*) [Zero R] [One R] [OfNat R 2] [OfNat R 3] :
    Matrix (Fin 2) (Fin 2) R :=
  !![(0 : R), 2; 3, 1]

/-- Definitional expansion of `Matrix.antiTriangularWitness`. -/
theorem antiTriangularWitness_def (R : Type*) [Zero R] [One R] [OfNat R 2] [OfNat R 3] :
    antiTriangularWitness R = !![(0 : R), 2; 3, 1] := rfl

/-- `antiTriangularWitness R` is anti-triangular over every ring `R`. -/
theorem isAntiTriangular_antiTriangularWitness (R : Type*) [Zero R] [One R] [OfNat R 2]
    [OfNat R 3] : IsAntiTriangular (antiTriangularWitness R) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rfl

/-- Over any field `K` of characteristic zero, the transpose-palindromic pencil of
`antiTriangularWitness K` is regular. -/
theorem isRegularAddPencil_antiTriangularWitness (K : Type*) [Field K] [CharZero K] :
    IsRegularAddPencil (antiTriangularWitness K) (antiTriangularWitness K)ᵀ := by
  rw [isRegularAddPencil_iff,
    addPencilDet_of_isAntiTriangular (isAntiTriangular_antiTriangularWitness K)]
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := by decide
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := by decide
  simp only [Fin.prod_univ_two, hrev0, hrev1, antiTriangularWitness]
  intro h0
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hp1 : (Polynomial.C (3 : K) + Polynomial.C (2 : K) * Polynomial.X) ≠ 0 := by
    intro hp
    have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hp
    simp [h2] at hc
  have hp2 : (Polynomial.C (2 : K) + Polynomial.C (3 : K) * Polynomial.X) ≠ 0 := by
    intro hp
    have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hp
    simp [h3] at hc
  simp [hp1, hp2] at h0

/-- The anti-triangular eigenvalues of `antiTriangularWitness K` over a characteristic-zero field
`K` are `-3 / 2` and `-2 / 3`, which are projective reciprocals of each other. -/
theorem antiTriangularEigenvalue_antiTriangularWitness (K : Type*) [Field K] [CharZero K] :
    antiTriangularEigenvalue (antiTriangularWitness K) 0 = ((-3 / 2 : K) : OnePoint K) ∧
      antiTriangularEigenvalue (antiTriangularWitness K) 1 = ((-2 / 3 : K) : OnePoint K) ∧
      OnePoint.reciprocal (antiTriangularEigenvalue (antiTriangularWitness K) 0) =
        antiTriangularEigenvalue (antiTriangularWitness K) 1 := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have he0 : antiTriangularEigenvalue (antiTriangularWitness K) 0 =
      ((-3 / 2 : K) : OnePoint K) := by
    rw [antiTriangularEigenvalue_of_ne_zero]
    · simp [antiTriangularWitness]
    · simp [antiTriangularWitness, h2]
  have he1 : antiTriangularEigenvalue (antiTriangularWitness K) 1 =
      ((-2 / 3 : K) : OnePoint K) := by
    rw [antiTriangularEigenvalue_of_ne_zero]
    · simp [antiTriangularWitness]
    · simp [antiTriangularWitness, h3]
  refine ⟨he0, he1, ?_⟩
  rw [he0, he1, OnePoint.reciprocal_coe_of_ne_zero (by norm_num)]
  simp only [OnePoint.coe_eq_coe]
  norm_num

/-- Over any characteristic-zero field `K`, the extended spectrum of
`(antiTriangularWitness K, (antiTriangularWitness K)ᵀ)` is `{(-3 / 2), (-2 / 3)}`. -/
theorem addPencilSpectrum_antiTriangularWitness (K : Type*) [Field K] [CharZero K] :
    addPencilSpectrum (antiTriangularWitness K) (antiTriangularWitness K)ᵀ =
      ({((-3 / 2 : K) : OnePoint K), ((-2 / 3 : K) : OnePoint K)} : Multiset (OnePoint K)) := by
  have hreg := isRegularAddPencil_antiTriangularWitness K
  have hanti : IsAntiTriangular
      ((1 : Matrix (Fin 2) (Fin 2) K)ᵀ * antiTriangularWitness K * 1) := by
    simpa using isAntiTriangular_antiTriangularWitness K
  have hspec := addPencilSpectrum_eq_of_isAntiTriangular hreg isUnit_one hanti
  simp only [Matrix.transpose_one, one_mul, mul_one] at hspec
  rw [← hspec]
  obtain ⟨he0, he1, _⟩ := antiTriangularEigenvalue_antiTriangularWitness K
  simp only [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero, he0, he1]
  rfl

/-- Negative witness: the $2 \times 2$ identity matrix is not anti-triangular over any nontrivial
ring `R`. -/
theorem not_isAntiTriangular_one_fin_two (R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    ¬IsAntiTriangular (1 : Matrix (Fin 2) (Fin 2) R) := by
  intro h
  have h00 := h 0 0 (by decide)
  simp at h00

/-- Singular anti-triangular witness
$S = \bigl[\begin{smallmatrix} 0 & 0 \\ 0 & 1 \end{smallmatrix}\bigr]$: nonzero and
anti-triangular, yet its transpose-palindromic pencil `(S, Sᵀ)` is singular. -/
@[expose] def singularAntiTriangularWitness (R : Type*) [Zero R] [One R] :
    Matrix (Fin 2) (Fin 2) R :=
  !![(0 : R), 0; 0, 1]

/-- Definitional expansion of `Matrix.singularAntiTriangularWitness`. -/
theorem singularAntiTriangularWitness_def (R : Type*) [Zero R] [One R] :
    singularAntiTriangularWitness R = !![(0 : R), 0; 0, 1] := rfl

/-- `singularAntiTriangularWitness K` is nonzero and anti-triangular, yet `(S, Sᵀ)` is not
regular over any field `K`. -/
theorem isAntiTriangular_singularAntiTriangularWitness_and_not_regular (K : Type*) [Field K] :
    singularAntiTriangularWitness K ≠ 0 ∧
      IsAntiTriangular (singularAntiTriangularWitness K) ∧
      ¬IsRegularAddPencil (singularAntiTriangularWitness K)
        (singularAntiTriangularWitness K)ᵀ := by
  refine ⟨fun h0 ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have h11 := congr_fun (congr_fun h0 1) 1
    simp [singularAntiTriangularWitness] at h11
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rfl
  · rw [isRegularAddPencil_iff, not_not, addPencilDet_of_isAntiTriangular]
    · simp [singularAntiTriangularWitness]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      rfl

end Witnesses

end Matrix
