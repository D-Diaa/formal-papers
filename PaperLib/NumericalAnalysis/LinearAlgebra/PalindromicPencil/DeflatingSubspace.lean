module

public import PaperLib.NumericalAnalysis.LinearAlgebra.PalindromicPencil.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Deflating Subspaces, Spectral Uniqueness, and Isotropy for Palindromic Pencils

This module develops the theory of deflating subspaces, graph subspaces, disjoint-spectrum
uniqueness, palindromic multiplicity parity at $\pm 1$, unit-disk eigenvalue splitting, and
reciprocal-free isotropy for additive linear matrix pencils $(A, B)$ and transpose-palindromic
pencils $(M, M^\top)$:

1. **Isotropy, deflating bases/subspaces, and graph subspaces (`Matrix`)**:
   `Matrix.IsMatrixIsotropic`, `Matrix.IsDeflatingBasis`, `Matrix.IsDeflatingSubspace`,
   automatic pencil regularity and spectrum inclusion
   `addPencilSpectrum A' B' ≤ addPencilSpectrum A B` over infinite fields, and the
   characterization `Matrix.IsGraphSubspace` on $n \oplus n$.
2. **Disjoint-complementary-spectrum uniqueness over $\mathbb{C}$ (`Matrix`)**:
   `Matrix.range_le_of_deflating_disjoint_addPencilSpectrum` and
   `Matrix.range_eq_of_deflating_disjoint_addPencilSpectrum`.
3. **Palindromic multiplicity parity, unit-disk splitting, and reciprocal-free isotropy
   (`Matrix`)**:
   `Matrix.even_addPencilMult_one`, `Matrix.even_addPencilMult_neg_one`,
   `Matrix.card_filter_openUnitDisk_addPencilSpectrum`,
   `Matrix.card_filter_extUnitDisk_addPencilSpectrum`, and
   `Matrix.isMatrixIsotropic_of_deflating_isReciprocalFree`.
4. **Non-degenerate `Fin 2` and `Fin 4` positive and negative witnesses (`Matrix`)**:
   explicit benchmark pencils, deflating bases, graph subspaces, and non-isotropic
   counter-witnesses.

## Main declarations

* `Matrix.IsMatrixIsotropic`, `Matrix.IsDeflatingBasis`, `Matrix.IsDeflatingSubspace`,
  `Matrix.IsDeflatingBasis.injective_mulVec_right`,
  `Matrix.IsDeflatingBasis.isRegularAddPencil`,
  `Matrix.IsDeflatingBasis.isDeflatingSubspace`,
  `Matrix.IsDeflatingBasis.addPencilSpectrum_le`,
  `Matrix.IsGraphSubspace`, `Matrix.isGraphSubspace_iff`.
* `Matrix.range_le_of_deflating_disjoint_addPencilSpectrum`,
  `Matrix.range_eq_of_deflating_disjoint_addPencilSpectrum`.
* `Matrix.even_addPencilMult_one`, `Matrix.even_addPencilMult_neg_one`,
  `Matrix.card_filter_openUnitDisk_addPencilSpectrum`,
  `Matrix.card_filter_extUnitDisk_addPencilSpectrum`,
  `Matrix.isMatrixIsotropic_of_deflating_isReciprocalFree`.
* `Matrix.palindromicBlockSplitWitness`, `Matrix.isRegularAddPencil_palindromicBlockSplitWitness`,
  `Matrix.card_filter_openUnitDisk_palindromicBlockSplitWitness`,
  `Matrix.isMatrixIsotropic_palindromicZeroInftyWitness_vec`,
  `Matrix.not_isMatrixIsotropic_one_finTwo_vec`.
-/

public section

open scoped Polynomial Matrix OnePoint

namespace Matrix

/-! ### Isotropy, deflating bases and subspaces, and graph subspaces -/

section Isotropy

variable {n k m R S : Type*} [Fintype n]

/-- A matrix `V : Matrix n k R` is `S`-isotropic for `S : Matrix n n R` if `Vᵀ * S * V = 0`. -/
@[expose] def IsMatrixIsotropic [Mul R] [AddCommMonoid R] (S : Matrix n n R) (V : Matrix n k R) :
    Prop :=
  Vᵀ * S * V = 0

/-- Definitional expansion of `Matrix.IsMatrixIsotropic`. -/
theorem isMatrixIsotropic_def [Mul R] [AddCommMonoid R] (S : Matrix n n R) (V : Matrix n k R) :
    IsMatrixIsotropic S V = (Vᵀ * S * V = 0) := rfl

@[simp, grind =]
theorem isMatrixIsotropic_iff [Mul R] [AddCommMonoid R] {S : Matrix n n R} {V : Matrix n k R} :
    IsMatrixIsotropic S V ↔ Vᵀ * S * V = 0 := Iff.rfl

/-- Every matrix `V` is `0`-isotropic. -/
theorem isMatrixIsotropic_zero_left [NonUnitalNonAssocSemiring R] (V : Matrix n k R) :
    IsMatrixIsotropic (0 : Matrix n n R) V := by
  simp [isMatrixIsotropic_iff]

/-- The zero matrix is `S`-isotropic for every `S`. -/
theorem isMatrixIsotropic_zero_right [NonUnitalNonAssocSemiring R] (S : Matrix n n R) :
    IsMatrixIsotropic S (0 : Matrix n k R) := by
  simp [isMatrixIsotropic_iff]

/-- Over a commutative semiring, `V` is `Sᵀ`-isotropic if and only if `V` is `S`-isotropic. -/
theorem IsMatrixIsotropic.transpose [CommSemiring R] {S : Matrix n n R} {V : Matrix n k R}
    (h : IsMatrixIsotropic S V) : IsMatrixIsotropic Sᵀ V := by
  rw [isMatrixIsotropic_iff] at h ⊢
  calc
    Vᵀ * Sᵀ * V = (Vᵀ * S * V)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.transpose_zero]

theorem isMatrixIsotropic_transpose_iff [CommSemiring R] {S : Matrix n n R} {V : Matrix n k R} :
    IsMatrixIsotropic Sᵀ V ↔ IsMatrixIsotropic S V :=
  ⟨fun h ↦ by simpa using h.transpose, IsMatrixIsotropic.transpose⟩

/-- Semiring homomorphisms preserve `IsMatrixIsotropic`. -/
theorem IsMatrixIsotropic.map [Semiring R] [Semiring S] (f : R →+* S)
    {M : Matrix n n R} {V : Matrix n k R} (h : IsMatrixIsotropic M V) :
    IsMatrixIsotropic (M.map f) (V.map f) := by
  rw [isMatrixIsotropic_iff] at h ⊢
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simpa [Matrix.mul_apply] using congr_arg f hij

/-- Right multiplication preserves `S`-isotropy over a commutative semiring. -/
theorem IsMatrixIsotropic.mul_right [Fintype k] [CommSemiring R]
    {S : Matrix n n R} {V : Matrix n k R}
    (h : IsMatrixIsotropic S V) (C : Matrix k m R) :
    IsMatrixIsotropic S (V * C) := by
  rw [isMatrixIsotropic_iff] at h ⊢
  calc
    (V * C)ᵀ * S * (V * C) = Cᵀ * (Vᵀ * S * V) * C := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

end Isotropy

section Deflating

variable {n k m K : Type*} [Fintype n] [Fintype k] [Fintype m] [Field K]

/-- A pair `(V, W)` of matrices in `Matrix n k K` is a deflating basis pair for the pencil
`(A, B)` with reduced pencil `(A', B')` on `k` if `V.mulVec` is injective, `A * V = W * A'`,
and `B * V = W * B'`. -/
@[expose] def IsDeflatingBasis (A B : Matrix n n K) (V W : Matrix n k K) (A' B' : Matrix k k K) :
    Prop :=
  Function.Injective V.mulVec ∧ A * V = W * A' ∧ B * V = W * B'

/-- Definitional expansion of `Matrix.IsDeflatingBasis`. -/
theorem isDeflatingBasis_def (A B : Matrix n n K) (V W : Matrix n k K) (A' B' : Matrix k k K) :
    IsDeflatingBasis A B V W A' B' =
      (Function.Injective V.mulVec ∧ A * V = W * A' ∧ B * V = W * B') := rfl

@[simp, grind =]
theorem isDeflatingBasis_iff {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K} :
    IsDeflatingBasis A B V W A' B' ↔
      Function.Injective V.mulVec ∧ A * V = W * A' ∧ B * V = W * B' := Iff.rfl

/-- Swapping `(A, B)` with `(B, A)` swaps `(A', B')` with `(B', A')` in `IsDeflatingBasis`. -/
theorem IsDeflatingBasis.swap {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (h : IsDeflatingBasis A B V W A' B') : IsDeflatingBasis B A V W B' A' :=
  ⟨h.1, h.2.2, h.2.1⟩

theorem isDeflatingBasis_swap_iff {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K} :
    IsDeflatingBasis B A V W B' A' ↔ IsDeflatingBasis A B V W A' B' :=
  ⟨IsDeflatingBasis.swap, IsDeflatingBasis.swap⟩

/-- Evaluation compatibility `(A + z • B) * V = W * (A' + z • B')` for a deflating basis pair. -/
theorem IsDeflatingBasis.eval {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (h : IsDeflatingBasis A B V W A' B') (z : K) :
    (A + z • B) * V = W * (A' + z • B') := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h.2.1, h.2.2]

/-- A submodule `𝒱 ≤ (n → K)` is a deflating subspace for `(A, B)` if there exists a submodule
`𝒲 ≤ (n → K)` with `Module.finrank K 𝒲 = Module.finrank K 𝒱` containing both
`Submodule.map A.mulVecLin 𝒱` and `Submodule.map B.mulVecLin 𝒱`. -/
@[expose] def IsDeflatingSubspace (A B : Matrix n n K) (𝒱 : Submodule K (n → K)) : Prop :=
  ∃ 𝒲 : Submodule K (n → K), Module.finrank K 𝒲 = Module.finrank K 𝒱 ∧
    Submodule.map A.mulVecLin 𝒱 ≤ 𝒲 ∧ Submodule.map B.mulVecLin 𝒱 ≤ 𝒲

/-- Definitional expansion of `Matrix.IsDeflatingSubspace`. -/
theorem isDeflatingSubspace_def (A B : Matrix n n K) (𝒱 : Submodule K (n → K)) :
    IsDeflatingSubspace A B 𝒱 =
      (∃ 𝒲 : Submodule K (n → K), Module.finrank K 𝒲 = Module.finrank K 𝒱 ∧
        Submodule.map A.mulVecLin 𝒱 ≤ 𝒲 ∧ Submodule.map B.mulVecLin 𝒱 ≤ 𝒲) := rfl

@[simp, grind =]
theorem isDeflatingSubspace_iff {A B : Matrix n n K} {𝒱 : Submodule K (n → K)} :
    IsDeflatingSubspace A B 𝒱 ↔
      ∃ 𝒲 : Submodule K (n → K), Module.finrank K 𝒲 = Module.finrank K 𝒱 ∧
        Submodule.map A.mulVecLin 𝒱 ≤ 𝒲 ∧ Submodule.map B.mulVecLin 𝒱 ≤ 𝒲 := Iff.rfl

/-- The zero subspace `⊥` is deflating for every pencil `(A, B)`. -/
theorem isDeflatingSubspace_bot (A B : Matrix n n K) : IsDeflatingSubspace A B ⊥ :=
  ⟨⊥, rfl, by simp, by simp⟩

/-- The whole space `⊤` is deflating for every pencil `(A, B)`. -/
theorem isDeflatingSubspace_top (A B : Matrix n n K) : IsDeflatingSubspace A B ⊤ :=
  ⟨⊤, rfl, le_top, le_top⟩

private theorem isUnit_nonsing_inv [DecidableEq n] {M : Matrix n n K} (hM : IsUnit M) :
    IsUnit M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hdet, Matrix.mul_nonsing_inv M hdet⟩, rfl⟩

private theorem isUnit_of_injective_mulVec [DecidableEq n] {M : Matrix n n K}
    (hinj : Function.Injective M.mulVec) : IsUnit M := by
  have hlin : Function.Injective M.mulVecLin := hinj
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hlin
  obtain ⟨g, hg⟩ := Function.bijective_iff_has_inverse.mp ⟨hlin, hsurj⟩
  have hrg : ∀ y, M.mulVec (g y) = y := hg.2
  let gLin : (n → K) →ₗ[K] (n → K) :=
    { toFun := g
      map_add' := fun x y ↦ hlin (by
        dsimp only [Matrix.mulVecLin_apply]; rw [hrg, Matrix.mulVec_add, hrg, hrg])
      map_smul' := fun c x ↦ hlin (by
        dsimp only [Matrix.mulVecLin_apply]; rw [hrg, Matrix.mulVec_smul, hrg, RingHom.id_apply]) }
  let A : Matrix n n K := LinearMap.toMatrix' gLin
  have hMA : M * A = 1 := by
    ext i j
    have h1 : (M.mulVec (g (Pi.single j 1))) i = (Pi.single j 1 : n → K) i :=
      congr_fun (hrg (Pi.single j 1)) i
    simpa [A, gLin, Matrix.mul_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply,
      Pi.single_apply, Matrix.one_apply] using h1
  have hAM : A * M = 1 := by
    ext i j
    have hcol : M.mulVec (Pi.single j 1) = ∑ l : n, M l j • Pi.single l 1 := by
      ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : gLin (M.mulVec (Pi.single j 1)) i = (Pi.single j 1 : n → K) i :=
      congr_fun (hg.1 (Pi.single j 1)) i
    rw [hcol, map_sum] at h2
    simpa [A, Matrix.mul_apply, LinearMap.toMatrix'_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm, Pi.single_apply, Matrix.one_apply] using h2
  exact ⟨⟨M, A, hMA, hAM⟩, rfl⟩

private theorem injective_mulVec_of_isUnit [DecidableEq n] {M : Matrix n n K} (hM : IsUnit M) :
    Function.Injective M.mulVec := by
  obtain ⟨u, rfl⟩ := hM
  intro x y hxy
  have h := congr_arg (u.inv.mulVec) hxy
  simpa [Matrix.mulVec_mulVec] using h

private theorem exists_isUnit_extend_left [DecidableEq n] {V : Matrix n k K}
    (hV : Function.Injective V.mulVec) :
    ∃ (r : ℕ) (e : k ⊕ Fin r ≃ n) (P : Matrix n n K),
      IsUnit P ∧ ∀ i (j : k), P i (e (Sum.inl j)) = V i j := by
  classical
  let U : Submodule K (n → K) := LinearMap.range V.mulVecLin
  have hfinU : Module.finrank K U = Fintype.card k := by
    rw [LinearMap.finrank_range_of_inj hV, Module.finrank_pi]
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl U
  have hsum : Module.finrank K U + Module.finrank K W' = Fintype.card n := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U W'
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi] at hmod
    exact hmod.symm
  let r : ℕ := Module.finrank K W'
  have hcard : Fintype.card (k ⊕ Fin r) = Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  let e : k ⊕ Fin r ≃ n := Fintype.equivOfCardEq hcard
  let bW : Module.Basis (Fin r) K W' := Module.finBasis K W'
  let P₀ : Matrix n (k ⊕ Fin r) K :=
    Matrix.of fun i s ↦ Sum.elim (fun j ↦ V i j) (fun l ↦ (bW l : n → K) i) s
  let P : Matrix n n K := P₀.submatrix id e.symm
  have hinjP₀ : Function.Injective P₀.mulVec := by
    change Function.Injective P₀.mulVecLin
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let x : k → K := fun j ↦ v (Sum.inl j)
    let y : Fin r → K := fun l ↦ v (Sum.inr l)
    have hsplit : P₀.mulVec v = V.mulVec x + ∑ l : Fin r, y l • (bW l : n → K) := by
      ext i
      simp [P₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x, y, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    change P₀.mulVec v = 0 at hv
    rw [hsplit, add_eq_zero_iff_eq_neg] at hv
    have hbot : V.mulVec x = 0 := by
      have hmem : V.mulVec x ∈ U ⊓ W' :=
        ⟨⟨x, rfl⟩, hv ▸ Submodule.neg_mem _
          (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (bW l).2)⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hx0 : x = 0 := hV (by simpa using hbot)
    have hy0' : (∑ l : Fin r, y l • bW l : W') = 0 := by
      ext i
      have h0 : (∑ l : Fin r, y l • (bW l : n → K)) i = 0 := by
        have : -(∑ l : Fin r, y l • (bW l : n → K)) = 0 := by rw [← hv, hbot]
        simpa using congr_fun this i
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h0
    have hy0 : y = 0 := funext (Fintype.linearIndependent_iff.mp bW.linearIndependent y hy0')
    ext s; cases s with | inl j => exact congr_fun hx0 j | inr l => exact congr_fun hy0 l
  have hinjP : Function.Injective P.mulVec := by
    intro u₁ u₂ hu
    have h0 : P₀.mulVec (fun s ↦ u₁ (e s)) = P₀.mulVec (fun s ↦ u₂ (e s)) := by
      ext i
      have hi := congr_fun hu i
      simp only [P, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hi
      rw [← e.sum_comp (fun a ↦ P₀ i (e.symm a) * u₁ a),
        ← e.sum_comp (fun a ↦ P₀ i (e.symm a) * u₂ a)] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    have h1 := hinjP₀ h0
    ext a; simpa using congr_fun h1 (e.symm a)
  refine ⟨r, e, P, isUnit_of_injective_mulVec hinjP, fun i j ↦ ?_⟩
  simp [P, P₀]

/-- Over an infinite field `K`, if `(A, B)` is a regular pencil and `(V, W)` is a deflating basis
pair for `(A, B)` with reduced pencil `(A', B')`, then `W.mulVec` is injective and `(A', B')` is
regular. -/
theorem IsDeflatingBasis.injective_mulVec_right_and_isRegularAddPencil [DecidableEq n]
    [DecidableEq k] [Infinite K] {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (hreg : IsRegularAddPencil A B) (hdef : IsDeflatingBasis A B V W A' B') :
    Function.Injective W.mulVec ∧ IsRegularAddPencil A' B' := by
  obtain ⟨z₀, hz₀⟩ := hreg.exists_isUnit_eval
  have heval : (A + z₀ • B) * V = W * (A' + z₀ • B') := hdef.eval z₀
  have hinjL : Function.Injective (((A + z₀ • B) * V).mulVec) := by
    have hcomp : ((A + z₀ • B) * V).mulVec = (A + z₀ • B).mulVec ∘ V.mulVec := by
      ext x; simp [Matrix.mulVec_mulVec]
    rw [hcomp]
    exact (injective_mulVec_of_isUnit hz₀).comp hdef.1
  have hinjR : Function.Injective ((W * (A' + z₀ • B')).mulVec) := by rwa [← heval]
  have hcompR : (W * (A' + z₀ • B')).mulVec = W.mulVec ∘ (A' + z₀ • B').mulVec := by
    ext x; simp [Matrix.mulVec_mulVec]
  rw [hcompR] at hinjR
  have hinjE' : Function.Injective (A' + z₀ • B').mulVec := hinjR.of_comp
  have huE' : IsUnit (A' + z₀ • B') := isUnit_of_injective_mulVec hinjE'
  have hsurjE' : Function.Surjective (A' + z₀ • B').mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinjE'
  have hinjW : Function.Injective W.mulVec := by
    intro y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := hsurjE' y₁
    obtain ⟨x₂, rfl⟩ := hsurjE' y₂
    exact congr_arg (A' + z₀ • B').mulVec (hinjR hy)
  exact ⟨hinjW, isRegularAddPencil_of_isUnit_eval huE'⟩

/-- Over an infinite field `K`, `W.mulVec` is injective for any deflating basis pair `(V, W)` of a
regular pencil `(A, B)`. -/
theorem IsDeflatingBasis.injective_mulVec_right [DecidableEq n] [Infinite K]
    {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (hreg : IsRegularAddPencil A B) (hdef : IsDeflatingBasis A B V W A' B') :
    Function.Injective W.mulVec := by
  classical
  exact (hdef.injective_mulVec_right_and_isRegularAddPencil hreg).1

/-- Over an infinite field `K`, the reduced pencil `(A', B')` on any deflating basis pair of a
regular pencil `(A, B)` is regular. -/
theorem IsDeflatingBasis.isRegularAddPencil [DecidableEq n] [DecidableEq k] [Infinite K]
    {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (hreg : IsRegularAddPencil A B) (hdef : IsDeflatingBasis A B V W A' B') :
    IsRegularAddPencil A' B' :=
  (hdef.injective_mulVec_right_and_isRegularAddPencil hreg).2

/-- The column space `LinearMap.range V.mulVecLin` of a deflating basis pair `(V, W)` for `(A, B)`
is a deflating subspace for `(A, B)`. -/
theorem IsDeflatingBasis.isDeflatingSubspace {A B : Matrix n n K} {V W : Matrix n k K}
    {A' B' : Matrix k k K} (hdef : IsDeflatingBasis A B V W A' B') :
    IsDeflatingSubspace A B (LinearMap.range V.mulVecLin) := by
  have hfinV : Module.finrank K (LinearMap.range V.mulVecLin) = Fintype.card k := by
    rw [LinearMap.finrank_range_of_inj hdef.1, Module.finrank_pi]
  have hle_n : Fintype.card k ≤ Fintype.card n := by
    simpa [hfinV, Module.finrank_pi] using Submodule.finrank_le (LinearMap.range V.mulVecLin)
  let U : Submodule K (n → K) := LinearMap.range W.mulVecLin
  have hfinU : Module.finrank K U ≤ Fintype.card k := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_le W.mulVecLin
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl U
  have hsum : Module.finrank K U + Module.finrank K C = Fintype.card n := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U C
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi] at hmod
    exact hmod.symm
  let d : ℕ := Fintype.card k - Module.finrank K U
  have hd_le : d ≤ Module.finrank K C := by omega
  let bC : Module.Basis (Fin (Module.finrank K C)) K C := Module.finBasis K C
  let fC : Fin d → (n → K) := fun i ↦ (bC ⟨i.1, lt_of_lt_of_le i.2 hd_le⟩ : n → K)
  let C' : Submodule K (n → K) := Submodule.span K (Set.range fC)
  have hC'_le : C' ≤ C := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bC _).2
  have hli_fC : LinearIndependent K fC := by
    have hinj_idx : Function.Injective (fun i : Fin d ↦ (⟨i.1, lt_of_lt_of_le i.2 hd_le⟩ :
        Fin (Module.finrank K C))) := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
    exact (bC.linearIndependent.comp _ hinj_idx).map' C.subtype (Submodule.ker_subtype C)
  have hfinC' : Module.finrank K C' = d := by
    rw [finrank_span_eq_card hli_fC, Fintype.card_fin]
  refine ⟨U ⊔ C', ?_, ?_, ?_⟩
  · have hdisj : Disjoint U C' := hcompl.disjoint.mono_right hC'_le
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U C'
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
    omega
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine Submodule.mem_sup_left ⟨A'.mulVec x, ?_⟩
    dsimp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← hdef.2.1, ← Matrix.mulVec_mulVec]
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine Submodule.mem_sup_left ⟨B'.mulVec x, ?_⟩
    dsimp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← hdef.2.2, ← Matrix.mulVec_mulVec]

private theorem exists_fromBlocks_of_isDeflatingBasis [DecidableEq n] [Infinite K]
    {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (hreg : IsRegularAddPencil A B) (hdef : IsDeflatingBasis A B V W A' B') :
    ∃ (r : ℕ) (e : k ⊕ Fin r ≃ n) (P Q : Matrix n n K)
      (A₁₂ B₁₂ : Matrix k (Fin r) K) (A₂₂ B₂₂ : Matrix (Fin r) (Fin r) K),
      IsUnit P ∧ IsUnit Q ∧
      (Q⁻¹ * A * P).reindex e.symm e.symm = fromBlocks A' A₁₂ 0 A₂₂ ∧
      (Q⁻¹ * B * P).reindex e.symm e.symm = fromBlocks B' B₁₂ 0 B₂₂ := by
  have hinjW : Function.Injective W.mulVec := hdef.injective_mulVec_right hreg
  obtain ⟨r, e, P, hP, hPV⟩ := exists_isUnit_extend_left hdef.1
  obtain ⟨rW, eW, Q₀, hQ₀, hQW₀⟩ := exists_isUnit_extend_left hinjW
  have hr_eq : rW = r := by
    have h1 := Fintype.card_congr e; have h2 := Fintype.card_congr eW
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2; omega
  rcases hr_eq with rfl
  let σ : n ≃ n := e.symm.trans eW
  let Q : Matrix n n K := Q₀.submatrix id σ
  have hQ : IsUnit Q := by
    refine isUnit_of_injective_mulVec fun u₁ u₂ hu ↦ ?_
    have h0 : Q₀.mulVec (fun a ↦ u₁ (σ.symm a)) = Q₀.mulVec (fun a ↦ u₂ (σ.symm a)) := by
      ext i
      have hi := congr_fun hu i
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hi
      have hsum (u : n → K) :
          (∑ a, Q₀ i (σ a) * u a) = (Q₀ *ᵥ fun a ↦ u (σ.symm a)) i := by
        simpa [Matrix.mulVec, dotProduct] using
          (σ.symm.sum_comp (fun a ↦ Q₀ i (σ a) * u a)).symm
      rw [← hsum u₁, ← hsum u₂]
      exact hi
    have h1 := injective_mulVec_of_isUnit hQ₀ h0
    ext b; simpa using congr_fun h1 (σ b)
  have hQW : ∀ i (j : k), Q i (e (Sum.inl j)) = W i j := by
    intro i j
    dsimp only [Q, σ, Matrix.submatrix_apply, id_eq]
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact hQW₀ i j
  let MA : Matrix (k ⊕ Fin rW) (k ⊕ Fin rW) K := (Q⁻¹ * A * P).reindex e.symm e.symm
  let MB : Matrix (k ⊕ Fin rW) (k ⊕ Fin rW) K := (Q⁻¹ * B * P).reindex e.symm e.symm
  have hblock (M : Matrix n n K) (M' : Matrix k k K) (hM : M * V = W * M') :
      ∀ (s : k ⊕ Fin rW) (j : k),
        ((Q⁻¹ * M * P).reindex e.symm e.symm) s (Sum.inl j) =
          Sum.elim (fun j' ↦ M' j' j) (fun _ ↦ 0) s := by
    intro s j
    let MM : Matrix (k ⊕ Fin rW) (k ⊕ Fin rW) K := (Q⁻¹ * M * P).reindex e.symm e.symm
    have hQMM : Q * (Q⁻¹ * M * P) = M * P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul]
    let d : n → K := fun a ↦
      MM (e.symm a) (Sum.inl j) - Sum.elim (fun j' ↦ M' j' j) (fun _ ↦ 0) (e.symm a)
    have hQd : Q.mulVec d = 0 := by
      ext i
      have h1 : (Q * (Q⁻¹ * M * P)) i (e (Sum.inl j)) = (M * P) i (e (Sum.inl j)) :=
        congr_fun (congr_fun hQMM i) (e (Sum.inl j))
      have hlhs : (Q * (Q⁻¹ * M * P)) i (e (Sum.inl j)) =
          ∑ s : k ⊕ Fin rW, Q i (e s) * MM s (Sum.inl j) := by
        rw [Matrix.mul_apply, ← e.sum_comp]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [MM]
      have hrhs : (M * P) i (e (Sum.inl j)) = ∑ j' : k, Q i (e (Sum.inl j')) * M' j' j := by
        calc
          (M * P) i (e (Sum.inl j)) = ∑ l : n, M i l * V l j := by simp [Matrix.mul_apply, hPV]
          _ = (W * M') i j := congr_fun (congr_fun hM i) j
          _ = ∑ j' : k, Q i (e (Sum.inl j')) * M' j' j := by simp [Matrix.mul_apply, hQW]
      have hsum_eq : ∑ s : k ⊕ Fin rW, Q i (e s) * MM s (Sum.inl j) =
          ∑ s : k ⊕ Fin rW, Q i (e s) * Sum.elim (fun j' ↦ M' j' j) (fun _ ↦ 0) s := by
        rw [← hlhs, h1, hrhs, Fintype.sum_sum_type]; simp
      simp only [Matrix.mulVec, dotProduct, d, Pi.zero_apply]
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact hsum_eq
    have hd0 : d = 0 := injective_mulVec_of_isUnit hQ (by simpa using hQd)
    simpa [d, MM] using sub_eq_zero.mp (congr_fun hd0 (e s))
  refine ⟨rW, e, P, Q,
    MA.submatrix Sum.inl Sum.inr, MB.submatrix Sum.inl Sum.inr,
    MA.submatrix Sum.inr Sum.inr, MB.submatrix Sum.inr Sum.inr, hP, hQ, ?_, ?_⟩
  · ext (j' | l') (j | l)
    · simpa [MA] using hblock A A' hdef.2.1 (Sum.inl j') j
    · rfl
    · simpa [MA] using hblock A A' hdef.2.1 (Sum.inr l') j
    · rfl
  · ext (j' | l') (j | l)
    · simpa [MB] using hblock B B' hdef.2.2 (Sum.inl j') j
    · rfl
    · simpa [MB] using hblock B B' hdef.2.2 (Sum.inr l') j
    · rfl

/-- Over an infinite field `K`, the extended eigenvalue multiset of a deflating reduced pencil
`(A', B')` is a submultiset of `addPencilSpectrum A B`. -/
theorem IsDeflatingBasis.addPencilSpectrum_le [DecidableEq n] [DecidableEq k] [Infinite K]
    {A B : Matrix n n K} {V W : Matrix n k K} {A' B' : Matrix k k K}
    (hreg : IsRegularAddPencil A B) (hdef : IsDeflatingBasis A B V W A' B') :
    addPencilSpectrum A' B' ≤ addPencilSpectrum A B := by
  obtain ⟨r, e, P, Q, A₁₂, B₁₂, A₂₂, B₂₂, hP, hQ, hA, hB⟩ :=
    exists_fromBlocks_of_isDeflatingBasis hreg hdef
  have hQinv : IsUnit Q⁻¹ := isUnit_nonsing_inv hQ
  have hregQP : IsRegularAddPencil (Q⁻¹ * A * P) (Q⁻¹ * B * P) := hreg.mul_mul hQinv hP
  have hregFB : IsRegularAddPencil (fromBlocks A' A₁₂ 0 A₂₂) (fromBlocks B' B₁₂ 0 B₂₂) := by
    rw [← hA, ← hB]; exact hregQP.reindex e.symm e.symm
  have hspec : addPencilSpectrum A B = addPencilSpectrum A' B' + addPencilSpectrum A₂₂ B₂₂ := by
    rw [← addPencilSpectrum_mul_mul hQinv hP, ← addPencilSpectrum_reindex e.symm e.symm,
      hA, hB, hregFB.addPencilSpectrum_fromBlocks_zero₂₁]
  rw [hspec]
  exact Multiset.le_add_right _ _

/-- A submodule `𝒱 ≤ (n ⊕ n → K)` is a graph subspace if
`𝒱 = LinearMap.range (fromRows 1 X).mulVecLin` for some `X : Matrix n n K`. -/
@[expose] def IsGraphSubspace [DecidableEq n] (𝒱 : Submodule K (n ⊕ n → K)) : Prop :=
  ∃ X : Matrix n n K, LinearMap.range (fromRows (1 : Matrix n n K) X).mulVecLin = 𝒱

/-- Definitional expansion of `Matrix.IsGraphSubspace`. -/
theorem isGraphSubspace_def [DecidableEq n] (𝒱 : Submodule K (n ⊕ n → K)) :
    IsGraphSubspace 𝒱 =
      (∃ X : Matrix n n K, LinearMap.range (fromRows (1 : Matrix n n K) X).mulVecLin = 𝒱) := rfl

private theorem injective_mulVec_fromRows_one [DecidableEq n] (X : Matrix n n K) :
    Function.Injective (fromRows (1 : Matrix n n K) X).mulVec := by
  intro x y hxy
  ext i
  have hi := congr_fun hxy (Sum.inl i)
  simpa [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct, Matrix.one_apply] using hi

/-- Every matrix `V : Matrix (n ⊕ n) n K` spanning a graph subspace has invertible top `n × n`
block `V.submatrix Sum.inl id`. -/
theorem IsGraphSubspace.isUnit_submatrix_inl [DecidableEq n] {𝒱 : Submodule K (n ⊕ n → K)}
    (hG : IsGraphSubspace 𝒱) {V : Matrix (n ⊕ n) n K}
    (hV_span : LinearMap.range V.mulVecLin = 𝒱) :
    IsUnit (V.submatrix Sum.inl id) := by
  obtain ⟨X, hX⟩ := hG
  have hinj1 := injective_mulVec_fromRows_one X
  have hfin : Module.finrank K 𝒱 = Fintype.card n := by
    rw [← hX, LinearMap.finrank_range_of_inj hinj1, Module.finrank_pi]
  have hinjV : Function.Injective V.mulVec := by
    have hfinV : Module.finrank K (LinearMap.range V.mulVecLin) = Module.finrank K (n → K) := by
      rw [hV_span, hfin, Module.finrank_pi]
    have hinj_rr : Function.Injective V.mulVecLin.rangeRestrict :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinV.symm).mpr
        (LinearMap.surjective_rangeRestrict V.mulVecLin)
    exact fun x y hxy ↦ hinj_rr (Subtype.ext hxy)
  refine isUnit_of_injective_mulVec fun x y hxy ↦ ?_
  suffices h0 : ∀ z : n → K, (V.submatrix Sum.inl id).mulVec z = 0 → z = 0 by
    exact sub_eq_zero.mp (h0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  intro z hz
  have hmem : V.mulVec z ∈ LinearMap.range (fromRows (1 : Matrix n n K) X).mulVecLin := by
    rw [hX, ← hV_span]; exact ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  have hw_inl : w = 0 := by
    ext i
    have hi : (fromRows (1 : Matrix n n K) X).mulVec w (Sum.inl i) = (V.mulVec z) (Sum.inl i) :=
      congr_fun hw (Sum.inl i)
    have h1 : (fromRows (1 : Matrix n n K) X).mulVec w (Sum.inl i) = w i := by
      simp [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct, Matrix.one_apply]
    have h2 : (V.mulVec z) (Sum.inl i) = (V.submatrix Sum.inl id).mulVec z i := by
      simp [Matrix.mulVec, dotProduct]
    rw [h1, h2, congr_fun hz i] at hi
    exact hi
  have hVz : V.mulVec z = 0 := by
    change (fromRows (1 : Matrix n n K) X).mulVec w = V.mulVec z at hw
    rw [← hw, hw_inl, Matrix.mulVec_zero]
  exact hinjV (by simpa using hVz)

/-- Characterization of graph subspaces on `n ⊕ n`: `𝒱` is a graph subspace if and only if
`Module.finrank K 𝒱 = Fintype.card n` and every full-column-rank matrix `V` spanning `𝒱` has
invertible top `n × n` block. -/
theorem isGraphSubspace_iff [DecidableEq n] {𝒱 : Submodule K (n ⊕ n → K)} :
    IsGraphSubspace 𝒱 ↔
      Module.finrank K 𝒱 = Fintype.card n ∧
        ∀ V : Matrix (n ⊕ n) n K,
          Function.Injective V.mulVec → LinearMap.range V.mulVecLin = 𝒱 →
            IsUnit (V.submatrix Sum.inl id) := by
  refine ⟨fun hG ↦ ?_, fun ⟨hfin, hunit⟩ ↦ ?_⟩
  · obtain ⟨X, hX⟩ := hG
    refine ⟨?_, fun V _ hV ↦ IsGraphSubspace.isUnit_submatrix_inl ⟨X, hX⟩ hV⟩
    rw [← hX, LinearMap.finrank_range_of_inj (injective_mulVec_fromRows_one X), Module.finrank_pi]
  · let b : Module.Basis n K 𝒱 :=
      (Module.finBasisOfFinrankEq K 𝒱 hfin).reindex (Fintype.equivFin n).symm
    let V : Matrix (n ⊕ n) n K := Matrix.of fun s j ↦ (b j : n ⊕ n → K) s
    have hV_apply (x : n → K) : V.mulVec x = ∑ j : n, x j • (b j : n ⊕ n → K) := by
      ext s
      simp [V, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hinjV : Function.Injective V.mulVec := by
      intro x y hxy
      suffices h0 : ∀ z : n → K, V.mulVec z = 0 → z = 0 from
        sub_eq_zero.mp (h0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
      intro z hz
      have hz' : (∑ j : n, z j • b j : 𝒱) = 0 := by
        ext s; simpa [hV_apply, Submodule.coe_sum, Submodule.coe_smul] using congr_fun hz s
      exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent z hz')
    have hspanV : LinearMap.range V.mulVecLin = 𝒱 := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change V.mulVec x ∈ 𝒱; rw [hV_apply]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2
      · intro v hv
        let y : n → K := b.repr ⟨v, hv⟩
        refine ⟨y, ?_⟩
        change V.mulVec y = v; rw [hV_apply]
        have hsum : (∑ j : n, y j • b j : 𝒱) = ⟨v, hv⟩ := b.sum_repr ⟨v, hv⟩
        simpa [Submodule.coe_sum, Submodule.coe_smul] using congr_arg Subtype.val hsum
    have hu₁ : IsUnit (V.submatrix Sum.inl id) := hunit V hinjV hspanV
    let V₁ : Matrix n n K := V.submatrix Sum.inl id
    let V₂ : Matrix n n K := V.submatrix Sum.inr id
    let X : Matrix n n K := V₂ * V₁⁻¹
    refine ⟨X, ?_⟩
    have hmul : V * V₁⁻¹ = fromRows (1 : Matrix n n K) X := by
      ext (i | i) j
      · change (V₁ * V₁⁻¹) i j = (1 : Matrix n n K) i j
        rw [Matrix.mul_nonsing_inv V₁ ((Matrix.isUnit_iff_isUnit_det V₁).mp hu₁)]
      · rfl
    rw [← hmul, ← hspanV]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨V₁⁻¹.mulVec x, by simp [Matrix.mulVec_mulVec]⟩
    · rintro _ ⟨x, rfl⟩
      have hV1 : V₁⁻¹.mulVec (V₁.mulVec x) = x := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul V₁ ((Matrix.isUnit_iff_isUnit_det V₁).mp hu₁), Matrix.one_mulVec]
      refine ⟨V₁.mulVec x, ?_⟩
      dsimp only [Matrix.mulVecLin_apply]
      rw [← Matrix.mulVec_mulVec, hV1]

end Deflating

/-! ### Disjoint-complementary-spectrum uniqueness over `ℂ` -/

section ComplexUniqueness

variable {k₁ k₂ m : Type*} [Fintype k₁] [DecidableEq k₁]
  [Fintype k₂] [DecidableEq k₂] [Fintype m] [DecidableEq m]

private theorem mem_addPencilSpectrum_of_mulVec_eq_smul
    {A B : Matrix m m ℂ} (hreg : IsRegularAddPencil A B)
    {z₀ : ℂ} (hz₀ : IsUnit (A + z₀ • B))
    {μ : ℂ} {v : m → ℂ} (hv : v ≠ 0)
    (heig : ((A + z₀ • B)⁻¹ * B).mulVec v = μ • v) :
    (if μ = 0 then (∞ : OnePoint ℂ) else ((z₀ - μ⁻¹ : ℂ) : OnePoint ℂ)) ∈
      addPencilSpectrum A B := by
  have hassoc : (A + z₀ • B) * ((A + z₀ • B)⁻¹ * B) = B := by
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz₀), Matrix.one_mul]
  have hBv : B.mulVec v = (A + z₀ • B).mulVec (μ • v) := by
    have h1 := congr_arg (A + z₀ • B).mulVec heig
    rw [Matrix.mulVec_mulVec, hassoc] at h1
    exact h1
  split_ifs with hμ
  · subst hμ
    simp only [zero_smul, Matrix.mulVec_zero] at hBv
    rw [hreg.mem_addPencilSpectrum_iff, isAddPencilEigenvalue_infty]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hBv⟩
  · rw [hreg.mem_addPencilSpectrum_iff, isAddPencilEigenvalue_coe]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    have hsmul : (A + z₀ • B).mulVec (μ • v) = μ • (A + z₀ • B).mulVec v :=
      (A + z₀ • B).mulVecLin.map_smul μ v
    calc
      (A + (z₀ - μ⁻¹) • B).mulVec v
          = (A + z₀ • B).mulVec v - μ⁻¹ • B.mulVec v := by
              rw [sub_smul, ← add_sub_assoc, Matrix.sub_mulVec, Matrix.smul_mulVec]
      _ = (A + z₀ • B).mulVec v - μ⁻¹ • (μ • (A + z₀ • B).mulVec v) := by rw [hBv, hsmul]
      _ = 0 := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul, sub_self]

private theorem eq_zero_of_mul_eq_mul_of_disjoint_addPencilSpectrum
    {A₁ B₁ : Matrix k₁ k₁ ℂ} {A₂ B₂ : Matrix m m ℂ} {X Y : Matrix k₁ m ℂ}
    (hreg₁ : IsRegularAddPencil A₁ B₁) (hreg₂ : IsRegularAddPencil A₂ B₂)
    (hdisj : Disjoint (addPencilSpectrum A₁ B₁) (addPencilSpectrum A₂ B₂))
    (hA : A₁ * X = Y * A₂) (hB : B₁ * X = Y * B₂) :
    X = 0 := by
  by_contra hX
  obtain ⟨z₀, hz₁, hz₂⟩ := hreg₁.exists_isUnit_eval_pair hreg₂
  let E₁ : Matrix k₁ k₁ ℂ := A₁ + z₀ • B₁
  let E₂ : Matrix m m ℂ := A₂ + z₀ • B₂
  have hE : E₁ * X = Y * E₂ := by
    simp only [E₁, E₂, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hA, hB]
  have hY : Y = E₁ * X * E₂⁻¹ := by
    calc
      Y = Y * (E₂ * E₂⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det E₂).mp hz₂), Matrix.mul_one]
      _ = (Y * E₂) * E₂⁻¹ := by rw [Matrix.mul_assoc]
      _ = E₁ * X * E₂⁻¹ := by rw [← hE]
  let T₁ : Matrix k₁ k₁ ℂ := E₁⁻¹ * B₁
  let T₂ : Matrix m m ℂ := E₂⁻¹ * B₂
  have hT : T₁ * X = X * T₂ := by
    have hE₁inv := Matrix.nonsing_inv_mul E₁ ((Matrix.isUnit_iff_isUnit_det E₁).mp hz₁)
    calc
      T₁ * X = E₁⁻¹ * (B₁ * X) := by simp [T₁, Matrix.mul_assoc]
      _ = E₁⁻¹ * (Y * B₂) := by rw [hB]
      _ = (E₁⁻¹ * E₁) * X * T₂ := by simp [hY, T₂, Matrix.mul_assoc]
      _ = X * T₂ := by rw [hE₁inv, Matrix.one_mul]
  let f : (m → ℂ) →ₗ[ℂ] (k₁ → ℂ) := X.mulVecLin
  have hf_ne : f ≠ 0 := by
    intro hf0; apply hX; ext i j
    have h := congr_fun (LinearMap.congr_fun hf0 (Pi.single j 1)) i
    simpa [f, Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hR_ne : Nontrivial (LinearMap.range f) := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hbot; apply hf_ne
    refine LinearMap.ext fun u ↦ ?_
    have hu : f u ∈ LinearMap.range f := ⟨u, rfl⟩
    rw [hbot] at hu
    simpa using hu
  have hR_inv : ∀ w ∈ LinearMap.range f, T₁.mulVecLin w ∈ LinearMap.range f := by
    rintro _ ⟨v, rfl⟩
    refine ⟨T₂.mulVec v, ?_⟩
    dsimp only [f, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec]
  let T₁R : Module.End ℂ (LinearMap.range f) := T₁.mulVecLin.restrict hR_inv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T₁R
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw_val_ne : (w : k₁ → ℂ) ≠ 0 := fun h0 ↦ hw.2 (Subtype.ext h0)
  have hw_eig : T₁.mulVec (w : k₁ → ℂ) = μ • (w : k₁ → ℂ) := by
    simpa [T₁R] using congr_arg Subtype.val hw.apply_eq_smul
  have hz_mem₁ : (if μ = 0 then (∞ : OnePoint ℂ) else ((z₀ - μ⁻¹ : ℂ) : OnePoint ℂ)) ∈
      addPencilSpectrum A₁ B₁ :=
    mem_addPencilSpectrum_of_mulVec_eq_smul hreg₁ hz₁ hw_val_ne hw_eig
  have hker_inv : LinearMap.ker f ≤ (LinearMap.ker f).comap T₂.mulVecLin := by
    intro v hv
    rw [Submodule.mem_comap]
    rw [LinearMap.mem_ker] at hv ⊢
    change X.mulVec (T₂.mulVec v) = 0
    rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec]
    change T₁.mulVec (f v) = 0
    rw [hv, Matrix.mulVec_zero]
  let Q := (m → ℂ) ⧸ LinearMap.ker f
  let T₂Q : Module.End ℂ Q :=
    Submodule.mapQ (LinearMap.ker f) (LinearMap.ker f) T₂.mulVecLin hker_inv
  let eQ : Q ≃ₗ[ℂ] LinearMap.range f := f.quotKerEquivRange
  have heQ_comm : ∀ q : Q, (eQ (T₂Q q) : k₁ → ℂ) = T₁.mulVec (eQ q : k₁ → ℂ) := by
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hlhs : (eQ (T₂Q (Submodule.Quotient.mk v)) : k₁ → ℂ) = (X * T₂).mulVec v := by
      rw [Submodule.mapQ_apply, LinearMap.quotKerEquivRange_apply_mk]
      dsimp only [f, Matrix.mulVecLin_apply]; rw [Matrix.mulVec_mulVec]
    have hrhs : T₁.mulVec (eQ (Submodule.Quotient.mk v) : k₁ → ℂ) = (T₁ * X).mulVec v := by
      rw [LinearMap.quotKerEquivRange_apply_mk]
      dsimp only [f, Matrix.mulVecLin_apply]; rw [Matrix.mulVec_mulVec]
    rw [hlhs, hrhs, hT]
  let q₀ : Q := eQ.symm w
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hw.2 (by simpa [q₀] using congr_arg eQ h0)
  have hq₀_eig : T₂Q q₀ = μ • q₀ := by
    apply eQ.injective; ext i
    simpa [q₀, Submodule.coe_smul, hw_eig] using congr_fun (heQ_comm q₀) i
  have hdet_zero : (T₂ - μ • 1).det = 0 := by
    by_contra hdet_ne
    have hu_sub : IsUnit (T₂ - μ • 1) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    have hsurjQ : Function.Surjective (T₂Q - μ • (1 : Module.End ℂ Q)) := by
      intro q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨Submodule.Quotient.mk ((T₂ - μ • 1)⁻¹.mulVec v), ?_⟩
      have hsub_mul : T₂.mulVec ((T₂ - μ • 1)⁻¹.mulVec v) -
          μ • ((T₂ - μ • 1)⁻¹.mulVec v) = v := by
        have h1 : (T₂ - μ • 1).mulVec ((T₂ - μ • 1)⁻¹.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_sub),
            Matrix.one_mulVec]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact h1
      exact congr_arg Submodule.Quotient.mk hsub_mul
    have hinjQ : Function.Injective (T₂Q - μ • (1 : Module.End ℂ Q)) :=
      (LinearMap.injective_iff_surjective (f := T₂Q - μ • (1 : Module.End ℂ Q))).mpr hsurjQ
    have hkill : (T₂Q - μ • (1 : Module.End ℂ Q)) q₀ = 0 := by
      simp [LinearMap.sub_apply, hq₀_eig]
    exact hq₀_ne (hinjQ (by simpa using hkill))
  obtain ⟨v₂, hv₂_ne, hv₂_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have hv₂_smul : T₂.mulVec v₂ = μ • v₂ :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv₂_eig)
  have hz_mem₂ : (if μ = 0 then (∞ : OnePoint ℂ) else ((z₀ - μ⁻¹ : ℂ) : OnePoint ℂ)) ∈
      addPencilSpectrum A₂ B₂ :=
    mem_addPencilSpectrum_of_mulVec_eq_smul hreg₂ hz₂ hv₂_ne hv₂_smul
  exact Multiset.disjoint_left.mp hdisj hz_mem₁ hz_mem₂

/-- Disjoint-complementary-spectrum subspace inclusion over `ℂ`: if `(A, B)` is regular on
`k₁ ⊕ k₂`, `Q⁻¹ * A * P` and `Q⁻¹ * B * P` are block upper-triangular with bottom-right pencil
`(A₂₂, B₂₂)`, and `(V₂, W₂)` is a deflating basis pair for `(A, B)` with reduced pencil `(A₂, B₂)`
whose spectrum is disjoint from `addPencilSpectrum A₂₂ B₂₂`, then `LinearMap.range V₂.mulVecLin` is
contained in the span of the first `k₁` columns of `P`. -/
theorem range_le_of_deflating_disjoint_addPencilSpectrum
    {A B P Q : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℂ}
    {A₁₁ B₁₁ : Matrix k₁ k₁ ℂ} {A₁₂ B₁₂ : Matrix k₁ k₂ ℂ} {A₂₂ B₂₂ : Matrix k₂ k₂ ℂ}
    {V₂ W₂ : Matrix (k₁ ⊕ k₂) m ℂ} {A₂ B₂ : Matrix m m ℂ}
    (hreg : IsRegularAddPencil A B) (hP : IsUnit P) (hQ : IsUnit Q)
    (hA : Q⁻¹ * A * P = fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : Q⁻¹ * B * P = fromBlocks B₁₁ B₁₂ 0 B₂₂)
    (hdef : IsDeflatingBasis A B V₂ W₂ A₂ B₂)
    (hdisj : Disjoint (addPencilSpectrum A₂ B₂) (addPencilSpectrum A₂₂ B₂₂)) :
    LinearMap.range V₂.mulVecLin ≤ LinearMap.range (P.submatrix id Sum.inl).mulVecLin := by
  let X₁ : Matrix k₁ m ℂ := (P⁻¹ * V₂).submatrix Sum.inl id
  let X₂ : Matrix k₂ m ℂ := (P⁻¹ * V₂).submatrix Sum.inr id
  let Y₁ : Matrix k₁ m ℂ := (Q⁻¹ * W₂).submatrix Sum.inl id
  let Y₂ : Matrix k₂ m ℂ := (Q⁻¹ * W₂).submatrix Sum.inr id
  have hPV₂ : P⁻¹ * V₂ = fromRows X₁ X₂ := by ext (i | i) j <;> rfl
  have hQW₂ : Q⁻¹ * W₂ = fromRows Y₁ Y₂ := by ext (i | i) j <;> rfl
  have hmulA : (Q⁻¹ * A * P) * (P⁻¹ * V₂) = (Q⁻¹ * W₂) * A₂ := by
    calc
      (Q⁻¹ * A * P) * (P⁻¹ * V₂)
          = Q⁻¹ * A * (P * P⁻¹) * V₂ := by simp [Matrix.mul_assoc]
      _ = Q⁻¹ * (A * V₂) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.mul_one,
            Matrix.mul_assoc]
      _ = (Q⁻¹ * W₂) * A₂ := by rw [hdef.2.1, Matrix.mul_assoc]
  have hmulB : (Q⁻¹ * B * P) * (P⁻¹ * V₂) = (Q⁻¹ * W₂) * B₂ := by
    calc
      (Q⁻¹ * B * P) * (P⁻¹ * V₂)
          = Q⁻¹ * B * (P * P⁻¹) * V₂ := by simp [Matrix.mul_assoc]
      _ = Q⁻¹ * (B * V₂) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.mul_one,
            Matrix.mul_assoc]
      _ = (Q⁻¹ * W₂) * B₂ := by rw [hdef.2.2, Matrix.mul_assoc]
  rw [hA, hPV₂, hQW₂, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at hmulA
  rw [hB, hPV₂, hQW₂, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at hmulB
  have hA₂₂ : A₂₂ * X₂ = Y₂ * A₂ := by
    ext i j
    have hij := congr_fun (congr_fun hmulA (Sum.inr i)) j
    simpa only [Matrix.fromRows_apply_inr, Matrix.zero_mul, zero_add] using hij
  have hB₂₂ : B₂₂ * X₂ = Y₂ * B₂ := by
    ext i j
    have hij := congr_fun (congr_fun hmulB (Sum.inr i)) j
    simpa only [Matrix.fromRows_apply_inr, Matrix.zero_mul, zero_add] using hij
  have hQinv : IsUnit Q⁻¹ := isUnit_nonsing_inv hQ
  have hregFB : IsRegularAddPencil (fromBlocks A₁₁ A₁₂ 0 A₂₂) (fromBlocks B₁₁ B₁₂ 0 B₂₂) := by
    rw [← hA, ← hB]; exact hreg.mul_mul hQinv hP
  have hreg₂₂ : IsRegularAddPencil A₂₂ B₂₂ :=
    (isRegularAddPencil_fromBlocks_zero₂₁_iff.mp hregFB).2
  have hreg₂ : IsRegularAddPencil A₂ B₂ := hdef.isRegularAddPencil hreg
  have hX₂ : X₂ = 0 :=
    eq_zero_of_mul_eq_mul_of_disjoint_addPencilSpectrum hreg₂₂ hreg₂ hdisj.symm hA₂₂ hB₂₂
  have hV₂ : V₂ = P * fromRows X₁ 0 := by
    calc
      V₂ = (P * P⁻¹) * V₂ := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]
      _ = P * (P⁻¹ * V₂) := by rw [Matrix.mul_assoc]
      _ = P * fromRows X₁ 0 := by rw [hPV₂, hX₂]
  rintro _ ⟨v, rfl⟩
  have hrows : (fromRows X₁ (0 : Matrix k₂ m ℂ)).mulVec v = Sum.elim (X₁.mulVec v) 0 := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct]
  have hsub : P.mulVec (Sum.elim (X₁.mulVec v) 0) =
      (P.submatrix id Sum.inl).mulVec (X₁.mulVec v) := by
    ext s; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcol : (P.submatrix id Sum.inl).mulVec (X₁.mulVec v) = V₂.mulVec v := by
    rw [hV₂, ← Matrix.mulVec_mulVec, hrows, hsub]
  exact ⟨X₁.mulVec v, hcol⟩

/-- Disjoint-complementary-spectrum subspace uniqueness over `ℂ`: under the hypotheses of
`Matrix.range_le_of_deflating_disjoint_addPencilSpectrum`, if `Fintype.card m = Fintype.card k₁`,
then `LinearMap.range V₂.mulVecLin = LinearMap.range (P.submatrix id Sum.inl).mulVecLin`. -/
theorem range_eq_of_deflating_disjoint_addPencilSpectrum
    {A B P Q : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℂ}
    {A₁₁ B₁₁ : Matrix k₁ k₁ ℂ} {A₁₂ B₁₂ : Matrix k₁ k₂ ℂ} {A₂₂ B₂₂ : Matrix k₂ k₂ ℂ}
    {V₂ W₂ : Matrix (k₁ ⊕ k₂) m ℂ} {A₂ B₂ : Matrix m m ℂ}
    (hreg : IsRegularAddPencil A B) (hP : IsUnit P) (hQ : IsUnit Q)
    (hA : Q⁻¹ * A * P = fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : Q⁻¹ * B * P = fromBlocks B₁₁ B₁₂ 0 B₂₂)
    (hdef : IsDeflatingBasis A B V₂ W₂ A₂ B₂)
    (hdisj : Disjoint (addPencilSpectrum A₂ B₂) (addPencilSpectrum A₂₂ B₂₂))
    (hcard : Fintype.card m = Fintype.card k₁) :
    LinearMap.range V₂.mulVecLin = LinearMap.range (P.submatrix id Sum.inl).mulVecLin := by
  have hle := range_le_of_deflating_disjoint_addPencilSpectrum hreg hP hQ hA hB hdef hdisj
  have hinjP₁ : Function.Injective (P.submatrix id Sum.inl).mulVec := by
    intro x y hxy
    have h0 : P.mulVec (Sum.elim x 0) = P.mulVec (Sum.elim y 0) := by
      ext s
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congr_fun hxy s
    have h1 := injective_mulVec_of_isUnit hP h0
    ext i; simpa using congr_fun h1 (Sum.inl i)
  have hfin₁ : Module.finrank ℂ (LinearMap.range V₂.mulVecLin) = Fintype.card m := by
    rw [LinearMap.finrank_range_of_inj hdef.1, Module.finrank_pi]
  have hfin₂ : Module.finrank ℂ (LinearMap.range (P.submatrix id Sum.inl).mulVecLin) =
      Fintype.card k₁ := by
    rw [LinearMap.finrank_range_of_inj hinjP₁, Module.finrank_pi]
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

end ComplexUniqueness

/-! ### Palindromic multiplicity parity at `±1`, unit-disk splitting, and isotropy -/

section PalindromicProperties

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

private lemma ite_one_zero_eq_zero {P : Prop} [Decidable P] (h : ¬P) :
    (if P then (1 : ℕ) else 0) = 0 := by split_ifs; rfl

private lemma ite_one_zero_eq_one {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ℕ) else 0) = 1 := by split_ifs; rfl

private theorem even_card_of_involution_no_fixed {α : Type*} [DecidableEq α]
    (ι : α ≃ α) (hι : ∀ x, ι (ι x) = x) :
    ∀ (N : ℕ) (S : Multiset α), S.card = N →
      (∀ x ∈ S, ι x ≠ x) → (∀ x, S.count (ι x) = S.count x) → Even S.card := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S hcard hnofix hsym
    by_cases hS : S = 0
    · subst hS; simp
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hS
      have hix_ne : ι x ≠ x := hnofix x hx
      have hix_mem : ι x ∈ S := by
        rw [← Multiset.count_pos, hsym x, Multiset.count_pos]; exact hx
      let S₁ : Multiset α := S.erase x
      have hx_S₁ : ι x ∈ S₁ := (Multiset.mem_erase_of_ne hix_ne).mpr hix_mem
      let S₂ : Multiset α := S₁.erase (ι x)
      have hcard₁ : S₁.card + 1 = S.card := Multiset.card_erase_add_one hx
      have hcard₂ : S₂.card + 1 = S₁.card := Multiset.card_erase_add_one hx_S₁
      have hS₂_card : S₂.card = N - 2 := by omega
      have hS₂_lt : S₂.card < N := by omega
      have hsym₂ : ∀ y, S₂.count (ι y) = S₂.count y := by
        intro y
        have hcount_y : S₂.count y =
            S.count y - (if y = x then 1 else 0) - (if y = ι x then 1 else 0) := by
          dsimp only [S₂, S₁]
          by_cases hyix : y = ι x
          · rw [hyix, Multiset.count_erase_self, Multiset.count_erase_of_ne hix_ne,
              ite_one_zero_eq_zero hix_ne, ite_one_zero_eq_one rfl]; omega
          · rw [Multiset.count_erase_of_ne hyix]
            by_cases hyx : y = x
            · rw [hyx, Multiset.count_erase_self, ite_one_zero_eq_one rfl,
                ite_one_zero_eq_zero hix_ne.symm]; omega
            · rw [Multiset.count_erase_of_ne hyx, ite_one_zero_eq_zero hyx,
                ite_one_zero_eq_zero hyix]; omega
        have hcount_iy : S₂.count (ι y) =
            S.count (ι y) - (if ι y = x then 1 else 0) - (if ι y = ι x then 1 else 0) := by
          dsimp only [S₂, S₁]
          by_cases hiyix : ι y = ι x
          · rw [hiyix, Multiset.count_erase_self, Multiset.count_erase_of_ne hix_ne,
              ite_one_zero_eq_zero hix_ne, ite_one_zero_eq_one rfl]; omega
          · rw [Multiset.count_erase_of_ne hiyix]
            by_cases hiyx : ι y = x
            · rw [hiyx, Multiset.count_erase_self, ite_one_zero_eq_one rfl,
                ite_one_zero_eq_zero hix_ne.symm]; omega
            · rw [Multiset.count_erase_of_ne hiyx, ite_one_zero_eq_zero hiyx,
                ite_one_zero_eq_zero hiyix]; omega
        have heq1 : (ι y = x) ↔ (y = ι x) :=
          ⟨fun h ↦ by rw [← h, hι], fun h ↦ by rw [h, hι]⟩
        have heq2 : (ι y = ι x) ↔ (y = x) := ι.injective.eq_iff
        rw [hcount_iy, hcount_y, hsym y]
        by_cases hyx : y = x
        · subst hyx
          rw [ite_one_zero_eq_one rfl, ite_one_zero_eq_zero hix_ne.symm,
            ite_one_zero_eq_zero hix_ne, ite_one_zero_eq_one rfl]; omega
        · by_cases hyix : y = ι x
          · subst hyix; rw [hι]
            rw [ite_one_zero_eq_zero hix_ne, ite_one_zero_eq_one rfl,
              ite_one_zero_eq_one rfl, ite_one_zero_eq_zero hix_ne.symm]; omega
          · have hiyx : ι y ≠ x := mt heq1.mp hyix
            have hiyix : ι y ≠ ι x := mt heq2.mp hyx
            rw [ite_one_zero_eq_zero hyx, ite_one_zero_eq_zero hyix,
              ite_one_zero_eq_zero hiyx, ite_one_zero_eq_zero hiyix]
      have hev := ih S₂.card hS₂_lt S₂ rfl
        (fun y hy ↦ hnofix y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))) hsym₂
      have hS_eq : S.card = S₂.card + 2 := by omega
      rw [hS_eq]
      exact hev.add even_two

private theorem even_addPencilMult_sum_one_neg_one {r : ℕ} (hcard : Fintype.card n = 2 * r)
    {M : Matrix n n ℂ} (hreg : IsRegularAddPencil M Mᵀ) :
    Even (addPencilMult M Mᵀ ((1 : ℂ) : OnePoint ℂ) +
      addPencilMult M Mᵀ ((-1 : ℂ) : OnePoint ℂ)) := by
  classical
  let Λ : Multiset (OnePoint ℂ) := addPencilSpectrum M Mᵀ
  let Λ' : Multiset (OnePoint ℂ) :=
    Λ.filter (fun z ↦ z ≠ ((1 : ℂ) : OnePoint ℂ) ∧ z ≠ ((-1 : ℂ) : OnePoint ℂ))
  have h1_ne : ((1 : ℂ) : OnePoint ℂ) ≠ ((-1 : ℂ) : OnePoint ℂ) := by
    intro h
    have h' : (1 : ℂ) = -1 := OnePoint.coe_injective h
    norm_num at h'
  have hpart : Λ.card = Λ'.card + Λ.count ((1 : ℂ) : OnePoint ℂ) +
      Λ.count ((-1 : ℂ) : OnePoint ℂ) := by
    have h1 := Multiset.filter_add_not (fun z : OnePoint ℂ ↦ z = ((1 : ℂ) : OnePoint ℂ)) Λ
    have h2 := Multiset.filter_add_not (fun z : OnePoint ℂ ↦ z = ((-1 : ℂ) : OnePoint ℂ))
      (Λ.filter (fun z : OnePoint ℂ ↦ z ≠ ((1 : ℂ) : OnePoint ℂ)))
    have hΛ' : Multiset.filter (fun a : OnePoint ℂ ↦ ¬a = ((-1 : ℂ) : OnePoint ℂ))
        (Λ.filter (fun z : OnePoint ℂ ↦ z ≠ ((1 : ℂ) : OnePoint ℂ))) = Λ' := by
      ext z
      simp only [Λ', Multiset.count_filter]
      by_cases h1z : z ≠ ((1 : ℂ) : OnePoint ℂ) <;>
        by_cases h2z : z ≠ ((-1 : ℂ) : OnePoint ℂ) <;> simp [h1z, h2z]
    have hsum_all :
        Multiset.filter (fun z : OnePoint ℂ ↦ z = ((1 : ℂ) : OnePoint ℂ)) Λ +
          (Multiset.filter (fun z : OnePoint ℂ ↦ z = ((-1 : ℂ) : OnePoint ℂ))
            (Λ.filter (fun z : OnePoint ℂ ↦ z ≠ ((1 : ℂ) : OnePoint ℂ))) +
            Λ') = Λ := by
      rw [← hΛ', h2, h1]
    have hcard_all := congr_arg Multiset.card hsum_all
    simp only [Multiset.card_add] at hcard_all
    have hf1 : (Λ.filter (fun z : OnePoint ℂ ↦ z = ((1 : ℂ) : OnePoint ℂ))).card =
        Λ.count ((1 : ℂ) : OnePoint ℂ) := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm
    have hf2 : ((Λ.filter (fun z : OnePoint ℂ ↦ z ≠ ((1 : ℂ) : OnePoint ℂ))).filter
        (fun z : OnePoint ℂ ↦ z = ((-1 : ℂ) : OnePoint ℂ))).card =
        Λ.count ((-1 : ℂ) : OnePoint ℂ) := by
      rw [Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
      congr 1; exact Multiset.filter_congr fun z _ ↦
        ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, by rw [← h]; exact h1_ne.symm⟩⟩
    rw [hf1, hf2] at hcard_all
    omega
  have hev_Λ' : Even Λ'.card := by
    refine even_card_of_involution_no_fixed OnePoint.reciprocal
      OnePoint.reciprocal_apply_reciprocal Λ'.card Λ' rfl ?_ ?_
    · intro z hz
      rw [Multiset.mem_filter] at hz
      intro hfix
      rcases (OnePoint.reciprocal_eq_self_iff).mp hfix with h | h
      · exact hz.2.1 h
      · exact hz.2.2 h
    · intro z
      have hrec1 : OnePoint.reciprocal ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
        rw [OnePoint.reciprocal_coe_of_ne_zero one_ne_zero, inv_one]
      have hrecm1 : OnePoint.reciprocal ((-1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
        rw [OnePoint.reciprocal_coe_of_ne_zero (by norm_num), inv_neg, inv_one]
      have hiff : (OnePoint.reciprocal z ≠ ((1 : ℂ) : OnePoint ℂ) ∧
          OnePoint.reciprocal z ≠ ((-1 : ℂ) : OnePoint ℂ)) ↔
          (z ≠ ((1 : ℂ) : OnePoint ℂ) ∧ z ≠ ((-1 : ℂ) : OnePoint ℂ)) := by
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hz ↦ h1 (hz ▸ hrec1), fun hz ↦ h2 (hz ▸ hrecm1)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun hz ↦ h1 ?_, fun hz ↦ h2 ?_⟩⟩
        · rw [← OnePoint.reciprocal_apply_reciprocal z, hz, hrec1]
        · rw [← OnePoint.reciprocal_apply_reciprocal z, hz, hrecm1]
      simp only [Λ', Multiset.count_filter, hiff]
      split_ifs
      · simp [Λ]
      · rfl
  have hΛ_card : Λ.card = 2 * r := by rw [hreg.card_addPencilSpectrum, hcard]
  obtain ⟨a, ha⟩ := hev_Λ'
  have hsum_even : Even (Λ.count ((1 : ℂ) : OnePoint ℂ) + Λ.count ((-1 : ℂ) : OnePoint ℂ)) :=
    ⟨r - a, by omega⟩
  simpa [Λ] using hsum_even

private theorem neg_one_pow_mul_self (i : ℕ) : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
  rw [← mul_pow]; norm_num

private theorem eval_neg_one_reflect_of_natDegree_le {N : ℕ} {g : ℂ[X]} (hdeg : g.natDegree ≤ N) :
    (Polynomial.reflect N g).eval (-1 : ℂ) = (-1 : ℂ) ^ N * g.eval (-1 : ℂ) := by
  have href_deg : (Polynomial.reflect N g).natDegree ≤ N :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le href_deg),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  change ∑ i ∈ Finset.range (N + 1), (Polynomial.reflect N g).coeff i * (-1 : ℂ) ^ i =
    ∑ i ∈ Finset.range (N + 1), (-1 : ℂ) ^ N * (g.coeff i * (-1 : ℂ) ^ i)
  rw [← Finset.sum_range_reflect (fun i ↦ (Polynomial.reflect N g).coeff i * (-1 : ℂ) ^ i) (N + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hsub : N + 1 - 1 - i = N - i := by omega
  have hsub2 : N - (N - i) = i := Nat.sub_sub_self hi_le
  rw [hsub, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N i), hsub2]
  have hpow : (-1 : ℂ) ^ (N - i) = (-1 : ℂ) ^ N * (-1 : ℂ) ^ i := by
    calc
      (-1 : ℂ) ^ (N - i) = (-1 : ℂ) ^ (N - i) * ((-1 : ℂ) ^ i * (-1 : ℂ) ^ i) := by
            rw [neg_one_pow_mul_self, mul_one]
      _ = ((-1 : ℂ) ^ (N - i + i)) * (-1 : ℂ) ^ i := by rw [← pow_add]; ring
      _ = (-1 : ℂ) ^ N * (-1 : ℂ) ^ i := by rw [Nat.sub_add_cancel hi_le]
  rw [hpow]; ring

/-- For an even-sized regular transpose-palindromic pencil `(M, Mᵀ)` over `ℂ`, the algebraic
multiplicity of `-1` is even. -/
theorem even_addPencilMult_neg_one {r : ℕ} (hcard : Fintype.card n = 2 * r)
    {M : Matrix n n ℂ} (hreg : IsRegularAddPencil M Mᵀ) :
    Even (addPencilMult M Mᵀ ((-1 : ℂ) : OnePoint ℂ)) := by
  let p : ℂ[X] := addPencilDet M Mᵀ
  have hp : p ≠ 0 := hreg
  have hdeg : p.natDegree ≤ 2 * r := hcard ▸ natDegree_addPencilDet_le M Mᵀ
  have hrefl : Polynomial.reflect (2 * r) p = p := by
    simpa [p, hcard] using reflect_addPencilDet_tPalindromic M
  set m : ℕ := p.rootMultiplicity (-1)
  obtain ⟨g, hg⟩ := Polynomial.pow_rootMultiplicity_dvd p (-1)
  have hxm_ne : (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m ≠ 0 :=
    pow_ne_zero m (Polynomial.X_sub_C_ne_zero (-1))
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hp)
  have hg_eval : g.eval (-1) ≠ 0 := by
    intro hev
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr
      ⟨q, by rw [hg, pow_succ]; ring⟩
    omega
  have hxm_deg : ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hp_deg : p.natDegree = m + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hxm_ne hg_ne, hxm_deg]
  have hm_le : m ≤ 2 * r := by omega
  have hg_deg : g.natDegree ≤ 2 * r - m := by omega
  have h2r : 2 * r = m + (2 * r - m) := (Nat.add_sub_of_le hm_le).symm
  have hrefl_xm : Polynomial.reflect m ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m) =
      (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hd1 : ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ k).natDegree ≤ k := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have href1 : Polynomial.reflect 1 (Polynomial.X - Polynomial.C (-1 : ℂ)) =
          Polynomial.X - Polynomial.C (-1 : ℂ) := by
        rw [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one,
          map_neg, map_one]; ring
      have hd2 : (Polynomial.X - Polynomial.C (-1 : ℂ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_X_sub_C (-1 : ℂ)).le
      rw [pow_succ, Polynomial.reflect_mul _ _ hd1 hd2, ih, href1]
  have h_eq : (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m * g =
      (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m * Polynomial.reflect (2 * r - m) g := by
    calc
      (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m * g = p := hg.symm
      _ = Polynomial.reflect (2 * r) p := hrefl.symm
      _ = Polynomial.reflect (m + (2 * r - m))
            ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m * g) := by
          rw [← h2r, hg]
      _ = Polynomial.reflect m ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m) *
            Polynomial.reflect (2 * r - m) g := Polynomial.reflect_mul _ _ hxm_deg.le hg_deg
      _ = (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m * Polynomial.reflect (2 * r - m) g := by
            rw [hrefl_xm]
  have hg_refl : g = Polynomial.reflect (2 * r - m) g := mul_left_cancel₀ hxm_ne h_eq
  have heval_eq := congr_arg (Polynomial.eval (-1 : ℂ)) hg_refl
  rw [eval_neg_one_reflect_of_natDegree_le hg_deg] at heval_eq
  have hpow_eq : ((-1 : ℂ) ^ (2 * r - m)) = 1 :=
    mul_right_cancel₀ hg_eval (by simpa using heval_eq.symm)
  obtain ⟨a, ha⟩ := (neg_one_pow_eq_one_iff_even (by norm_num)).mp hpow_eq
  rw [hreg.addPencilMult_coe]
  change Even m
  exact ⟨r - a, by omega⟩

/-- For an even-sized regular transpose-palindromic pencil `(M, Mᵀ)` over `ℂ`, the algebraic
multiplicity of `1` is even. -/
theorem even_addPencilMult_one {r : ℕ} (hcard : Fintype.card n = 2 * r)
    {M : Matrix n n ℂ} (hreg : IsRegularAddPencil M Mᵀ) :
    Even (addPencilMult M Mᵀ ((1 : ℂ) : OnePoint ℂ)) := by
  have hsum := even_addPencilMult_sum_one_neg_one hcard hreg
  have hneg := even_addPencilMult_neg_one hcard hreg
  exact (Nat.even_add.mp hsum).mpr hneg

private theorem card_filter_disks_addPencilSpectrum {r : ℕ} (hcard : Fintype.card n = 2 * r)
    {M : Matrix n n ℂ} (hreg : IsRegularAddPencil M Mᵀ)
    (hno_circle : ∀ z ∈ addPencilSpectrum M Mᵀ, z ∉ OnePoint.unitCircle)
    (p₁ : DecidablePred (· ∈ OnePoint.openUnitDisk))
    (p₂ : DecidablePred (· ∈ OnePoint.extUnitDisk)) :
    (@Multiset.filter _ (· ∈ OnePoint.openUnitDisk) p₁ (addPencilSpectrum M Mᵀ)).card = r ∧
    (@Multiset.filter _ (· ∈ OnePoint.extUnitDisk) p₂ (addPencilSpectrum M Mᵀ)).card = r := by
  let Λ : Multiset (OnePoint ℂ) := addPencilSpectrum M Mᵀ
  change (@Multiset.filter _ (· ∈ OnePoint.openUnitDisk) p₁ Λ).card = r ∧
    (@Multiset.filter _ (· ∈ OnePoint.extUnitDisk) p₂ Λ).card = r
  have hpart : Λ.card = (@Multiset.filter _ (· ∈ OnePoint.openUnitDisk) p₁ Λ).card +
      (@Multiset.filter _ (· ∈ OnePoint.extUnitDisk) p₂ Λ).card := by
    have h1 := @Multiset.filter_add_not _ (· ∈ OnePoint.openUnitDisk) p₁ Λ
    have h2 : @Multiset.filter _ (fun z ↦ ¬z ∈ OnePoint.openUnitDisk) (fun z ↦ instDecidableNot) Λ =
        @Multiset.filter _ (· ∈ OnePoint.extUnitDisk) p₂ Λ := by
      refine Multiset.filter_congr fun z hz ↦ ?_
      refine ⟨fun hnot ↦ ?_, fun hext ↦
        Set.disjoint_right.mp OnePoint.disjoint_openUnitDisk_extUnitDisk hext⟩
      have huniv : z ∈ OnePoint.openUnitDisk ∪ OnePoint.unitCircle ∪ OnePoint.extUnitDisk := by
        rw [OnePoint.openUnitDisk_union_unitCircle_union_extUnitDisk]; trivial
      rcases huniv with (hd | hc) | he
      · exact False.elim (hnot hd)
      · exact False.elim (hno_circle z hz hc)
      · exact he
    rw [h2] at h1
    simpa using (congr_arg Multiset.card h1).symm
  have heq_ext : (@Multiset.filter _ (· ∈ OnePoint.extUnitDisk) p₂ Λ).card =
      (@Multiset.filter _ (· ∈ OnePoint.openUnitDisk) p₁ Λ).card := by
    have hmap : @Multiset.filter _ (· ∈ OnePoint.openUnitDisk) p₁ (Λ.map OnePoint.reciprocal) =
        (@Multiset.filter _ (fun z ↦ OnePoint.reciprocal z ∈ OnePoint.openUnitDisk)
          (fun z ↦ p₁ (OnePoint.reciprocal z)) Λ).map OnePoint.reciprocal :=
      Multiset.filter_map _ _ _
    have hfilt : @Multiset.filter _ (fun z ↦ OnePoint.reciprocal z ∈ OnePoint.openUnitDisk)
          (fun z ↦ p₁ (OnePoint.reciprocal z)) Λ =
        @Multiset.filter _ (· ∈ OnePoint.extUnitDisk) p₂ Λ := by
      refine Multiset.filter_congr fun z _ ↦ OnePoint.reciprocal_mem_openUnitDisk_iff
    have hrec : Λ.map OnePoint.reciprocal = Λ := map_reciprocal_addPencilSpectrum_tPalindromic M
    have hcard_eq := congr_arg Multiset.card hmap
    rw [hrec, hfilt, Multiset.card_map] at hcard_eq
    exact hcard_eq.symm
  have hΛ : Λ.card = 2 * r := by rw [hreg.card_addPencilSpectrum, hcard]
  exact ⟨by omega, by omega⟩

/-- Unit-disk eigenvalue splitting for regular transpose-palindromic pencils over `ℂ`: if
`Fintype.card n = 2 * r`, `IsRegularAddPencil M Mᵀ`, and `addPencilSpectrum M Mᵀ` has no points on
`OnePoint.unitCircle`, then exactly `r` extended eigenvalues (counted with multiplicity) lie in
`OnePoint.openUnitDisk`. -/
theorem card_filter_openUnitDisk_addPencilSpectrum {r : ℕ} (hcard : Fintype.card n = 2 * r)
    {M : Matrix n n ℂ} (hreg : IsRegularAddPencil M Mᵀ)
    (hno_circle : ∀ z ∈ addPencilSpectrum M Mᵀ, z ∉ OnePoint.unitCircle)
    [DecidablePred (· ∈ OnePoint.openUnitDisk)] :
    ((addPencilSpectrum M Mᵀ).filter (· ∈ OnePoint.openUnitDisk)).card = r := by
  exact (card_filter_disks_addPencilSpectrum hcard hreg hno_circle
    inferInstance (Classical.decPred _)).1

/-- Exterior-disk eigenvalue splitting for regular transpose-palindromic pencils over `ℂ`: under the
hypotheses of `Matrix.card_filter_openUnitDisk_addPencilSpectrum`, exactly `r` extended eigenvalues
(counted with multiplicity) lie in `OnePoint.extUnitDisk`. -/
theorem card_filter_extUnitDisk_addPencilSpectrum {r : ℕ} (hcard : Fintype.card n = 2 * r)
    {M : Matrix n n ℂ} (hreg : IsRegularAddPencil M Mᵀ)
    (hno_circle : ∀ z ∈ addPencilSpectrum M Mᵀ, z ∉ OnePoint.unitCircle)
    [DecidablePred (· ∈ OnePoint.extUnitDisk)] :
    ((addPencilSpectrum M Mᵀ).filter (· ∈ OnePoint.extUnitDisk)).card = r := by
  exact (card_filter_disks_addPencilSpectrum hcard hreg hno_circle
    (Classical.decPred _) inferInstance).2

/-- Reciprocal-free deflating subspaces of regular transpose-palindromic pencils over `ℂ` are
automatically `M`-isotropic: if `IsRegularAddPencil M Mᵀ`, `IsDeflatingBasis M Mᵀ V W A' B'`, and
`OnePoint.IsReciprocalFreeMultiset (addPencilSpectrum A' B')`, then `Vᵀ * M * V = 0`. -/
theorem isMatrixIsotropic_of_deflating_isReciprocalFree
    {M : Matrix n n ℂ} {V W : Matrix n k ℂ} {A' B' : Matrix k k ℂ}
    (hreg : IsRegularAddPencil M Mᵀ)
    (hdef : IsDeflatingBasis M Mᵀ V W A' B')
    (hrec : OnePoint.IsReciprocalFreeMultiset (addPencilSpectrum A' B')) :
    IsMatrixIsotropic M V := by
  have hreg' : IsRegularAddPencil A' B' := hdef.isRegularAddPencil hreg
  have hreg_tr : IsRegularAddPencil B'ᵀ A'ᵀ := hreg'.swap.transpose
  let S : Matrix k k ℂ := Vᵀ * W
  have hSA' : Vᵀ * M * V = S * A' := by
    calc
      Vᵀ * M * V = Vᵀ * (M * V) := by rw [Matrix.mul_assoc]
      _ = Vᵀ * (W * A') := by rw [hdef.2.1]
      _ = S * A' := by simp [S, Matrix.mul_assoc]
  have hSB' : Vᵀ * Mᵀ * V = S * B' := by
    calc
      Vᵀ * Mᵀ * V = Vᵀ * (Mᵀ * V) := by rw [Matrix.mul_assoc]
      _ = Vᵀ * (W * B') := by rw [hdef.2.2]
      _ = S * B' := by simp [S, Matrix.mul_assoc]
  have hB'S : B'ᵀ * Sᵀ = S * A' := by
    calc
      B'ᵀ * Sᵀ = (W * B')ᵀ * V := by simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Mᵀ * V)ᵀ * V := by rw [← hdef.2.2]
      _ = Vᵀ * M * V := by simp [Matrix.transpose_mul]
      _ = S * A' := hSA'
  have hA'S : A'ᵀ * Sᵀ = S * B' := by
    calc
      A'ᵀ * Sᵀ = (W * A')ᵀ * V := by simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M * V)ᵀ * V := by rw [← hdef.2.1]
      _ = Vᵀ * Mᵀ * V := by simp [Matrix.transpose_mul]
      _ = S * B' := hSB'
  have hdisj : Disjoint (addPencilSpectrum B'ᵀ A'ᵀ) (addPencilSpectrum A' B') := by
    rw [addPencilSpectrum_transpose, ← map_reciprocal_addPencilSpectrum, Multiset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz₁
    exact OnePoint.isReciprocalFreeMultiset_iff.mp hrec w hw hz₂
  have hST0 : Sᵀ = 0 :=
    eq_zero_of_mul_eq_mul_of_disjoint_addPencilSpectrum hreg_tr hreg' hdisj hB'S hA'S
  have hS0 : S = 0 := by rw [← Matrix.transpose_transpose S, hST0, Matrix.transpose_zero]
  rw [isMatrixIsotropic_iff, hSA', hS0, Matrix.zero_mul]

end PalindromicProperties

/-! ### Non-degenerate `Fin 2` and `Fin 4` positive and negative witnesses -/

section Witnesses

/-- Non-degenerate $4 \times 4$ transpose-palindromic witness over `ℂ` formed by the direct sum of
$\bigl[\begin{smallmatrix} 0 & 1 \\ 2 & 0 \end{smallmatrix}\bigr]$ and
$\bigl[\begin{smallmatrix} 0 & 1 \\ 3 & 0 \end{smallmatrix}\bigr]$, whose extended spectrum is
$\{-1/2, -1/3, -2, -3\}$ (two eigenvalues in $\mathbb{D}$ and two in
$\mathbb{D}_{\mathrm{ext}}$). -/
@[expose] def palindromicBlockSplitWitness : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 2
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 2 then 3
    else 0

/-- Definitional expansion of `Matrix.palindromicBlockSplitWitness`. -/
theorem palindromicBlockSplitWitness_def :
    palindromicBlockSplitWitness =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 0 then 2
        else if i = 2 ∧ j = 3 then 1
        else if i = 3 ∧ j = 2 then 3
        else 0 := rfl

private def blockSplitEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1 + 2, by omega⟩)
  invFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
  left_inv s := by rcases s with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def offdiag2 (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then a else 0

private theorem offdiag2_spec (a : ℂ) (ha : a ≠ 0) :
    IsRegularAddPencil (offdiag2 a) (offdiag2 a)ᵀ ∧
      addPencilSpectrum (offdiag2 a) (offdiag2 a)ᵀ =
        {((-a⁻¹ : ℂ) : OnePoint ℂ), ((-a : ℂ) : OnePoint ℂ)} := by
  have h1 : Polynomial.C a * Polynomial.C (-a⁻¹) = Polynomial.C (-1 : ℂ) := by
    rw [← Polynomial.C_mul, mul_neg, mul_inv_cancel₀ ha]
  have h2 : Polynomial.C a * Polynomial.C (-a) = Polynomial.C (-(a * a)) := by
    rw [← Polynomial.C_mul, mul_neg]
  have hsq : Polynomial.C a ^ 2 = Polynomial.C (a * a) := by rw [sq, ← Polynomial.C_mul]
  have hrhs : Polynomial.C a * (Polynomial.X - Polynomial.C (-a⁻¹)) *
      (Polynomial.X - Polynomial.C (-a)) =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.X +
        Polynomial.C (a * a) * Polynomial.X + Polynomial.C a := by
    calc
      Polynomial.C a * (Polynomial.X - Polynomial.C (-a⁻¹)) *
          (Polynomial.X - Polynomial.C (-a))
          = Polynomial.C a * Polynomial.X ^ 2 -
              (Polynomial.C a * Polynomial.C (-a⁻¹)) * Polynomial.X -
              (Polynomial.C a * Polynomial.C (-a)) * Polynomial.X +
              (Polynomial.C a * Polynomial.C (-a⁻¹)) * Polynomial.C (-a) := by ring
      _ = Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C (-1 : ℂ) * Polynomial.X -
            Polynomial.C (-(a * a)) * Polynomial.X + Polynomial.C (-1 : ℂ) * Polynomial.C (-a) := by
            rw [h1, h2]
      _ = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.X +
            Polynomial.C (a * a) * Polynomial.X + Polynomial.C a := by
            simp only [Polynomial.C_neg, Polynomial.C_1]; ring
  have hdet : addPencilDet (offdiag2 a) (offdiag2 a)ᵀ =
      Polynomial.C (-a) * ((Polynomial.X - Polynomial.C (-a⁻¹)) *
        (Polynomial.X - Polynomial.C (-a))) := by
    rw [addPencilDet_def, Matrix.det_fin_two]
    have hentry :
        ((offdiag2 a).map (Polynomial.C : ℂ →+* ℂ[X]) +
            (Polynomial.X : ℂ[X]) • (offdiag2 a)ᵀ.map (Polynomial.C : ℂ →+* ℂ[X])) 0 0 *
          ((offdiag2 a).map (Polynomial.C : ℂ →+* ℂ[X]) +
            (Polynomial.X : ℂ[X]) • (offdiag2 a)ᵀ.map (Polynomial.C : ℂ →+* ℂ[X])) 1 1 -
        ((offdiag2 a).map (Polynomial.C : ℂ →+* ℂ[X]) +
            (Polynomial.X : ℂ[X]) • (offdiag2 a)ᵀ.map (Polynomial.C : ℂ →+* ℂ[X])) 0 1 *
          ((offdiag2 a).map (Polynomial.C : ℂ →+* ℂ[X]) +
            (Polynomial.X : ℂ[X]) • (offdiag2 a)ᵀ.map (Polynomial.C : ℂ →+* ℂ[X])) 1 0 =
        (0 : ℂ[X]) - (Polynomial.C 1 + Polynomial.X * Polynomial.C a) *
          (Polynomial.C a + Polynomial.X * Polynomial.C 1) := by simp [offdiag2, Function.swap]
    rw [hentry, Polynomial.C_1]
    calc
      (0 : ℂ[X]) - (1 + Polynomial.X * Polynomial.C a) * (Polynomial.C a + Polynomial.X * 1)
          = -(Polynomial.C a * Polynomial.X ^ 2 + Polynomial.X +
              Polynomial.C a ^ 2 * Polynomial.X + Polynomial.C a) := by ring
      _ = -(Polynomial.C a * Polynomial.X ^ 2 + Polynomial.X +
            Polynomial.C (a * a) * Polynomial.X + Polynomial.C a) := by rw [hsq]
      _ = -(Polynomial.C a * (Polynomial.X - Polynomial.C (-a⁻¹)) *
            (Polynomial.X - Polynomial.C (-a))) := by rw [← hrhs]
      _ = Polynomial.C (-a) * ((Polynomial.X - Polynomial.C (-a⁻¹)) *
            (Polynomial.X - Polynomial.C (-a))) := by simp only [Polynomial.C_neg]; ring
  have hprod_ne : (Polynomial.X - Polynomial.C (-a⁻¹)) * (Polynomial.X - Polynomial.C (-a)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hreg : IsRegularAddPencil (offdiag2 a) (offdiag2 a)ᵀ := by
    rw [isRegularAddPencil_iff, hdet]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr ha)) hprod_ne
  have hroots : (addPencilDet (offdiag2 a) (offdiag2 a)ᵀ).roots = {-a⁻¹, -a} := by
    rw [hdet, Polynomial.roots_C_mul _ (neg_ne_zero.mpr ha), Polynomial.roots_mul hprod_ne,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; simp
  have hdeg : (addPencilDet (offdiag2 a) (offdiag2 a)ᵀ).natDegree = 2 := by
    rw [hdet, Polynomial.natDegree_C_mul (neg_ne_zero.mpr ha),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  refine ⟨hreg, ?_⟩
  rw [hreg.addPencilSpectrum_eq, hroots, hdeg, Fintype.card_fin]; simp

/-- The pencil `(palindromicBlockSplitWitness, palindromicBlockSplitWitnessᵀ)` is regular over `ℂ`
and has no extended eigenvalues on `OnePoint.unitCircle`. -/
theorem isRegularAddPencil_palindromicBlockSplitWitness :
    IsRegularAddPencil palindromicBlockSplitWitness palindromicBlockSplitWitnessᵀ ∧
      ∀ z ∈ addPencilSpectrum palindromicBlockSplitWitness palindromicBlockSplitWitnessᵀ,
        z ∉ OnePoint.unitCircle := by
  have hreindex :
      palindromicBlockSplitWitness.reindex blockSplitEquiv.symm blockSplitEquiv.symm =
        fromBlocks (offdiag2 2) 0 0 (offdiag2 3) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [palindromicBlockSplitWitness, blockSplitEquiv, offdiag2]
  have hreindexT :
      palindromicBlockSplitWitnessᵀ.reindex blockSplitEquiv.symm blockSplitEquiv.symm =
        fromBlocks (offdiag2 2)ᵀ 0 0 (offdiag2 3)ᵀ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [palindromicBlockSplitWitness, blockSplitEquiv, offdiag2, Function.swap]
  obtain ⟨hreg₁, hspec₁⟩ := offdiag2_spec 2 (by norm_num)
  obtain ⟨hreg₂, hspec₂⟩ := offdiag2_spec 3 (by norm_num)
  have hreg : IsRegularAddPencil palindromicBlockSplitWitness palindromicBlockSplitWitnessᵀ := by
    rw [← isRegularAddPencil_reindex_iff blockSplitEquiv.symm blockSplitEquiv.symm,
      hreindex, hreindexT]
    exact isRegularAddPencil_fromBlocks_zero₂₁_iff.mpr ⟨hreg₁, hreg₂⟩
  have hspec : addPencilSpectrum palindromicBlockSplitWitness palindromicBlockSplitWitnessᵀ =
      {((-2⁻¹ : ℂ) : OnePoint ℂ), ((-2 : ℂ) : OnePoint ℂ),
       ((-3⁻¹ : ℂ) : OnePoint ℂ), ((-3 : ℂ) : OnePoint ℂ)} := by
    classical
    rw [← addPencilSpectrum_reindex blockSplitEquiv.symm blockSplitEquiv.symm,
      hreindex, hreindexT, addPencilSpectrum_fromBlocks_zero₂₁ 0 0 hreg₁ hreg₂, hspec₁, hspec₂]
    refine Multiset.ext.mpr fun z ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add,
      Multiset.count_cons, Multiset.count_singleton]
  refine ⟨hreg, fun z hz hc ↦ ?_⟩
  rw [hspec] at hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [OnePoint.coe_mem_unitCircle_iff] at hc <;> norm_num at hc

/-- Exact $2 + 2$ unit-disk / exterior-disk eigenvalue split for
`Matrix.palindromicBlockSplitWitness` over `ℂ`. -/
theorem card_filter_openUnitDisk_palindromicBlockSplitWitness :
    (@Multiset.filter _ (· ∈ OnePoint.openUnitDisk) (Classical.decPred _)
      (addPencilSpectrum palindromicBlockSplitWitness palindromicBlockSplitWitnessᵀ)).card = 2 ∧
    (@Multiset.filter _ (· ∈ OnePoint.extUnitDisk) (Classical.decPred _)
      (addPencilSpectrum palindromicBlockSplitWitness palindromicBlockSplitWitnessᵀ)).card = 2 := by
  obtain ⟨hreg, hno⟩ := isRegularAddPencil_palindromicBlockSplitWitness
  have hcard : Fintype.card (Fin 4) = 2 * 2 := by decide
  exact ⟨@card_filter_openUnitDisk_addPencilSpectrum _ _ _ 2 hcard _ hreg hno (Classical.decPred _),
    @card_filter_extUnitDisk_addPencilSpectrum _ _ _ 2 hcard _ hreg hno (Classical.decPred _)⟩

/-- Positive $2 \times 2$ isotropy witness: the first standard basis vector $e_0$ spans a
$1$-dimensional deflating subspace of `(palindromicZeroInftyWitness ℂ, ᵀ)` with reciprocal-free
reduced spectrum $\{0\}$, and is `palindromicZeroInftyWitness ℂ`-isotropic. -/
theorem isMatrixIsotropic_palindromicZeroInftyWitness_vec :
    let M := palindromicZeroInftyWitness ℂ
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let A' : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B' : Matrix (Fin 1) (Fin 1) ℂ := 1
    IsDeflatingBasis M Mᵀ V W A' B' ∧
      OnePoint.IsReciprocalFreeMultiset (addPencilSpectrum A' B') ∧
      IsMatrixIsotropic M V := by
  intro M V W A' B'
  have hdef : IsDeflatingBasis M Mᵀ V W A' B' := by
    refine ⟨fun x y hxy ↦ ?_, ?_, ?_⟩
    · ext j; fin_cases j; simpa [V, Matrix.mulVec, dotProduct] using congr_fun hxy 0
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, V, W, A', palindromicZeroInftyWitness_def, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, V, W, B', palindromicZeroInftyWitness_def, Matrix.mul_apply]
  have hdet' : addPencilDet A' B' = Polynomial.X := by
    rw [addPencilDet_def]; ext k; simp [A', B', Matrix.det_unique]
  have hreg' : IsRegularAddPencil A' B' := by
    rw [isRegularAddPencil_iff, hdet']; exact Polynomial.X_ne_zero
  have hrec : OnePoint.IsReciprocalFreeMultiset (addPencilSpectrum A' B') := by
    have hroots : (Polynomial.X : ℂ[X]).roots = {0} := by
      have hX : (Polynomial.X : ℂ[X]) = Polynomial.X - Polynomial.C 0 := by simp
      rw [hX, Polynomial.roots_X_sub_C]
    rw [hreg'.addPencilSpectrum_eq, hdet', hroots]; simp [OnePoint.isReciprocalFreeMultiset_iff]
  exact ⟨hdef, hrec, isMatrixIsotropic_of_deflating_isReciprocalFree
    (isRegularAddPencil_palindromicZeroInftyWitness (K := ℂ)).1 hdef hrec⟩

/-- Negative sharpness witness for isotropy: for `M = (1 : Matrix (Fin 2) (Fin 2) ℂ)`, the pencil
`(M, Mᵀ)` is regular with spectrum `{-1, -1}` (multiplicity $2$ at $-1$), `e₀` spans a
$1$-dimensional deflating subspace with non-reciprocal-free reduced spectrum `{-1}`, and `e₀` is
not `M`-isotropic. -/
theorem not_isMatrixIsotropic_one_finTwo_vec :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    IsRegularAddPencil M Mᵀ ∧ addPencilMult M Mᵀ ((-1 : ℂ) : OnePoint ℂ) = 2 ∧
      IsDeflatingBasis M Mᵀ V V (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      ¬OnePoint.IsReciprocalFreeMultiset
        (addPencilSpectrum (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      ¬IsMatrixIsotropic M V := by
  intro M V
  have hdetM : addPencilDet M Mᵀ = (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ 2 := by
    rw [addPencilDet_def, Matrix.det_fin_two]; simp [M]; ring
  have hregM : IsRegularAddPencil M Mᵀ := by
    rw [isRegularAddPencil_iff, hdetM]; exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1))
  have hmultM : addPencilMult M Mᵀ ((-1 : ℂ) : OnePoint ℂ) = 2 := by
    rw [hregM.addPencilMult_coe, hdetM, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hdef :
      IsDeflatingBasis M Mᵀ V V (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine ⟨fun x y hxy ↦ ?_, by simp [M], by simp [M]⟩
    ext j; fin_cases j; simpa [V, Matrix.mulVec, dotProduct] using congr_fun hxy 0
  have hdet' : addPencilDet (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Polynomial.X - Polynomial.C (-1 : ℂ) := by
    rw [addPencilDet_def]; ext k; simp [Matrix.det_unique]; ring
  have hreg' :
      IsRegularAddPencil (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [isRegularAddPencil_iff, hdet']; exact Polynomial.X_sub_C_ne_zero (-1)
  have hnot_rec : ¬OnePoint.IsReciprocalFreeMultiset
      (addPencilSpectrum (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [hreg'.addPencilSpectrum_eq, hdet', Polynomial.roots_X_sub_C]
    simp only [Polynomial.natDegree_X_sub_C, Fintype.card_fin, Nat.sub_self,
      Multiset.replicate_zero, add_zero, Multiset.map_singleton,
      OnePoint.isReciprocalFreeMultiset_iff, Multiset.mem_singleton]
    push Not
    refine ⟨((-1 : ℂ) : OnePoint ℂ), rfl, ?_⟩
    rw [OnePoint.reciprocal_coe_of_ne_zero (by norm_num)]; norm_num
  have hnot_iso : ¬IsMatrixIsotropic M V := by
    rw [isMatrixIsotropic_iff]; intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [M, V, Matrix.mul_apply] at h00
  exact ⟨hregM, hmultM, hdef, hnot_rec, hnot_iso⟩

end Witnesses

end Matrix
