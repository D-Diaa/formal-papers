module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
public import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
public import PaperLib.RepresentationTheory.ClassicalGroups.DoublingMetaplecticSplitting
/-!
# Kudla's Canonical Metaplectic Splittings: Seesaw, Doubling, Witt Towers, and Global Coherence
Seesaw functoriality, doubling restriction, Witt-tower invariance, and global product coherence of
Kudla's metaplectic splittings for `(U(V), U(W))` over `QuadraticAlgebra F (Δ : F) 0` (Kudla 1994,
Thm. 3.1 & Cor. 4.4; Harris--Kudla--Sweet 1996, §1), synthesized with `MetaplecticCover`.
-/
@[expose] public section
namespace RepresentationTheory.ClassicalGroups.CoherentSplittingCompatibility
open BigOperators IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open RepresentationTheory.ClassicalGroups.DoublingMetaplecticSplitting
/-- Canonical multiplicative embedding `{±1} = ℤˣ →* ℂˣ` sending `1 ↦ 1` and `-1 ↦ -1`. -/
def signToComplex : ℤˣ →* ℂˣ := quadSignToComplex
@[scoped simp] theorem signToComplex_one : signToComplex 1 = 1 := map_one signToComplex
@[scoped simp] theorem signToComplex_neg_one : signToComplex (-1) = -1 := quadSignToComplex_neg_one
@[scoped simp] theorem signToComplex_sq (ε : ℤˣ) : signToComplex ε ^ 2 = 1 :=
  (Int.units_eq_one_or ε).elim (fun h => by simp [h]) (fun h => by
    rw [h, signToComplex_neg_one]
    exact Units.ext (by norm_num))
@[scoped simp] theorem signToComplex_pow_two_mul (ε : ℤˣ) (k : ℕ) : signToComplex ε ^ (2 * k) = 1 :=
    by rw [pow_mul, signToComplex_sq, one_pow]
private theorem units_int_mul_self (u : ℤˣ) : u * u = 1 := (Int.units_eq_one_or u).elim (fun h => by
    simp [h]) (fun h => by simp [h])
private theorem units_int_sq (u : ℤˣ) : u ^ 2 = 1 := (pow_two u).trans (units_int_mul_self u)
section
variable {F : Type*} [Field F] {Δ : Fˣ}
/-- The quadratic norm character `η_{E/F}(x) = (Δ, x)_F ∈ ℤˣ` attached to `E = F[√Δ]`. -/
noncomputable def quadNormChar (Δ x : Fˣ) : ℤˣ := TauCeti.hilbertSymbol Δ x
@[scoped simp] theorem quadNormChar_unit_norm (Δ : Fˣ) (α : (QuadraticAlgebra F (Δ : F) 0)ˣ) :
    quadNormChar Δ (TauCeti.quadraticNormHom (Δ : F) α) = 1 := by
  unfold quadNormChar
  rw [TauCeti.hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup]
  exact (TauCeti.mem_quadraticNormSubgroup_iff (Δ : F) _).mpr ⟨α, (TauCeti.quadraticNormHom_apply (Δ
    : F) α).symm⟩
@[scoped simp] theorem quadNormChar_sq (Δ x : Fˣ) : quadNormChar Δ (x ^ 2) = 1 := by
  simpa [quadNormChar] using TauCeti.hilbertSymbol_mul_sq_right Δ 1 x
theorem quadNormChar_pow_two_mul (Δ x : Fˣ) (m r : ℕ) : quadNormChar Δ x ^ (m + 2 * r) =
    quadNormChar Δ x ^ m := by rw [pow_add, pow_mul, units_int_sq, one_pow, mul_one]
end
/-- Canonical embedding `Fˣ →* (QuadraticAlgebra F (Δ : F) 0)ˣ` via `algebraMap`. -/
def baseUnitToQuad (F : Type*) [Field F] (Δ : Fˣ) : Fˣ →* (QuadraticAlgebra F (Δ : F) 0)ˣ :=
    Units.map (algebraMap F (QuadraticAlgebra F (Δ : F) 0)).toMonoidHom
/-- Traceless generator `δ = ⟨0, 1⟩ ∈ Eˣ` with `δ² = Δ` and `star δ = -δ`. -/
noncomputable def quadGenUnit (F : Type*) [Field F] (Δ : Fˣ) : (QuadraticAlgebra F (Δ : F) 0)ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, ((Δ⁻¹ : Fˣ) : F)⟩
  val_inv := QuadraticAlgebra.ext (by simp) (by simp)
  inv_val := QuadraticAlgebra.ext (by simp [mul_comm]) (by simp)
section
variable {F : Type*} [Field F] {Δ : Fˣ}
private theorem star_quadGenUnit_val (Δ : Fˣ) : star ((quadGenUnit F Δ : (QuadraticAlgebra F (Δ : F)
    0)ˣ) : (QuadraticAlgebra F (Δ : F) 0)) = -((quadGenUnit F Δ : (QuadraticAlgebra F (Δ : F) 0)ˣ) :
    (QuadraticAlgebra F (Δ : F) 0)) :=
  QuadraticAlgebra.ext (by simp [quadGenUnit]) (by simp [quadGenUnit])
private theorem star_quadGenUnit_pow (Δ : Fˣ) (k : ℕ) : star (((quadGenUnit F Δ : (QuadraticAlgebra
    F (Δ : F) 0)ˣ) : (QuadraticAlgebra F (Δ : F) 0)) ^ k) = (-1) ^ k * (((quadGenUnit F Δ :
    (QuadraticAlgebra F (Δ : F) 0)ˣ) : (QuadraticAlgebra F (Δ : F) 0)) ^ k) := by
  rw [star_pow, star_quadGenUnit_val, neg_eq_neg_one_mul, mul_pow]
end
/-- Multiplicative Galois conjugation automorphism on `(QuadraticAlgebra F (Δ : F) 0)ˣ`. -/
def quadUnitStarHom (F : Type*) [Field F] (Δ : Fˣ) : (QuadraticAlgebra F (Δ : F) 0)ˣ →*
    (QuadraticAlgebra F (Δ : F) 0)ˣ := Units.map (QuadraticAlgebra.starAlgEquiv (R := F) (a := (Δ :
    F)) (b := 0)).toRingHom.toMonoidHom
/-- Framed nondegenerate Hermitian space of rank `n` over `E = F[√Δ]`. -/
@[scoped ext] structure HermitianSpace (F : Type*) [Field F] (Δ : Fˣ) (n : ℕ) where
  /-- Diagonal Gram entries `a_0, …, a_{n-1} ∈ Fˣ` in an orthogonal `E`-basis. -/
  diag : Fin n → Fˣ
/-- Concrete rank-2 positive-definite Gaussian Hermitian space `⟨1, 2⟩` over `ℚ(i)/ℚ`. -/
def gaussianPositiveRankTwo : HermitianSpace ℚ (-1 : ℚˣ) 2 := ⟨![1, Units.mk0 2 (by norm_num)]⟩
/-- Concrete rank-2 negative-definite Gaussian Hermitian space `⟨-1, -2⟩` over `ℚ(i)/ℚ`. -/
def gaussianNegativeRankTwo : HermitianSpace ℚ (-1 : ℚˣ) 2 := ⟨![-1, Units.mk0 (-2) (by norm_num)]⟩
/-- Concrete rank-4 Hermitian space `⟨1, 1, 1, -1⟩` over `ℂ/ℝ` with `(d(V), d(V))_ℝ = -1`. -/
noncomputable def realObstructionRankFour : HermitianSpace ℝ (-1 : ℝˣ) 4 := ⟨![1, 1, 1, -1]⟩
section
variable {F : Type*} [Field F] {Δ : Fˣ}
/-- Diagonal Gram matrix `Φ_V ∈ M_n(E)` of a `HermitianSpace`. -/
def gramMatrix {n : ℕ} (V : HermitianSpace F Δ n) : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ :
    F) 0) := Matrix.diagonal fun i => algebraMap F (QuadraticAlgebra F (Δ : F) 0) (V.diag i : F)
/-- Plain Gram determinant `d(V) = ∏ i, a_i ∈ Fˣ` of `V`. -/
def gramDiscr {n : ℕ} (V : HermitianSpace F Δ n) : Fˣ := ∏ i : Fin n, V.diag i
/-- Hilbert-symbol Hasse invariant `ε(V) = ∏_{i < j} (a_i, a_j)_F ∈ ℤˣ` of `V`. -/
noncomputable def hasseInvariant {n : ℕ} (V : HermitianSpace F Δ n) : ℤˣ := ∏ ij ∈
    Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2), TauCeti.hilbertSymbol (V.diag ij.1)
    (V.diag ij.2)
@[scoped simp] theorem gramMatrix_conjTranspose {n : ℕ} (V : HermitianSpace F Δ n) : (gramMatrix
    V).conjTranspose = gramMatrix V := by
  refine Matrix.ext fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [gramMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · simp [gramMatrix, hij, Ne.symm hij]
@[scoped simp] theorem det_gramMatrix {n : ℕ} (V : HermitianSpace F Δ n) : (gramMatrix V).det =
    algebraMap F (QuadraticAlgebra F (Δ : F) 0) (gramDiscr V : F) := by simp [gramMatrix, gramDiscr,
    Matrix.det_diagonal, map_prod]
theorem gramDiscr_groundSpaces : gramDiscr gaussianPositiveRankTwo = Units.mk0 2 (by norm_num) ∧
    gramDiscr gaussianNegativeRankTwo = Units.mk0 2 (by norm_num) ∧ gramDiscr
    realObstructionRankFour = -1 := ⟨Units.ext (by simp [gramDiscr, gaussianPositiveRankTwo,
    Fin.prod_univ_two]), Units.ext (by norm_num [gramDiscr, gaussianNegativeRankTwo,
    Fin.prod_univ_two]), Units.ext (by simp [gramDiscr, realObstructionRankFour,
    Fin.prod_univ_four])⟩
/-- Orthogonal direct sum `V₁ ⊕ V₂` of rank `n₁ + n₂`. -/
def orthSum {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ : HermitianSpace F Δ n₂) : HermitianSpace F
    Δ (n₁ + n₂) := ⟨Fin.append V₁.diag V₂.diag⟩
/-- Block-diagonal `(n₁ + n₂) × (n₁ + n₂)` matrix formed from `A` and `B` along `finSumFinEquiv`. -/
def blockDiagMat {R : Type*} [Zero R] {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin
    n₂) (Fin n₂) R) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R := Matrix.reindex finSumFinEquiv
    finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
/-- Disjoint union of active Cayley coordinate supports in `Fin (n₁ + n₂)`. -/
def blockSupport {n₁ n₂ : ℕ} (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) : Finset (Fin (n₁ + n₂))
    := (S₁.disjSum S₂).map finSumFinEquiv.toEmbedding
private theorem card_blockSupport {n₁ n₂ : ℕ} (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) :
    (blockSupport S₁ S₂).card = S₁.card + S₂.card := by simp [blockSupport]
private theorem castAdd_ne_natAdd {n₁ n₂ : ℕ} (a : Fin n₁) (b : Fin n₂) : Fin.castAdd n₂ a ≠
    Fin.natAdd n₁ b := fun h => by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega
private theorem finSum_matrix_ext {R : Type*} {n₁ n₂ : ℕ} {M N : Matrix (Fin (n₁ + n₂)) (Fin (n₁ +
    n₂)) R} (hll : ∀ a b, M (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) = N
    (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) (hlr : ∀ a b, M (finSumFinEquiv
    (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) = N (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv
    (Sum.inr b))) (hrl : ∀ a b, M (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b)) = N
    (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b))) (hrr : ∀ a b, M (finSumFinEquiv
    (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) = N (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv
    (Sum.inr b))) : M = N := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i
  · obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
    · exact hll a b
    · exact hlr a b
  · obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
    · exact hrl a b
    · exact hrr a b
@[scoped simp] theorem blockDiagMat_one {R : Type*} [Semiring R] {n₁ n₂ : ℕ} : blockDiagMat (1 :
    Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  unfold blockDiagMat
  rw [Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv finSumFinEquiv.symm
@[scoped simp] theorem blockDiagMat_mul {R : Type*} [Semiring R] {n₁ n₂ : ℕ} (A₁ A₂ : Matrix (Fin
    n₁) (Fin n₁) R) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) R) : blockDiagMat (A₁ * A₂) (B₁ * B₂) =
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ := by
  unfold blockDiagMat
  have hfb : Matrix.fromBlocks (A₁ * A₂) (0 : Matrix (Fin n₁) (Fin n₂) R) (0 : Matrix (Fin n₂) (Fin
      n₁) R) (B₁ * B₂) = Matrix.fromBlocks A₁ 0 0 B₁ * Matrix.fromBlocks A₂ 0 0 B₂ := by
    simp [Matrix.fromBlocks_multiply]
  rw [hfb, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm
    finSumFinEquiv.symm).symm
private theorem blockDiagMat_sub {R : Type*} [Ring R] {n₁ n₂ : ℕ} (A₁ A₂ : Matrix (Fin n₁) (Fin n₁)
    R)
    (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) R) : blockDiagMat (A₁ - A₂) (B₁ - B₂) = blockDiagMat A₁ B₁ -
    blockDiagMat A₂ B₂ :=
  finSum_matrix_ext (fun a b => by simp [blockDiagMat]) (fun a b => by simp [blockDiagMat])
    (fun a b => by simp [blockDiagMat]) (fun a b => by simp [blockDiagMat])
private theorem blockDiagMat_conjTranspose {R : Type*} [Semiring R] [StarAddMonoid R] {n₁ n₂ : ℕ}
    (A :
    Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) : (blockDiagMat A B).conjTranspose
    = blockDiagMat A.conjTranspose B.conjTranspose :=
  finSum_matrix_ext (fun a b => by simp [blockDiagMat]) (fun a b => by simp [blockDiagMat])
    (fun a b => by simp [blockDiagMat]) (fun a b => by simp [blockDiagMat])
private theorem det_blockDiagMat {R : Type*} [CommRing R] {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁)
    R) (B : Matrix (Fin n₂) (Fin n₂) R) : (blockDiagMat A B).det = A.det * B.det := by
  rw [blockDiagMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
@[scoped simp] theorem gramMatrix_orthSum {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ :
    HermitianSpace F Δ n₂) : gramMatrix (orthSum V₁ V₂) = blockDiagMat (gramMatrix V₁) (gramMatrix
    V₂) := by
  refine finSum_matrix_ext (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) (fun a b => ?_)
  · rcases eq_or_ne a b with rfl | hab
    · simp [gramMatrix, orthSum, blockDiagMat, finSumFinEquiv_apply_left, Fin.append_left]
    · simp [gramMatrix, blockDiagMat, finSumFinEquiv_apply_left, hab]
  · simp [gramMatrix, blockDiagMat, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      castAdd_ne_natAdd]
  · simp [gramMatrix, blockDiagMat, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      (castAdd_ne_natAdd _ _).symm]
  · rcases eq_or_ne a b with rfl | hab
    · simp [gramMatrix, orthSum, blockDiagMat, finSumFinEquiv_apply_right, Fin.append_right]
    · have hne : Fin.natAdd n₁ a ≠ Fin.natAdd n₁ b := fun h =>
        hab (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val h))
      simp [gramMatrix, blockDiagMat, finSumFinEquiv_apply_right, hab, hne]
@[scoped simp] theorem gramDiscr_orthSum {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ :
    HermitianSpace F Δ n₂) : gramDiscr (orthSum V₁ V₂) = gramDiscr V₁ * gramDiscr V₂ := by
  unfold gramDiscr orthSum
  rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]
/-- Predicate that `g ∈ M_n(E)` preserves `gramMatrix V`: `gᴴ Φ_V g = Φ_V`. -/
def IsUnitaryMatrix {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra
    F (Δ : F) 0)) : Prop := g.conjTranspose * gramMatrix V * g = gramMatrix V
/-- Predicate that `g ∈ M_n(E)` lies in `U(V)` and `g - I_n` vanishes outside `S × S`. -/
def IsSupportedUnitary {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) : Prop := IsUnitaryMatrix V g ∧ (∀ i j :
    Fin n, i ∉ S → g i j = (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) i j) ∧ (∀ i j
    : Fin n, j ∉ S → g i j = (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) i j)
/-- Full matrix unitary subgroup `U(V) ≤ GL_n(E)` preserving `gramMatrix V`. -/
def unitarySubgroup {n : ℕ} (V : HermitianSpace F Δ n) : Subgroup (Matrix.GeneralLinearGroup (Fin n)
    (QuadraticAlgebra F (Δ : F) 0)) :=
  ⟨⟨⟨{ g | IsUnitaryMatrix V g.val }, fun {g₁ g₂} hg₁ hg₂ => by
      change (g₁.val * g₂.val).conjTranspose * gramMatrix V * (g₁.val * g₂.val) = gramMatrix V
      have hassoc : (g₁.val * g₂.val).conjTranspose * gramMatrix V * (g₁.val * g₂.val) =
          g₂.val.conjTranspose * (g₁.val.conjTranspose * gramMatrix V * g₁.val) * g₂.val := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc, hg₁, hg₂]⟩,
    by simp [IsUnitaryMatrix]⟩,
    fun {g} hg => by
      change (g⁻¹).val.conjTranspose * gramMatrix V * (g⁻¹).val = gramMatrix V
      have hmul1 : g.val * (g⁻¹).val = 1 := Units.mul_inv g
      have hct : (g⁻¹).val.conjTranspose * g.val.conjTranspose = 1 := by
        rw [← Matrix.conjTranspose_mul, hmul1, Matrix.conjTranspose_one]
      have hg_eq : g.val.conjTranspose * gramMatrix V * g.val = gramMatrix V := hg
      calc
        _ = (g⁻¹).val.conjTranspose * (g.val.conjTranspose * gramMatrix V * g.val) * (g⁻¹).val :=
          congrArg (fun M => (g⁻¹).val.conjTranspose * M * (g⁻¹).val) hg_eq.symm
        _ = ((g⁻¹).val.conjTranspose * g.val.conjTranspose) * gramMatrix V *
              (g.val * (g⁻¹).val) := by simp [Matrix.mul_assoc]
        _ = gramMatrix V := by rw [hct, hmul1, Matrix.one_mul, Matrix.mul_one]⟩
theorem norm_det_one_of_unitary {n : ℕ} (V : HermitianSpace F Δ n) {g : Matrix (Fin n)
    (Fin n) (QuadraticAlgebra F (Δ : F) 0)} (hg : IsUnitaryMatrix V g) : QuadraticAlgebra.norm g.det
    = 1 := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_gramMatrix] at hdet
  have hprod : g.det * star g.det * algebraMap F _ (gramDiscr V : F) = 1 * algebraMap F _ (gramDiscr
      V : F) := by
    calc
      _ = star g.det * algebraMap F _ (gramDiscr V : F) * g.det := by ring
      _ = 1 * algebraMap F _ (gramDiscr V : F) := by rw [hdet, one_mul]
  have hmul1 : g.det * star g.det = 1 := ((gramDiscr V).isUnit.map _).mul_right_cancel hprod
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_one (algebraMap F _)] at hmul1
  exact (QuadraticAlgebra.algebraMap_inj (R := F) (a := (Δ : F)) (b := 0)).mp hmul1
/-- Unit determinant `det_E(g) ∈ Eˣ` of any matrix satisfying `IsUnitaryMatrix V g`. -/
noncomputable def unitaryDetUnit {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F (Δ : F) 0)) (hg : IsUnitaryMatrix V g) : (QuadraticAlgebra F (Δ : F) 0)ˣ :=
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr ((norm_det_one_of_unitary V hg).symm ▸
    isUnit_one)).unit
/-- Coordinate unitary reflection flipping basis vector `k : Fin n` to `-e_k`. -/
def coordReflection (Δ : Fˣ) {n : ℕ} (k : Fin n) : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ :
    F) 0) := Matrix.diagonal fun i => if i = k then -1 else 1
theorem isSuppUnitary_coordRefl {n : ℕ} (V : HermitianSpace F Δ n) (k : Fin n) :
    IsSupportedUnitary V (coordReflection Δ k) {k} := by
  refine ⟨?_, fun i j hi => ?_, fun i j hj => ?_⟩
  · unfold IsUnitaryMatrix coordReflection gramMatrix
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · by_cases hik : i = k
      · simp [hik]
      · simp [hik]
    · simp [hij]
  · rcases eq_or_ne i j with rfl | hij
    · simp [coordReflection, Finset.notMem_singleton.mp hi]
    · simp [coordReflection, hij, Matrix.one_apply_ne hij]
  · rcases eq_or_ne i j with rfl | hij
    · simp [coordReflection, Finset.notMem_singleton.mp hj]
    · simp [coordReflection, hij, Matrix.one_apply_ne hij]
theorem isUnitary_gaussPos2_refl0 : IsUnitaryMatrix gaussianPositiveRankTwo
    (coordReflection (-1 : ℚˣ) 0) := (isSuppUnitary_coordRefl gaussianPositiveRankTwo
    0).1
theorem isUnitary_real4_refl0 : IsUnitaryMatrix realObstructionRankFour
    (coordReflection (-1 : ℝˣ) 0) := (isSuppUnitary_coordRefl realObstructionRankFour
    0).1
theorem isSupp_gaussNeg2_refl0 : IsSupportedUnitary gaussianNegativeRankTwo
    (coordReflection (-1 : ℚˣ) 0) {0} := isSuppUnitary_coordRefl gaussianNegativeRankTwo
    0
theorem isSupp_gaussPos2_refl1 : IsSupportedUnitary gaussianPositiveRankTwo
    (coordReflection (-1 : ℚˣ) 1) {1} := isSuppUnitary_coordRefl gaussianPositiveRankTwo
    1
/-- Canonical block-diagonal unitary embedding `U(V₁) × U(V₂) →* U(V₁ ⊕ V₂)`. -/
def blockUnitaryHom {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ : HermitianSpace F Δ n₂) :
    unitarySubgroup V₁ × unitarySubgroup V₂ →* unitarySubgroup (orthSum V₁ V₂) where
  toFun p := ⟨{
      val := blockDiagMat p.1.1.val p.2.1.val
      inv := blockDiagMat (p.1.1⁻¹).val (p.2.1⁻¹).val
      val_inv := by rw [← blockDiagMat_mul, Units.mul_inv, Units.mul_inv, blockDiagMat_one]
      inv_val := by rw [← blockDiagMat_mul, Units.inv_mul, Units.inv_mul, blockDiagMat_one] }, by
    change IsUnitaryMatrix (orthSum V₁ V₂) (blockDiagMat p.1.1.val p.2.1.val)
    unfold IsUnitaryMatrix
    have hp1 : p.1.1.val.conjTranspose * gramMatrix V₁ * p.1.1.val = gramMatrix V₁ := p.1.2
    have hp2 : p.2.1.val.conjTranspose * gramMatrix V₂ * p.2.1.val = gramMatrix V₂ := p.2.2
    rw [gramMatrix_orthSum, blockDiagMat_conjTranspose, ← blockDiagMat_mul, ← blockDiagMat_mul, hp1,
      hp2]⟩
  map_one' := Subtype.ext (Units.ext blockDiagMat_one)
  map_mul' p q := Subtype.ext (Units.ext (blockDiagMat_mul p.1.1.val q.1.1.val p.2.1.val q.2.1.val))
theorem blockUnitaryHom_injective {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ : HermitianSpace F Δ
    n₂) : Function.Injective (blockUnitaryHom V₁ V₂) := by
  intro p q hpq
  have hmat : blockDiagMat p.1.1.val p.2.1.val = blockDiagMat q.1.1.val q.2.1.val :=
    congrArg (fun u => u.1.val) hpq
  refine Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))) (Subtype.ext (Units.ext
    (Matrix.ext fun i j => ?_)))
  · simpa [blockDiagMat] using
      congrFun (congrFun hmat (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  · simpa [blockDiagMat] using
      congrFun (congrFun hmat (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
@[scoped simp] theorem det_blockUnitaryHom {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ :
    HermitianSpace F Δ n₂) (g₁ : unitarySubgroup V₁) (g₂ : unitarySubgroup V₂) : (blockUnitaryHom V₁
    V₂ (g₁, g₂)).1.val.det = g₁.1.val.det * g₂.1.val.det := det_blockDiagMat g₁.1.val g₂.1.val
end
/-- Predicate that `TauCeti.hilbertSymbol` on `Fˣ` is bimultiplicative. -/
def IsBimultiplicativeHilbert (F : Type*) [Field F] : Prop := (∀ x y z : Fˣ, TauCeti.hilbertSymbol
    (x * y) z = TauCeti.hilbertSymbol x z * TauCeti.hilbertSymbol y z) ∧ (∀ x y z : Fˣ,
    TauCeti.hilbertSymbol x (y * z) = TauCeti.hilbertSymbol x y * TauCeti.hilbertSymbol x z)
theorem isBimultHilbert_real : IsBimultiplicativeHilbert ℝ :=
    ⟨TauCeti.hilbertSymbol_real_mul_left, TauCeti.hilbertSymbol_real_mul_right⟩
theorem isBimultHilbert_complex : IsBimultiplicativeHilbert ℂ := by
  have h1 (a b : ℂˣ) : TauCeti.hilbertSymbol a b = 1 := by
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (b : ℂ)
    let u : ℂˣ := Units.mk0 w fun h0 => b.ne_zero (by rw [hw, h0, mul_zero])
    have hb : b = 1 * u ^ 2 := Units.ext (by simp [u, pow_two, hw])
    rw [hb, TauCeti.hilbertSymbol_mul_sq_right, TauCeti.hilbertSymbol_one_right]
  exact ⟨fun x y z => by simp [h1], fun x y z => by simp [h1]⟩
theorem isBimultHilbert_adicCompl {K : Type*} [Field K] [NumberField K] (v :
    HeightOneSpectrum (𝓞 K)) : IsBimultiplicativeHilbert (v.adicCompletion K) := by
  refine ⟨TauCeti.hilbertSymbol_mul_left_adicCompletion v, fun x y z => ?_⟩
  let htwo : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [TauCeti.hilbertSymbol_comm x (y * z), TauCeti.hilbertSymbol_mul_left_adicCompletion v y z x,
    TauCeti.hilbertSymbol_comm y x, TauCeti.hilbertSymbol_comm z x]
section
variable {F : Type*} [Field F] {Δ : Fˣ}
private theorem hilbertSymbol_pow_left (hF : IsBimultiplicativeHilbert F) (a b : Fˣ) (m : ℕ) :
    TauCeti.hilbertSymbol (a ^ m) b = TauCeti.hilbertSymbol a b ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    apply mul_left_cancel (a := TauCeti.hilbertSymbol 1 b)
    rw [← hF.1 1 1 b, one_mul, mul_one]
  | succ r ih => rw [pow_succ, pow_succ, hF.1, ih]
private theorem hilbertSymbol_prod_left (hF : IsBimultiplicativeHilbert F) {ι : Type*} (s : Finset
    ι)
    (f : ι → Fˣ) (z : Fˣ) : TauCeti.hilbertSymbol (∏ i ∈ s, f i) z = ∏ i ∈ s, TauCeti.hilbertSymbol
    (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hilbertSymbol_pow_left hF z z 0
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hF.1, ih]
private theorem hilbertSymbol_prod_right (hF : IsBimultiplicativeHilbert F) {ι : Type*} (x : Fˣ) (s
    :
    Finset ι) (g : ι → Fˣ) : TauCeti.hilbertSymbol x (∏ j ∈ s, g j) = ∏ j ∈ s, TauCeti.hilbertSymbol
    x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.prod_insert hb, hF.2, ih]
/-- **Hasse Additivity-with-Quadratic-Defect Law**: `ε(V₁ ⊕ V₂) = ε(V₁) ε(V₂) (d(V₁), d(V₂))_F`. -/
theorem hasseInvariant_orthSum (hF : IsBimultiplicativeHilbert F) {n₁ n₂ : ℕ} (V₁ : HermitianSpace F
    Δ n₁) (V₂ : HermitianSpace F Δ n₂) : hasseInvariant (orthSum V₁ V₂) = hasseInvariant V₁ *
    hasseInvariant V₂ * TauCeti.hilbertSymbol (gramDiscr V₁) (gramDiscr V₂) := by
  let cell : Fin n₁ ⊕ Fin n₂ → Fin n₁ ⊕ Fin n₂ → ℤˣ := fun p q => if finSumFinEquiv (m := n₁) (n :=
    n₂) p < finSumFinEquiv (m := n₁) (n := n₂) q then TauCeti.hilbertSymbol ((orthSum V₁ V₂).diag
    (finSumFinEquiv p)) ((orthSum V₁ V₂).diag (finSumFinEquiv q)) else 1
  have hsum : hasseInvariant (orthSum V₁ V₂) = ∏ pq : (Fin n₁ ⊕ Fin n₂) × (Fin n₁ ⊕ Fin n₂), cell
      pq.1 pq.2 := by
    unfold hasseInvariant
    rw [Finset.prod_filter, ← (Equiv.prodCongr finSumFinEquiv finSumFinEquiv).prod_comp]
    rfl
  rw [hsum, Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp_rw [Fintype.prod_sum_type]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h_ll : (∏ i, ∏ i', cell (Sum.inl i) (Sum.inl i')) = hasseInvariant V₁ := by
    unfold hasseInvariant
    let f₁ : Fin n₁ × Fin n₁ → ℤˣ := fun ij => cell (Sum.inl ij.1) (Sum.inl ij.2)
    rw [← Fintype.prod_prod_type (f := f₁), Finset.prod_filter]
    refine Finset.prod_congr rfl fun ij _ => ?_
    have hlt_eq : (Fin.castAdd n₂ ij.1 < Fin.castAdd n₂ ij.2) ↔ ij.1 < ij.2 := by
      simp only [Fin.lt_def, Fin.val_castAdd]
    simp [f₁, cell, orthSum, finSumFinEquiv_apply_left, Fin.append_left, hlt_eq]
  have h_rr : (∏ j, ∏ j', cell (Sum.inr j) (Sum.inr j')) = hasseInvariant V₂ := by
    unfold hasseInvariant
    let f₂ : Fin n₂ × Fin n₂ → ℤˣ := fun ij => cell (Sum.inr ij.1) (Sum.inr ij.2)
    rw [← Fintype.prod_prod_type (f := f₂), Finset.prod_filter]
    exact Finset.prod_congr rfl fun ij _ => by
      simp [f₂, cell, orthSum, finSumFinEquiv_apply_right, Fin.append_right]
  have h_rl : (∏ j, ∏ i, cell (Sum.inr j) (Sum.inl i)) = 1 :=
    Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun i _ => by
      have hnot : ¬ (Fin.natAdd n₁ j < Fin.castAdd n₂ i) := by
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
        omega
      simp [cell, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, hnot]
  have h_lr : (∏ i, ∏ j, cell (Sum.inl i) (Sum.inr j)) = TauCeti.hilbertSymbol (gramDiscr V₁)
      (gramDiscr V₂) := by
    have hcell (i : Fin n₁) (j : Fin n₂) : cell (Sum.inl i) (Sum.inr j) = TauCeti.hilbertSymbol
        (V₁.diag i) (V₂.diag j) := by
      have hlt : Fin.castAdd n₂ i < Fin.natAdd n₁ j := by
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      simp [cell, orthSum, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hlt,
        Fin.append_left, Fin.append_right]
    simp_rw [hcell, gramDiscr, hilbertSymbol_prod_left hF, hilbertSymbol_prod_right hF]
  rw [h_ll, h_rr, h_rl, h_lr, one_mul]
  ac_rfl
end
/-- Pair of multiplicative characters `(charForSource, charForTarget)` of `Eˣ`. -/
@[scoped ext] structure SplittingCharPair (F : Type*) [Field F] (Δ : Fˣ) where
  /-- Splitting character `χ_V : Eˣ →* ℂˣ` used to split `U(V)`. -/
  charForSource : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)
  /-- Splitting character `χ_W : Eˣ →* ℂˣ` used to split `U(W)`. -/
  charForTarget : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)
/-- Non-trivial Galois-ratio character `u ↦ φ(u) / φ(star u)` on `(ℚ(i))ˣ`. -/
noncomputable def gaussianRatioChar : ((QuadraticAlgebra ℚ ((-1 : ℚˣ) : ℚ) 0)ˣ →* ℂˣ) :=
  Units.map (QuadraticAlgebra.lift (a := (-1 : ℚ)) (b := (0 : ℚ))
      ⟨Complex.I, by simp⟩).toRingHom.toMonoidHom *
    ((Units.map (QuadraticAlgebra.lift (a := (-1 : ℚ)) (b := (0 : ℚ))
      ⟨Complex.I, by simp⟩).toRingHom.toMonoidHom).comp (quadUnitStarHom ℚ (-1 : ℚˣ)))⁻¹
/-- Ground producer 1 for `SplittingCharPair`: non-trivial Galois-ratio character pair on `ℚ(i)`. -/
noncomputable def gaussianRatioCharPair : SplittingCharPair ℚ (-1 : ℚˣ) := ⟨gaussianRatioChar,
    gaussianRatioChar ^ 2⟩
/-- Non-trivial Galois-ratio character `u ↦ φ(u) / φ(star u)` on `ℂˣ`. -/
noncomputable def archimedeanRatioChar : ((QuadraticAlgebra ℝ ((-1 : ℝˣ) : ℝ) 0)ˣ →* ℂˣ) :=
  Units.map (QuadraticAlgebra.lift (a := (-1 : ℝ)) (b := (0 : ℝ))
      ⟨Complex.I, by simp⟩).toRingHom.toMonoidHom *
    ((Units.map (QuadraticAlgebra.lift (a := (-1 : ℝ)) (b := (0 : ℝ))
      ⟨Complex.I, by simp⟩).toRingHom.toMonoidHom).comp (quadUnitStarHom ℝ (-1 : ℝˣ)))⁻¹
/-- Ground producer 2 for `SplittingCharPair`: squared/linear Galois-ratio pair over `ℂ/ℝ`. -/
noncomputable def archSquaredCharPair : SplittingCharPair ℝ (-1 : ℝˣ) :=
    ⟨archimedeanRatioChar ^ 2, archimedeanRatioChar⟩
private theorem ratio_apply_quadGen {K : Type*} [Field K]
    (φ : (QuadraticAlgebra K ((-1 : Kˣ) : K) 0)ˣ →* ℂˣ)
    (hneg : φ (-quadGenUnit K (-1 : Kˣ)) = -φ (quadGenUnit K (-1 : Kˣ))) :
    (φ * (φ.comp (quadUnitStarHom K (-1 : Kˣ)))⁻¹) (quadGenUnit K (-1 : Kˣ)) = -1 := by
  have hst : quadUnitStarHom K (-1 : Kˣ) (quadGenUnit K (-1 : Kˣ)) = -quadGenUnit K (-1 : Kˣ) :=
    Units.ext (star_quadGenUnit_val (-1 : Kˣ))
  apply mul_right_cancel (b := -φ (quadGenUnit K (-1 : Kˣ)))
  change φ (quadGenUnit K (-1 : Kˣ)) * (φ (quadUnitStarHom K (-1 : Kˣ) (quadGenUnit K (-1 : Kˣ))))⁻¹
    * (-φ (quadGenUnit K (-1 : Kˣ))) = (-1 : ℂˣ) * (-φ (quadGenUnit K (-1 : Kˣ)))
  rw [hst, hneg, inv_mul_cancel_right]
  exact Units.ext (by simp)
private theorem star_baseUnit {K : Type*} [Field K] (Δ : Kˣ) (t : Kˣ) :
    quadUnitStarHom K Δ (baseUnitToQuad K Δ t) = baseUnitToQuad K Δ t :=
  Units.ext (QuadraticAlgebra.ext (by simp [quadUnitStarHom, baseUnitToQuad])
    (by simp [quadUnitStarHom, baseUnitToQuad]))
section
variable {F : Type*} [Field F] {Δ : Fˣ}
/-- Kudla's parity admissibility predicate `χ|_{Fˣ} = η_{E/F}^m` (HKS 1996, Eq. (1.2.1)). -/
def IsAdmissibleSplittingChar (Δ : Fˣ) (m : ℕ) (χ : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)) : Prop
    := ∀ t : Fˣ, χ (baseUnitToQuad F Δ t) = signToComplex (quadNormChar Δ t ^ m)
theorem isAdmSplit_groundPairs : gaussianRatioCharPair.charForSource (quadGenUnit ℚ
    (-1 : ℚˣ)) = -1 ∧ archSquaredCharPair.charForTarget (quadGenUnit ℝ (-1 : ℝˣ)) = -1 ∧
    IsAdmissibleSplittingChar (-1 : ℚˣ) 2 gaussianRatioCharPair.charForSource ∧
    IsAdmissibleSplittingChar (-1 : ℚˣ) 2 gaussianRatioCharPair.charForTarget :=
  ⟨ratio_apply_quadGen _ (Units.ext (by simp)), ratio_apply_quadGen _ (Units.ext (by simp)),
   fun t => by simp [gaussianRatioCharPair, gaussianRatioChar, star_baseUnit (-1 : ℚˣ) t],
   fun t => by simp [gaussianRatioCharPair, gaussianRatioChar, star_baseUnit (-1 : ℚˣ) t]⟩
theorem isAdmSplitChar_gaussRatio : IsAdmissibleSplittingChar (-1 : ℚˣ) 2
    gaussianRatioChar := isAdmSplit_groundPairs.2.2.1
theorem isAdmSplitChar_archSq :
    archimedeanRatioChar (quadGenUnit ℝ (-1 : ℝˣ)) = -1 ∧
      IsAdmissibleSplittingChar (-1 : ℝˣ) 4 archSquaredCharPair.charForSource :=
  ⟨isAdmSplit_groundPairs.2.1, fun t => by
    have h4 : quadNormChar (-1 : ℝˣ) t ^ 4 = 1 := by
      simpa using quadNormChar_pow_two_mul (-1 : ℝˣ) t 0 2
    simp [archSquaredCharPair, archimedeanRatioChar, star_baseUnit (-1 : ℝˣ) t, h4]⟩
theorem apply_star_eq_inv_of_adm {m : ℕ} {χ : ((QuadraticAlgebra F (Δ : F) 0)ˣ
    →* ℂˣ)} (hχ : IsAdmissibleSplittingChar Δ m χ) (α : (QuadraticAlgebra F (Δ : F) 0)ˣ) : χ
    (quadUnitStarHom F Δ α) = (χ α)⁻¹ := by
  have hnorm : α * quadUnitStarHom F Δ α = baseUnitToQuad F Δ (TauCeti.quadraticNormHom (Δ : F) α)
      :=
    Units.ext (by simp [quadUnitStarHom, baseUnitToQuad, TauCeti.quadraticNormHom_apply,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star])
  apply mul_left_cancel (a := χ α)
  rw [← map_mul, hnorm, hχ, quadNormChar_unit_norm, one_pow, signToComplex_one, mul_inv_cancel]
/-- Restricted Cayley sesquilinear matrix `(Φ_V (g - I_n))|_{S × S}` on `S : Finset (Fin n)`. -/
def cayleySubmatrix {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra
    F (Δ : F) 0)) (S : Finset (Fin n)) : Matrix S S (QuadraticAlgebra F (Δ : F) 0) := (gramMatrix V
    * (g - 1)).submatrix Subtype.val Subtype.val
/-- Restricted Cayley minor determinant `det_E((Φ_V (g - I_n))|_{S × S}) ∈ E`. -/
def cayleyMinorDet {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra
    F (Δ : F) 0)) (S : Finset (Fin n)) : (QuadraticAlgebra F (Δ : F) 0) := (cayleySubmatrix V g
    S).det
private theorem cayleyMinorDet_empty {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F (Δ : F) 0)) : cayleyMinorDet V g ∅ = 1 := by simp [cayleyMinorDet,
    cayleySubmatrix]
theorem isUnit_minorDet_coordRefl (h2 : (2 : F) ≠ 0) {n : ℕ} (V : HermitianSpace F Δ n)
    (k : Fin n) : IsUnit (cayleyMinorDet V (coordReflection Δ k) {k}) := by
  unfold cayleyMinorDet cayleySubmatrix
  rw [Matrix.det_unique]
  dsimp only [Matrix.submatrix_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp only [default, gramMatrix, Matrix.diagonal_apply_eq, coordReflection, Matrix.sub_apply,
      Matrix.one_apply_eq, ite_true]
    have hneg2 : (-1 - 1 : (QuadraticAlgebra F (Δ : F) 0)) = algebraMap F _ (-2 : F) :=
      QuadraticAlgebra.ext (by
        simp [QuadraticAlgebra.re_one]
        ring) (by simp [QuadraticAlgebra.im_one])
    rw [hneg2, ← map_mul]
    exact ((V.diag k).isUnit.mul (IsUnit.mk0 (-2 : F) (neg_ne_zero.mpr h2))).map _
  · intro j _ hjk
    simp [default, gramMatrix, Matrix.diagonal_apply_ne _ hjk.symm]
  · exact fun hk => False.elim (hk (Finset.mem_univ k))
theorem cayleyMinorDet_blockDiag {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ : HermitianSpace F
    Δ n₂) (g₁ : Matrix (Fin n₁) (Fin n₁) (QuadraticAlgebra F (Δ : F) 0)) (g₂ : Matrix (Fin n₂) (Fin
    n₂) (QuadraticAlgebra F (Δ : F) 0)) (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) :
    cayleyMinorDet (orthSum V₁ V₂) (blockDiagMat g₁ g₂) (blockSupport S₁ S₂) = cayleyMinorDet V₁ g₁
    S₁ * cayleyMinorDet V₂ g₂ S₂ := by
  let fTo : S₁ ⊕ S₂ → blockSupport S₁ S₂ := fun x => match x with
    | Sum.inl a => ⟨finSumFinEquiv (Sum.inl a.1), by simp [blockSupport, a.2]⟩
    | Sum.inr b => ⟨finSumFinEquiv (Sum.inr b.1), by simp [blockSupport, b.2]⟩
  have hf_bij : Function.Bijective fTo := ⟨fun x₁ x₂ hx => by
    have hval := congrArg Subtype.val hx
    cases x₁ with
    | inl a₁ => cases x₂ with
      | inl a₂ =>
        exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (finSumFinEquiv.injective hval)))
      | inr b₂ => exact False.elim (Sum.inl_ne_inr (finSumFinEquiv.injective hval))
    | inr b₁ => cases x₂ with
      | inl a₂ => exact False.elim (Sum.inr_ne_inl (finSumFinEquiv.injective hval))
      | inr b₂ =>
        exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective (finSumFinEquiv.injective hval))),
    fun y => by
      rcases Finset.mem_map.mp y.2 with ⟨z, hz, hzy⟩
      rcases Finset.mem_disjSum.mp hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨Sum.inl ⟨a, ha⟩, Subtype.ext hzy⟩
      · exact ⟨Sum.inr ⟨b, hb⟩, Subtype.ext hzy⟩⟩
  let eSum : S₁ ⊕ S₂ ≃ blockSupport S₁ S₂ := Equiv.ofBijective fTo hf_bij
  unfold cayleyMinorDet
  rw [← Matrix.det_reindex_self eSum.symm]
  have hprod : gramMatrix (orthSum V₁ V₂) * (blockDiagMat g₁ g₂ - 1) = blockDiagMat (gramMatrix V₁ *
      (g₁ - 1)) (gramMatrix V₂ * (g₂ - 1)) := by
    rw [gramMatrix_orthSum, ← blockDiagMat_one, ← blockDiagMat_sub, ← blockDiagMat_mul]
  have hfb : Matrix.reindex eSum.symm eSum.symm (cayleySubmatrix (orthSum V₁ V₂) (blockDiagMat g₁
      g₂) (blockSupport S₁ S₂)) = Matrix.fromBlocks (cayleySubmatrix V₁ g₁ S₁) 0 0 (cayleySubmatrix
      V₂ g₂ S₂) := by
    refine Matrix.ext fun x y => ?_
    change (gramMatrix (orthSum V₁ V₂) * (blockDiagMat g₁ g₂ - 1)) (fTo x).1 (fTo y).1 = _
    rw [hprod]
    cases x with
    | inl a => cases y with
      | inl a' => simp [fTo, blockDiagMat, cayleySubmatrix]
      | inr b' => simp [fTo, blockDiagMat]
    | inr b => cases y with
      | inl a' => simp [fTo, blockDiagMat]
      | inr b' => simp [fTo, blockDiagMat, cayleySubmatrix]
  rw [hfb, Matrix.det_fromBlocks_zero₂₁]
/-- Kudla's Cayley--Rao unit `z_V(g, S) = δ^{|S|} det_E((Φ_V (g - I_n))|_{S × S}) ∈ Eˣ`. -/
noncomputable def kudlaCayleyElem {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) :
    (QuadraticAlgebra F (Δ : F) 0)ˣ := quadGenUnit F Δ ^ S.card * hm.unit
theorem kudlaCayleyElem_blockDiag {n₁ n₂ : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ : HermitianSpace F
    Δ n₂) (g₁ : Matrix (Fin n₁) (Fin n₁) (QuadraticAlgebra F (Δ : F) 0)) (g₂ : Matrix (Fin n₂) (Fin
    n₂) (QuadraticAlgebra F (Δ : F) 0)) (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) (hm₁ : IsUnit
    (cayleyMinorDet V₁ g₁ S₁)) (hm₂ : IsUnit (cayleyMinorDet V₂ g₂ S₂)) (hm₁₂ : IsUnit
    (cayleyMinorDet (orthSum V₁ V₂) (blockDiagMat g₁ g₂) (blockSupport S₁ S₂))) : kudlaCayleyElem
    (orthSum V₁ V₂) (blockDiagMat g₁ g₂) (blockSupport S₁ S₂) hm₁₂ = kudlaCayleyElem V₁ g₁ S₁ hm₁ *
    kudlaCayleyElem V₂ g₂ S₂ hm₂ := by
  apply Units.ext
  simp only [kudlaCayleyElem, card_blockSupport, pow_add, Units.val_mul, IsUnit.unit_spec,
    cayleyMinorDet_blockDiag]
  ring
theorem kudlaCayley_div_star_det {n : ℕ} (V : HermitianSpace F Δ n) {g : Matrix (Fin n) (Fin
    n) (QuadraticAlgebra F (Δ : F) 0)} {S : Finset (Fin n)} (hg : IsSupportedUnitary V g S) (hm :
    IsUnit (cayleyMinorDet V g S)) : kudlaCayleyElem V g S hm * (quadUnitStarHom F Δ
    (kudlaCayleyElem V g S hm))⁻¹ = unitaryDetUnit V g hg.1 := by
  classical
  let eCompl : { i : Fin n // i ∈ S } ⊕ { i : Fin n // i ∉ S } ≃ Fin n := Equiv.sumCompl (· ∈ S)
  let gS : Matrix S S (QuadraticAlgebra F (Δ : F) 0) := g.submatrix Subtype.val Subtype.val
  let phiS : Matrix S S (QuadraticAlgebra F (Δ : F) 0) := Matrix.diagonal fun a : S => algebraMap F
    (QuadraticAlgebra F (Δ : F) 0) (V.diag a.1 : F)
  have hg_reind : Matrix.reindex eCompl.symm eCompl.symm g = Matrix.fromBlocks gS 0 0 1 := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | a
    · rcases y with b | b
      · rfl
      · simpa [eCompl, Matrix.one_apply_ne (fun h : a.1 = b.1 => b.2 (h ▸ a.2))] using
          hg.2.2 a.1 b.1 b.2
    · rcases y with b | b
      · simpa [eCompl, Matrix.one_apply_ne (fun h : a.1 = b.1 => a.2 (h ▸ b.2))] using
          hg.2.1 a.1 b.1 a.2
      · change g a.1 b.1 = (1 : Matrix { i // i ∉ S } { i // i ∉ S } _) a b
        rw [hg.2.1 a.1 b.1 a.2]
        by_cases hab : a = b
        · subst hab
          simp
        · rw [Matrix.one_apply_ne (fun h => hab (Subtype.ext h)), Matrix.one_apply_ne hab]
  have hdet_eq : g.det = gS.det := by
    rw [← Matrix.det_reindex_self eCompl.symm g, hg_reind, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  have hgS_unitary : gS.conjTranspose * phiS * gS = phiS := by
    refine Matrix.ext fun a b => ?_
    have hent := congrFun (congrFun hg.1 a.1) b.1
    have hsum : (g.conjTranspose * gramMatrix V * g) a.1 b.1 = ∑ x : Fin n, star (g x a.1) *
        algebraMap F _ (V.diag x : F) * g x b.1 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gramMatrix, Matrix.mul_diagonal]
      rfl
    rw [hsum] at hent
    have hzero (x : Fin n) (hx : x ∉ S) : star (g x a.1) * algebraMap F _ (V.diag x : F) * g x b.1 =
        0 := by
      rw [hg.2.1 x a.1 hx, Matrix.one_apply_ne (fun h : x = a.1 => hx (h.symm ▸ a.2))]
      simp
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hzero x hx), ← Finset.sum_attach
      S, ← Finset.univ_eq_attach] at hent
    have hsumS : (gS.conjTranspose * phiS * gS) a b = ∑ x : S, star (gS x a) * algebraMap F _
        (V.diag x.1 : F) * gS x b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [phiS]
      rw [Matrix.mul_diagonal]
      rfl
    have hphi_eq : gramMatrix V a.1 b.1 = phiS a b :=
      (eq_or_ne a b).elim (fun h => by simp [h, gramMatrix, phiS]) (fun h => by
        simp [gramMatrix, phiS, h])
    rw [hsumS, ← hphi_eq]
    exact hent
  have hcayley_sub : cayleySubmatrix V g S = phiS * (gS - 1) := Matrix.ext fun a b => by
    simp only [cayleySubmatrix, Matrix.submatrix_apply, gramMatrix, phiS, Matrix.diagonal_mul,
      Matrix.sub_apply]
    exact congrArg _ ((eq_or_ne a b).elim (fun h => h ▸ by simp [gS]) (fun h => by
      simp [gS, Matrix.one_apply_ne h, Matrix.one_apply_ne (fun hv => h (Subtype.ext hv))]))
  have hphiS_herm : phiS.conjTranspose = phiS := Matrix.ext fun a b =>
    (eq_or_ne a b).elim (fun h => h ▸ QuadraticAlgebra.ext (by simp [phiS]) (by simp [phiS]))
      (fun h => by simp [phiS, h, Ne.symm h])
  have hmat_eq : (cayleySubmatrix V g S).conjTranspose * gS = -cayleySubmatrix V g S := by
    rw [hcayley_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hphiS_herm, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hgS_unitary, Matrix.mul_sub,
      Matrix.mul_one, neg_sub]
  have hdet_rel : star (cayleyMinorDet V g S) * g.det = (-1) ^ S.card * cayleyMinorDet V g S := by
    have hd := congrArg Matrix.det hmat_eq
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_neg, Fintype.card_coe, ← hdet_eq] at hd
    exact hd
  apply mul_right_cancel (b := quadUnitStarHom F Δ (kudlaCayleyElem V g S hm))
  rw [inv_mul_cancel_right]
  apply Units.ext
  have hc : ((quadUnitStarHom F Δ (kudlaCayleyElem V g S hm) : (QuadraticAlgebra F (Δ : F) 0)ˣ) :
    (QuadraticAlgebra F (Δ : F) 0)) = star (((kudlaCayleyElem V g S hm : (QuadraticAlgebra F (Δ : F)
      0)ˣ) : (QuadraticAlgebra F (Δ : F) 0))) := rfl
  unfold unitaryDetUnit
  rw [Units.val_mul, IsUnit.unit_spec, hc, kudlaCayleyElem, Units.val_mul, Units.val_pow_eq_pow_val,
    star_mul, star_quadGenUnit_pow, IsUnit.unit_spec]
  set u : (QuadraticAlgebra F (Δ : F) 0) := ((quadGenUnit F Δ : (QuadraticAlgebra F (Δ : F) 0)ˣ) :
    (QuadraticAlgebra F (Δ : F) 0)) ^ S.card
  have hsign : ((-1 : (QuadraticAlgebra F (Δ : F) 0)) ^ S.card) * ((-1) ^ S.card) = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : (QuadraticAlgebra F (Δ : F) 0)) ^ S.card * (-1) ^ S.card) * (u * cayleyMinorDet V g
      S) := by
      rw [hsign, one_mul]
    _ = (-1) ^ S.card * u * ((-1) ^ S.card * cayleyMinorDet V g S) := by ring
    _ = (-1) ^ S.card * u * (star (cayleyMinorDet V g S) * g.det) := by rw [← hdet_rel]
    _ = g.det * (star (cayleyMinorDet V g S) * ((-1) ^ S.card * u)) := by ring
theorem apply_kudlaCayley_sq_det {n m : ℕ} (V : HermitianSpace F Δ n) {χ : ((QuadraticAlgebra
    F (Δ : F) 0)ˣ →* ℂˣ)} (hχ : IsAdmissibleSplittingChar Δ m χ) {g : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra F (Δ : F) 0)} {S : Finset (Fin n)} (hg : IsSupportedUnitary V g S) (hm :
    IsUnit (cayleyMinorDet V g S)) : χ (kudlaCayleyElem V g S hm) ^ 2 = χ (unitaryDetUnit V g hg.1)
    := by
  rw [← kudlaCayley_div_star_det V hg hm, map_mul, map_inv,
    apply_star_eq_inv_of_adm hχ, inv_inv, pow_two]
/-- Kudla's canonical source splitting factor on `U(V)` (Kudla 1994, Theorem 3.1). -/
noncomputable def kudlaSourceSplitting {n m : ℕ} (V : HermitianSpace F Δ n) (W : HermitianSpace F Δ
    m) (χ_V : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra
    F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) : ℂˣ := χ_V
    (kudlaCayleyElem V g S hm) * signToComplex (hasseInvariant W ^ S.card)
/-- Kudla's canonical target splitting factor `β_{V, χ_W}(h, T) ∈ ℂˣ` on `U(W)`. -/
noncomputable def kudlaTargetSplitting {n m : ℕ} (V : HermitianSpace F Δ n) (W : HermitianSpace F Δ
    m) (χ_W : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)) (h : Matrix (Fin m) (Fin m) (QuadraticAlgebra
    F (Δ : F) 0)) (T : Finset (Fin m)) (hn : IsUnit (cayleyMinorDet W h T)) : ℂˣ :=
    kudlaSourceSplitting W V χ_W h T hn
/-- Kudla's joint dual-pair splitting factor `s_{V, W, C}((g, S), (h, T)) ∈ ℂˣ` on `U(V) × U(W)`. -/
noncomputable def kudlaJointSplitting {n m : ℕ} (V : HermitianSpace F Δ n) (W : HermitianSpace F Δ
    m) (C : SplittingCharPair F Δ) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S :
    Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) (h : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F (Δ : F) 0)) (T : Finset (Fin m)) (hn : IsUnit (cayleyMinorDet W h T)) : ℂˣ
    := kudlaSourceSplitting V W C.charForSource g S hm * kudlaTargetSplitting V W C.charForTarget h
    T hn
/-- Rao's canonical seesaw quadratic-defect coboundary `(d(V₁), d(V₂))_F^{|T|} ∈ ℂˣ`. -/
noncomputable def raoSeesawCoboundary {n₁ n₂ m : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ :
    HermitianSpace F Δ n₂) (T : Finset (Fin m)) : ℂˣ := signToComplex (TauCeti.hilbertSymbol
    (gramDiscr V₁) (gramDiscr V₂) ^ T.card)
/-- **Exact Seesaw Multiplicativity on `U(V₁) × U(V₂) ↪ U(V₁ ⊕ V₂)`** (Kudla 1994, Theorem 3.1). -/
theorem sourceSplitting_orthSum {n₁ n₂ m : ℕ} (V₁ : HermitianSpace F Δ n₁) (V₂ : HermitianSpace
    F Δ n₂) (W : HermitianSpace F Δ m) (χ_V : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)) (g₁ : Matrix
    (Fin n₁) (Fin n₁) (QuadraticAlgebra F (Δ : F) 0)) (g₂ : Matrix (Fin n₂) (Fin n₂)
    (QuadraticAlgebra F (Δ : F) 0)) (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) (hm₁ : IsUnit
    (cayleyMinorDet V₁ g₁ S₁)) (hm₂ : IsUnit (cayleyMinorDet V₂ g₂ S₂)) (hm₁₂ : IsUnit
    (cayleyMinorDet (orthSum V₁ V₂) (blockDiagMat g₁ g₂) (blockSupport S₁ S₂))) :
    kudlaSourceSplitting (orthSum V₁ V₂) W χ_V (blockDiagMat g₁ g₂) (blockSupport S₁ S₂) hm₁₂ =
    kudlaSourceSplitting V₁ W χ_V g₁ S₁ hm₁ * kudlaSourceSplitting V₂ W χ_V g₂ S₂ hm₂ := by
  simp only [kudlaSourceSplitting, kudlaCayleyElem_blockDiag V₁ V₂ g₁ g₂ S₁ S₂ hm₁ hm₂ hm₁₂,
    map_mul, card_blockSupport, pow_add]
  ac_rfl
/-- **Full Seesaw Multiplicativity on `(U(V₁ ⊕ V₂), U(W))`** (Kudla 1994, Theorem 3.1). -/
theorem jointSplitting_orthSum (hF : IsBimultiplicativeHilbert F) {n₁ n₂ m : ℕ} (V₁ :
    HermitianSpace F Δ n₁) (V₂ : HermitianSpace F Δ n₂) (W : HermitianSpace F Δ m) (χ_V χ_W₁ χ_W₂ :
    ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)) (g₁ : Matrix (Fin n₁) (Fin n₁) (QuadraticAlgebra F (Δ :
    F) 0)) (g₂ : Matrix (Fin n₂) (Fin n₂) (QuadraticAlgebra F (Δ : F) 0)) (S₁ : Finset (Fin n₁)) (S₂
    : Finset (Fin n₂)) (hm₁ : IsUnit (cayleyMinorDet V₁ g₁ S₁)) (hm₂ : IsUnit (cayleyMinorDet V₂ g₂
    S₂)) (hm₁₂ : IsUnit (cayleyMinorDet (orthSum V₁ V₂) (blockDiagMat g₁ g₂) (blockSupport S₁ S₂)))
    (h : Matrix (Fin m) (Fin m) (QuadraticAlgebra F (Δ : F) 0)) (T : Finset (Fin m)) (hn : IsUnit
    (cayleyMinorDet W h T)) : kudlaJointSplitting (orthSum V₁ V₂) W ⟨χ_V, χ_W₁ * χ_W₂⟩ (blockDiagMat
    g₁ g₂) (blockSupport S₁ S₂) hm₁₂ h T hn = raoSeesawCoboundary V₁ V₂ T * kudlaJointSplitting V₁ W
    ⟨χ_V, χ_W₁⟩ g₁ S₁ hm₁ h T hn * kudlaJointSplitting V₂ W ⟨χ_V, χ_W₂⟩ g₂ S₂ hm₂ h T hn := by
  unfold kudlaJointSplitting
  rw [sourceSplitting_orthSum V₁ V₂ W χ_V g₁ g₂ S₁ S₂ hm₁ hm₂ hm₁₂]
  unfold kudlaTargetSplitting kudlaSourceSplitting raoSeesawCoboundary
  rw [MonoidHom.mul_apply, hasseInvariant_orthSum hF V₁ V₂, mul_pow, mul_pow, map_mul, map_mul]
  ac_rfl
/-- Negated Hermitian space `-V` of rank `n` with diagonal `-a_0, …, -a_{n-1}`. -/
def negSpace {n : ℕ} (V : HermitianSpace F Δ n) : HermitianSpace F Δ n := ⟨fun i => -V.diag i⟩
/-- Piatetski-Shapiro--Rallis doubled Hermitian space `V^□ = V ⊕ (-V)` of rank `n + n`. -/
def doubledSpace {n : ℕ} (V : HermitianSpace F Δ n) : HermitianSpace F Δ (n + n) := orthSum V
    (negSpace V)
/-- Unnegated orthogonal direct sum `V ⊕ V` of rank `n + n` (used for sharpness comparison). -/
def selfOrthSum {n : ℕ} (V : HermitianSpace F Δ n) : HermitianSpace F Δ (n + n) := orthSum V V
@[scoped simp] theorem gramMatrix_negSpace {n : ℕ} (V : HermitianSpace F Δ n) : gramMatrix (negSpace
    V) = -gramMatrix V := Matrix.ext fun i j => (eq_or_ne i j).elim (fun h => by simp [h,
    gramMatrix, negSpace]) (fun h => by simp [gramMatrix, h])
@[scoped simp] theorem gramDiscr_negSpace {n : ℕ} (V : HermitianSpace F Δ n) : gramDiscr (negSpace
    V) = (-1 : Fˣ) ^ n * gramDiscr V := by
  unfold gramDiscr negSpace
  have hneg : (fun i : Fin n => -V.diag i) = fun i => (-1 : Fˣ) * V.diag i :=
    funext fun i => by simp
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- **Doubled Gram Discriminant**: `d(V ⊕ (-V)) = (-1)^n d(V)^2` in the coset of `(-1)^n`. -/
theorem gramDiscr_doubledSpace {n : ℕ} (V : HermitianSpace F Δ n) : gramDiscr (doubledSpace V) = (-1
    : Fˣ) ^ n * gramDiscr V ^ 2 ∧ quadNormChar Δ (gramDiscr (doubledSpace V) * ((-1 : Fˣ) ^ n)⁻¹) =
    1 := by
  have hd : gramDiscr (doubledSpace V) = (-1 : Fˣ) ^ n * gramDiscr V ^ 2 := by
    unfold doubledSpace
    rw [gramDiscr_orthSum, gramDiscr_negSpace, pow_two]
    ac_rfl
  refine ⟨hd, ?_⟩
  have hsq : gramDiscr (doubledSpace V) * ((-1 : Fˣ) ^ n)⁻¹ = gramDiscr V ^ 2 := by
    rw [hd, mul_right_comm, mul_inv_cancel, one_mul]
  rw [hsq, quadNormChar_sq]
@[scoped simp] theorem isUnitary_negSpace_iff {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix
    (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) : IsUnitaryMatrix (negSpace V) g ↔
    IsUnitaryMatrix V g := by
  rw [IsUnitaryMatrix, IsUnitaryMatrix, gramMatrix_negSpace, Matrix.mul_neg, Matrix.neg_mul,
    neg_inj]
/-- Doubling embedding `U(V) × U(-V) →* U(V ⊕ (-V))`. -/
def doublingUnitaryHom {n : ℕ} (V : HermitianSpace F Δ n) : unitarySubgroup V × unitarySubgroup
    (negSpace V) →* unitarySubgroup (doubledSpace V) := blockUnitaryHom V (negSpace V)
/-- Diagonal doubling subgroup embedding `U(V)^Δ : U(V) →* U(V ⊕ (-V))` sending `g ↦ g ⊕ g`. -/
def diagDoublingHom {n : ℕ} (V : HermitianSpace F Δ n) : unitarySubgroup V →* unitarySubgroup
    (doubledSpace V) where
  toFun g := doublingUnitaryHom V (g, ⟨g.1, (isUnitary_negSpace_iff V g.1.val).mpr g.2⟩)
  map_one' := Subtype.ext (Units.ext blockDiagMat_one)
  map_mul' g₁ g₂ := Subtype.ext (Units.ext (blockDiagMat_mul g₁.1.val g₂.1.val g₁.1.val g₂.1.val))
@[scoped simp] theorem det_diagDoublingHom {n : ℕ} (V : HermitianSpace F Δ n) (g : unitarySubgroup
    V) : (diagDoublingHom V g).1.val.det = g.1.val.det ^ 2 := by
  change (blockUnitaryHom V (negSpace V) (g, ⟨g.1, (isUnitary_negSpace_iff V g.1.val).mpr
    g.2⟩)).1.val.det = _
  rw [det_blockUnitaryHom, pow_two]
/-- **Doubled Hasse Invariant Theorem**: `ε(V ⊕ (-V)) = (-1, -1)_F^{binom(n, 2)}`. -/
theorem hasseInv_doubledSpace (h2 : (2 : F) ≠ 0) (hF : IsBimultiplicativeHilbert F) {Δ : Fˣ}
    {n : ℕ} (V : HermitianSpace F Δ n) : hasseInvariant (doubledSpace V) = TauCeti.hilbertSymbol (-1
    : Fˣ) (-1 : Fˣ) ^ Nat.choose n 2 := by
  let hinv2 : Invertible (2 : F) := invertibleOfNonzero h2
  have hpow_r (a b : Fˣ) (m : ℕ) : TauCeti.hilbertSymbol a (b ^ m) = TauCeti.hilbertSymbol a b ^ m
      := by rw [TauCeti.hilbertSymbol_comm, hilbertSymbol_pow_left hF, TauCeti.hilbertSymbol_comm]
  induction n with
  | zero => simp [hasseInvariant]
  | succ k ih =>
    let V₀ : HermitianSpace F Δ k := ⟨Fin.init V.diag⟩
    let V₁ : HermitianSpace F Δ 1 := ⟨![V.diag (Fin.last k)]⟩
    have hV_eq : V = orthSum V₀ V₁ := HermitianSpace.ext (funext fun i => by
      by_cases hi : i.val < k
      · rw [← (Fin.ext rfl : Fin.castAdd 1 ⟨i.val, hi⟩ = i)]
        exact (Fin.append_left V₀.diag V₁.diag ⟨i.val, hi⟩).symm
      · have hilast : i = Fin.last k := Fin.ext (by
          have hlt := i.isLt
          have hlv := Fin.val_last k
          omega)
        subst hilast
        have happ := (Fin.append_right V₀.diag V₁.diag 0).symm
        rwa [show Fin.natAdd k 0 = Fin.last k from Fin.ext (by simp)] at happ)
    have hneg_sum : negSpace (orthSum V₀ V₁) = orthSum (negSpace V₀) (negSpace V₁) :=
      HermitianSpace.ext (funext fun i => by
        obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
        · simp [negSpace, orthSum, finSumFinEquiv_apply_left, Fin.append_left]
        · simp [negSpace, orthSum, finSumFinEquiv_apply_right, Fin.append_right])
    have hV1_doub : hasseInvariant (doubledSpace V₁) = 1 := by
      unfold hasseInvariant doubledSpace orthSum negSpace V₁
      change ∏ ij ∈ Finset.univ.filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2), _ = 1
      have hflt : Finset.univ.filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2) = {(0, 1)} := by decide
      rw [hflt, Finset.prod_singleton]
      exact TauCeti.hilbertSymbol_neg_self (V.diag (Fin.last k))
    rw [hV_eq]
    unfold doubledSpace
    rw [hneg_sum, hasseInvariant_orthSum hF, hasseInvariant_orthSum hF V₀ V₁, hasseInvariant_orthSum
      hF (negSpace V₀) (negSpace V₁)]
    have hd0 := ih V₀
    unfold doubledSpace at hd0
    rw [hasseInvariant_orthSum hF V₀ (negSpace V₀), gramDiscr_negSpace V₀] at hd0
    rw [gramDiscr_orthSum, gramDiscr_orthSum, gramDiscr_negSpace V₀, gramDiscr_negSpace V₁]
    set d₀ := gramDiscr V₀
    set d₁ := gramDiscr V₁
    have hV1_exp : hasseInvariant V₁ * hasseInvariant (negSpace V₁) * TauCeti.hilbertSymbol d₁ ((-1
        : Fˣ) ^ 1 * d₁) = 1 := by
      rw [← gramDiscr_negSpace V₁, ← hasseInvariant_orthSum hF V₁ (negSpace V₁)]
      exact hV1_doub
    have hsym_step : TauCeti.hilbertSymbol d₀ d₁ * TauCeti.hilbertSymbol ((-1 : Fˣ) ^ k * d₀) ((-1 :
        Fˣ) ^ 1 * d₁) * TauCeti.hilbertSymbol (d₀ * d₁) ((-1 : Fˣ) ^ k * d₀ * ((-1 : Fˣ) ^ 1 * d₁))
        = TauCeti.hilbertSymbol d₀ ((-1 : Fˣ) ^ k * d₀) * TauCeti.hilbertSymbol d₁ ((-1 : Fˣ) ^ 1 *
        d₁) * TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ k := by
      simp only [pow_one, hF.1, hF.2, hilbertSymbol_pow_left hF, hpow_r]
      rw [TauCeti.hilbertSymbol_comm d₁ d₀, TauCeti.hilbertSymbol_comm (-1 : Fˣ) d₁]
      set s_dd := TauCeti.hilbertSymbol d₀ d₁
      set s_d0m := TauCeti.hilbertSymbol d₀ (-1 : Fˣ)
      set s_d1m := TauCeti.hilbertSymbol d₁ (-1 : Fˣ)
      calc
        _ = (s_d0m ^ k * TauCeti.hilbertSymbol d₀ d₀) * (s_d1m * TauCeti.hilbertSymbol d₁ d₁) *
            TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ k * ((s_dd * s_dd) * (s_dd * s_dd) * (s_d0m
            * s_d0m) * (s_d1m ^ k * s_d1m ^ k)) := by ac_rfl
        _ = (s_d0m ^ k * TauCeti.hilbertSymbol d₀ d₀) * (s_d1m * TauCeti.hilbertSymbol d₁ d₁) *
            TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ k := by
          rw [units_int_mul_self s_dd, units_int_mul_self s_d0m, units_int_mul_self (s_d1m ^ k)]
          simp
    calc
      _ = (hasseInvariant V₀ * hasseInvariant (negSpace V₀)) * (hasseInvariant V₁ * hasseInvariant
          (negSpace V₁)) * (TauCeti.hilbertSymbol d₀ d₁ * TauCeti.hilbertSymbol ((-1 : Fˣ) ^ k * d₀)
            ((-1 : Fˣ) ^ 1 * d₁) * TauCeti.hilbertSymbol (d₀ * d₁) ((-1 : Fˣ) ^ k * d₀ * ((-1 :
          Fˣ) ^ 1 * d₁))) := by ac_rfl
      _ = (hasseInvariant V₀ * hasseInvariant (negSpace V₀) * TauCeti.hilbertSymbol d₀ ((-1 : Fˣ) ^
          k * d₀)) * (hasseInvariant V₁ * hasseInvariant (negSpace V₁) * TauCeti.hilbertSymbol d₁
          ((-1 : Fˣ) ^ 1 * d₁)) * TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ k := by
          rw [hsym_step]
          ac_rfl
      _ = TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ Nat.choose (k + 1) 2 := by
          rw [hd0, hV1_exp, mul_one, ← pow_add, Nat.choose_succ_succ, Nat.choose_one_right,
            add_comm]
@[scoped simp] theorem doubledHasse_diag_eq_one {n m : ℕ} (W : HermitianSpace F Δ m) (S :
    Finset (Fin n)) : signToComplex (hasseInvariant W ^ (blockSupport S S).card) = 1 := by rw
    [card_blockSupport, ← two_mul, map_pow, signToComplex_pow_two_mul]
private theorem cayleyMinorDet_negSpace {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin
    n)
    (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) : cayleyMinorDet (negSpace V) g S = (-1) ^
    S.card * cayleyMinorDet V g S := by
  have hneg : cayleySubmatrix (negSpace V) g S = -cayleySubmatrix V g S := by
    unfold cayleySubmatrix
    rw [gramMatrix_negSpace, Matrix.neg_mul]
    rfl
  unfold cayleyMinorDet
  rw [hneg, Matrix.det_neg, Fintype.card_coe]
private theorem kudlaCayleyElem_negSpace {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin
    n) (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S))
    (hm_neg : IsUnit (cayleyMinorDet (negSpace V) g S)) : kudlaCayleyElem (negSpace V) g S hm_neg =
    baseUnitToQuad F Δ ((-1 : Fˣ) ^ S.card) * kudlaCayleyElem V g S hm := by
  apply Units.ext
  have hm1 : (baseUnitToQuad F Δ ((-1 : Fˣ) ^ S.card) : (QuadraticAlgebra F (Δ : F) 0)) = (-1) ^
      S.card := by
    simp [baseUnitToQuad]
  rw [Units.val_mul, hm1, kudlaCayleyElem, kudlaCayleyElem, Units.val_mul, Units.val_mul,
    IsUnit.unit_spec, IsUnit.unit_spec, cayleyMinorDet_negSpace]
  ring
/-- **Doubling Diagonal Restriction** (Kudla 1994, Cor. 4.4): restriction to `U(V)^Δ`. -/
theorem doubledSplitting_eq_det {n m : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ m) {χ_V : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)} (hχ :
    IsAdmissibleSplittingChar Δ m χ_V) {g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)}
    {S : Finset (Fin n)} (hg : IsSupportedUnitary V g S) (hm : IsUnit (cayleyMinorDet V g S))
    (hm_doub : IsUnit (cayleyMinorDet (doubledSpace V) (blockDiagMat g g) (blockSupport S S))) : χ_V
    (baseUnitToQuad F Δ ((-1 : Fˣ) ^ S.card)) * kudlaSourceSplitting (doubledSpace V) W χ_V
    (blockDiagMat g g) (blockSupport S S) hm_doub = χ_V (unitaryDetUnit V g hg.1) := by
  have hm_neg : IsUnit (cayleyMinorDet (negSpace V) g S) := by
    rw [cayleyMinorDet_negSpace]
    exact (IsUnit.pow S.card isUnit_one.neg).mul hm
  unfold doubledSpace at hm_doub ⊢
  rw [sourceSplitting_orthSum V (negSpace V) W χ_V g g S S hm hm_neg hm_doub]
  unfold kudlaSourceSplitting
  rw [kudlaCayleyElem_negSpace V g S hm hm_neg, map_mul]
  set sgn := χ_V (baseUnitToQuad F Δ ((-1 : Fˣ) ^ S.card))
  set hw := signToComplex (hasseInvariant W ^ S.card)
  have hhasse : hw * hw = 1 := by
    dsimp only [hw]
    rw [← map_mul, ← pow_add, ← two_mul, map_pow, signToComplex_pow_two_mul]
  have hneg_sq : sgn * sgn = 1 := by
    dsimp only [sgn]
    rw [← map_mul, ← map_mul, ← pow_add, ← two_mul, pow_mul]
    have h1 : (-1 : Fˣ) ^ 2 = 1 := Units.ext (by simp)
    rw [h1, one_pow, map_one, map_one]
  calc
    sgn * (χ_V (kudlaCayleyElem V g S hm) * hw * (sgn * χ_V (kudlaCayleyElem V g S hm) * hw)) =
        (sgn * sgn) * (hw * hw) * χ_V (kudlaCayleyElem V g S hm) ^ 2 := by
      rw [pow_two]
      ac_rfl
    _ = χ_V (unitaryDetUnit V g hg.1) := by
      rw [hneg_sq, hhasse, one_mul, one_mul, apply_kudlaCayley_sq_det V hχ hg hm]
theorem doubledSplitting_even {n k : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ (2 * k)) {χ_V : ((QuadraticAlgebra F (Δ : F) 0)ˣ →* ℂˣ)} (hχ :
    IsAdmissibleSplittingChar Δ (2 * k) χ_V) {g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F)
    0)} {S : Finset (Fin n)} (hg : IsSupportedUnitary V g S) (hm : IsUnit (cayleyMinorDet V g S))
    (hm_doub : IsUnit (cayleyMinorDet (doubledSpace V) (blockDiagMat g g) (blockSupport S S))) :
    kudlaSourceSplitting (doubledSpace V) W χ_V (blockDiagMat g g) (blockSupport S S) hm_doub = χ_V
    (unitaryDetUnit V g hg.1) := by
  have hshift : χ_V (baseUnitToQuad F Δ ((-1 : Fˣ) ^ S.card)) = 1 := by
    rw [hχ, map_pow, signToComplex_pow_two_mul]
  have hmain := doubledSplitting_eq_det V W hχ hg hm hm_doub
  rwa [hshift, one_mul] at hmain
end
/-- Standard rank-2 hyperbolic Hermitian plane `H = ⟨1, -1⟩` over `E = F[√Δ]`. -/
def hyperbolicPlane (F : Type*) [Field F] (Δ : Fˣ) : HermitianSpace F Δ 2 := ⟨![1, -1]⟩
section
variable {F : Type*} [Field F] {Δ : Fˣ}
@[scoped simp] theorem gramDiscr_hyperbolicPlane (Δ : Fˣ) : gramDiscr (hyperbolicPlane F Δ) = -1 :=
    Units.ext (by simp [gramDiscr, hyperbolicPlane, Fin.prod_univ_two])
@[scoped simp] theorem hasseInv_hyperbolicPlane (Δ : Fˣ) : hasseInvariant (hyperbolicPlane F
    Δ) = 1 := by
  unfold hasseInvariant hyperbolicPlane
  have hf2 : Finset.univ.filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2) = {(0, 1)} := by decide
  rw [hf2, Finset.prod_singleton]
  exact TauCeti.hilbertSymbol_neg_self (1 : Fˣ)
/-- Single Witt-tower hyperbolic step `W ↦ W ⊕ H` of rank `m + 2`. -/
def wittStep {m : ℕ} (W : HermitianSpace F Δ m) : HermitianSpace F Δ (m + 2) := orthSum W
    (hyperbolicPlane F Δ)
/-- Rank `m₀ + 2r` of the `r`-th Witt-tower space `W_r = W₀ ⊕ H^r`. -/
def wittTowerRank (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | r + 1 => wittTowerRank m₀ r + 2
@[scoped simp] theorem wittTowerRank_eq (m₀ r : ℕ) : wittTowerRank m₀ r = m₀ + 2 * r := by
  induction r with
  | zero => simp [wittTowerRank]
  | succ k ih =>
    rw [wittTowerRank, ih]
    ring
/-- The `r`-th Witt-tower Hermitian space `W_r = W₀ ⊕ H^r` of rank `wittTowerRank m₀ r`. -/
def wittTower {m₀ : ℕ} (W₀ : HermitianSpace F Δ m₀) : (r : ℕ) → HermitianSpace F Δ (wittTowerRank
    m₀ r)
  | 0 => W₀
  | r + 1 => wittStep (wittTower W₀ r)
/-- Unitary group embedding `U(W₀) →* U(W₀ ⊕ H^r)` extending operators by `I_{2r}` on `H^r`. -/
def wittTowerUnitaryHom {m₀ : ℕ} (W₀ : HermitianSpace F Δ m₀) : (r : ℕ) → unitarySubgroup W₀ →*
    unitarySubgroup (wittTower W₀ r)
  | 0 => MonoidHom.id (unitarySubgroup W₀)
  | r + 1 => (blockUnitaryHom (wittTower W₀ r) (hyperbolicPlane F Δ)).comp
      ((MonoidHom.inl _ _).comp (wittTowerUnitaryHom W₀ r))
@[scoped simp] theorem det_wittTowerUnitaryHom {m₀ : ℕ} (W₀ : HermitianSpace F Δ m₀) (r : ℕ)
    (h₀ : unitarySubgroup W₀) : (wittTowerUnitaryHom W₀ r h₀).1.val.det = h₀.1.val.det := by
  induction r with
  | zero => rfl
  | succ k ih =>
    change (blockUnitaryHom (wittTower W₀ k) (hyperbolicPlane F Δ) (wittTowerUnitaryHom W₀ k h₀,
      1)).1.val.det = h₀.1.val.det
    rw [det_blockUnitaryHom, ih]
    simp
/-- Matrix Witt-tower lift `h₀ ↦ h₀ ⊕ I_{2r}` into `M_{m₀ + 2r}(E)`. -/
def wittTowerMat (Δ : Fˣ) {m₀ : ℕ} (h₀ : Matrix (Fin m₀) (Fin m₀) (QuadraticAlgebra F (Δ : F) 0)) :
    (r : ℕ) → Matrix (Fin (wittTowerRank m₀ r)) (Fin (wittTowerRank m₀ r))
      (QuadraticAlgebra F (Δ : F) 0)
  | 0 => h₀
  | r + 1 => blockDiagMat (wittTowerMat Δ h₀ r) 1
/-- Active Cayley support lift `T₀ ↪ Fin (wittTowerRank m₀ r)` (empty on hyperbolic summands). -/
def wittTowerSupport {m₀ : ℕ} (T₀ : Finset (Fin m₀)) : (r : ℕ) → Finset (Fin (wittTowerRank m₀ r))
  | 0 => T₀
  | r + 1 => blockSupport (wittTowerSupport T₀ r) ∅
private theorem card_wittTowerSupport {m₀ : ℕ} (T₀ : Finset (Fin m₀)) (r : ℕ) : (wittTowerSupport T₀
    r).card = T₀.card := by
  induction r with
  | zero => rfl
  | succ k ih =>
    change (blockSupport (wittTowerSupport T₀ k) ∅).card = T₀.card
    rw [card_blockSupport, Finset.card_empty, add_zero, ih]
/-- **Witt-Tower Parity Invariance**: `χ_V` is admissible at rank `m₀ + 2r` iff at rank `m₀`. -/
theorem isAdmSplitChar_witt_iff (Δ : Fˣ) (m₀ r : ℕ) (χ_V : ((QuadraticAlgebra F (Δ :
    F) 0)ˣ →* ℂˣ)) : IsAdmissibleSplittingChar Δ (wittTowerRank m₀ r) χ_V ↔
    IsAdmissibleSplittingChar Δ m₀ χ_V := by
  unfold IsAdmissibleSplittingChar
  rw [wittTowerRank_eq]
  exact ⟨fun h t => by simpa [quadNormChar_pow_two_mul] using h t, fun h t => by
    rw [quadNormChar_pow_two_mul]
    exact h t⟩
theorem hasseInvariant_wittStep (hF : IsBimultiplicativeHilbert F) {m : ℕ} (W : HermitianSpace F Δ
    m) : hasseInvariant (wittStep W) = hasseInvariant W * TauCeti.hilbertSymbol (gramDiscr W) (-1 :
    Fˣ) := by
  rw [wittStep, hasseInvariant_orthSum hF, hasseInv_hyperbolicPlane,
    gramDiscr_hyperbolicPlane, mul_one]
theorem hasseInvariant_wittTower (hF : IsBimultiplicativeHilbert F) {m₀ : ℕ} (W₀ : HermitianSpace F
    Δ m₀) (r : ℕ) : hasseInvariant (wittTower W₀ r) = hasseInvariant W₀ * TauCeti.hilbertSymbol
    (gramDiscr W₀) (-1 : Fˣ) ^ r * TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ Nat.choose r 2 := by
  have hdiscr (k : ℕ) : gramDiscr (wittTower W₀ k) = (-1 : Fˣ) ^ k * gramDiscr W₀ := by
    induction k with
    | zero =>
      change gramDiscr W₀ = (-1 : Fˣ) ^ 0 * gramDiscr W₀
      rw [pow_zero, one_mul]
    | succ j ihj =>
      change gramDiscr (orthSum (wittTower W₀ j) (hyperbolicPlane F Δ)) = _
      rw [gramDiscr_orthSum, gramDiscr_hyperbolicPlane, ihj, pow_succ]
      ac_rfl
  induction r with
  | zero =>
    have hc0 : Nat.choose 0 2 = 0 := rfl
    change hasseInvariant W₀ = _
    rw [hc0, pow_zero, pow_zero, mul_one, mul_one]
  | succ k ih =>
    change hasseInvariant (wittStep (wittTower W₀ k)) = _
    rw [hasseInvariant_wittStep hF, ih, hdiscr k, hF.1, hilbertSymbol_pow_left hF,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_succ, pow_add]
    ac_rfl
private theorem cayleyMinorDet_wittTower {m₀ : ℕ} (W₀ : HermitianSpace F Δ m₀) (h₀ : Matrix (Fin m₀)
    (Fin m₀) (QuadraticAlgebra F (Δ : F) 0)) (T₀ : Finset (Fin m₀)) (r : ℕ) : cayleyMinorDet
    (wittTower W₀ r) (wittTowerMat Δ h₀ r) (wittTowerSupport T₀ r) = cayleyMinorDet W₀ h₀ T₀ := by
  induction r with
  | zero => rfl
  | succ k ih =>
    change cayleyMinorDet (orthSum (wittTower W₀ k) (hyperbolicPlane F Δ)) (blockDiagMat
      (wittTowerMat Δ h₀ k) 1) (blockSupport (wittTowerSupport T₀ k) ∅) = _
    rw [cayleyMinorDet_blockDiag, cayleyMinorDet_empty, mul_one, ih]
/-- **Witt-Tower Splitting Compatibility** (`r ≥ 0` induction) across `W_r = W₀ ⊕ ℍ^r`. -/
theorem jointSplitting_wittTower (hF : IsBimultiplicativeHilbert F) {n m₀ : ℕ} (V :
    HermitianSpace F Δ n) (W₀ : HermitianSpace F Δ m₀) (C : SplittingCharPair F Δ) (g : Matrix (Fin
    n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g
    S)) (h₀ : Matrix (Fin m₀) (Fin m₀) (QuadraticAlgebra F (Δ : F) 0)) (T₀ : Finset (Fin m₀)) (hn₀ :
    IsUnit (cayleyMinorDet W₀ h₀ T₀)) (r : ℕ) (hn_r : IsUnit (cayleyMinorDet (wittTower W₀ r)
    (wittTowerMat Δ h₀ r) (wittTowerSupport T₀ r))) : kudlaTargetSplitting V (wittTower W₀ r)
    C.charForTarget (wittTowerMat Δ h₀ r) (wittTowerSupport T₀ r) hn_r = kudlaTargetSplitting V W₀
    C.charForTarget h₀ T₀ hn₀ ∧ kudlaJointSplitting V (wittTower W₀ r) C g S hm (wittTowerMat Δ h₀
    r) (wittTowerSupport T₀ r) hn_r = signToComplex ((TauCeti.hilbertSymbol (gramDiscr W₀) (-1 : Fˣ)
    ^ r * TauCeti.hilbertSymbol (-1 : Fˣ) (-1 : Fˣ) ^ Nat.choose r 2) ^ S.card) *
    kudlaJointSplitting V W₀ C g S hm h₀ T₀ hn₀ := by
  have hcay : kudlaCayleyElem (wittTower W₀ r) (wittTowerMat Δ h₀ r) (wittTowerSupport T₀ r) hn_r =
      kudlaCayleyElem W₀ h₀ T₀ hn₀ :=
    Units.ext (by simp [kudlaCayleyElem, card_wittTowerSupport, IsUnit.unit_spec,
      cayleyMinorDet_wittTower])
  have htarget : kudlaTargetSplitting V (wittTower W₀ r) C.charForTarget (wittTowerMat Δ h₀ r)
      (wittTowerSupport T₀ r) hn_r = kudlaTargetSplitting V W₀ C.charForTarget h₀ T₀ hn₀ := by
    unfold kudlaTargetSplitting kudlaSourceSplitting
    rw [hcay, card_wittTowerSupport]
  refine ⟨htarget, ?_⟩
  unfold kudlaJointSplitting kudlaSourceSplitting
  rw [htarget, hasseInvariant_wittTower hF W₀ r, mul_assoc (hasseInvariant W₀), mul_pow, map_mul]
  ac_rfl
end
/-- Ring homomorphism on `F[√Δ] →+* L[√f(Δ)]` induced by a field embedding `f : F →+* L`. -/
def quadScalarMapHom {F L : Type*} [Field F] [Field L] (f : F →+* L) (Δ : Fˣ) : (QuadraticAlgebra F
    (Δ : F) 0) →+* (QuadraticAlgebra L ((Units.map f.toMonoidHom Δ) : L) 0) where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one f) (map_zero f)
  map_mul' x y := QuadraticAlgebra.ext
    (by
      change f (x.re * y.re + (Δ : F) * x.im * y.im) = f x.re * f y.re + f (Δ : F) * f x.im * f y.im
      simp [map_add, map_mul])
    (by
      change f (x.re * y.im + x.im * y.re + 0 * x.im * y.im) = f x.re * f y.im + f x.im * f y.re + 0
        * f x.im * f y.im
      simp [map_add, map_mul])
  map_zero' := QuadraticAlgebra.ext (map_zero f) (map_zero f)
  map_add' x y := QuadraticAlgebra.ext (map_add f x.re y.re) (map_add f x.im y.im)
/-- Scalar extension of `HermitianSpace F Δ n` along `f : F →+* L`. -/
def mapHermitianSpace {F L : Type*} [Field F] [Field L] (f : F →+* L) {Δ : Fˣ} {n : ℕ} (V :
    HermitianSpace F Δ n) : HermitianSpace L (Units.map f.toMonoidHom Δ) n := ⟨fun i => Units.map
    f.toMonoidHom (V.diag i)⟩
theorem cayleyMinorDet_mapSpace {F L : Type*} [Field F] [Field L] (f : F →+* L) {Δ : Fˣ} {n
    : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S :
    Finset (Fin n)) : cayleyMinorDet (mapHermitianSpace f V) (g.map (quadScalarMapHom f Δ)) S =
    quadScalarMapHom f Δ (cayleyMinorDet V g S) := by
  rw [cayleyMinorDet, cayleyMinorDet, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  have hgram : gramMatrix (mapHermitianSpace f V) = RingHom.mapMatrix (quadScalarMapHom f Δ)
      (gramMatrix V) := Matrix.ext fun i j =>
    (eq_or_ne i j).elim (fun h => h ▸ by
      simp only [gramMatrix, mapHermitianSpace, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq]
      exact QuadraticAlgebra.ext rfl (map_zero f).symm) (fun h => by
      simp only [gramMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.diagonal_apply_ne _ h, map_zero])
  change (gramMatrix (mapHermitianSpace f V) * (g.map (quadScalarMapHom f Δ) - 1)) a.1 b.1 =
    quadScalarMapHom f Δ ((gramMatrix V * (g - 1)) a.1 b.1)
  rw [hgram]
  change (RingHom.mapMatrix (quadScalarMapHom f Δ) (gramMatrix V) * (RingHom.mapMatrix
    (quadScalarMapHom f Δ) g - 1)) a.1 b.1 = _
  rw [← map_one (RingHom.mapMatrix (quadScalarMapHom f Δ)), ← map_sub, ← map_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]
theorem isUnit_cayleyMinorDet_map {F L : Type*} [Field F] [Field L] (f : F →+* L) {Δ : Fˣ} {n : ℕ}
    (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S :
    Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) : IsUnit (cayleyMinorDet (mapHermitianSpace
    f V) (g.map (quadScalarMapHom f Δ)) S) := cayleyMinorDet_mapSpace f V g S ▸ hm.map
    (quadScalarMapHom f Δ)
private theorem kudlaCayleyElem_mapHermitianSpace {F L : Type*} [Field F] [Field L] (f : F →+* L)
    {Δ :
    Fˣ} {n : ℕ} (V : HermitianSpace F Δ n) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F)
    0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) : kudlaCayleyElem
    (mapHermitianSpace f V) (g.map (quadScalarMapHom f Δ)) S (isUnit_cayleyMinorDet_map f V g S hm)
    = Units.map (quadScalarMapHom f Δ).toMonoidHom (kudlaCayleyElem V g S hm) := by
  apply Units.ext
  have hval1 : ((kudlaCayleyElem (mapHermitianSpace f V) (g.map (quadScalarMapHom f Δ)) S
      (isUnit_cayleyMinorDet_map f V g S hm) : _) : _) = ((quadGenUnit L (Units.map f.toMonoidHom Δ)
      : _) : _) ^ S.card * quadScalarMapHom f Δ (cayleyMinorDet V g S) := by
    rw [kudlaCayleyElem, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      cayleyMinorDet_mapSpace]
  have hval2 : ((Units.map (quadScalarMapHom f Δ).toMonoidHom (kudlaCayleyElem V g S hm) : _) : _) =
      quadScalarMapHom f Δ (quadGenUnit F Δ : _) ^ S.card * quadScalarMapHom f Δ (cayleyMinorDet V g
      S) := by
    change quadScalarMapHom f Δ ((kudlaCayleyElem V g S hm : _) : _) = _
    rw [kudlaCayleyElem, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_mul,
      map_pow]
  have hgen : ((quadGenUnit L (Units.map f.toMonoidHom Δ) : _) : _) = quadScalarMapHom f Δ
      (quadGenUnit F Δ : _) := QuadraticAlgebra.ext (map_zero f).symm (map_one f).symm
  rw [hval1, hval2, hgen]
/-- Local source splitting factor attached to a field embedding `f : F →+* L`. -/
noncomputable def localizedSourceSplitting {F L : Type*} [Field F] [Field L] (f : F →+* L) {Δ : Fˣ}
    {n m : ℕ} (V : HermitianSpace F Δ n) (W : HermitianSpace F Δ m) (χ : ((QuadraticAlgebra L
    ((Units.map f.toMonoidHom Δ) : L) 0)ˣ →* ℂˣ)) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ
    : F) 0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) : ℂˣ := kudlaSourceSplitting
    (mapHermitianSpace f V) (mapHermitianSpace f W) χ (g.map (quadScalarMapHom f Δ)) S
    (isUnit_cayleyMinorDet_map f V g S hm)
/-- Local joint splitting factor attached to `f : F →+* L` and a rational unitary pair. -/
noncomputable def localizedJointSplitting {F L : Type*} [Field F] [Field L] (f : F →+* L) {Δ : Fˣ}
    {n m : ℕ} (V : HermitianSpace F Δ n) (W : HermitianSpace F Δ m) (C : SplittingCharPair L
    (Units.map f.toMonoidHom Δ)) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S :
    Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) (h : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F (Δ : F) 0)) (T : Finset (Fin m)) (hn : IsUnit (cayleyMinorDet W h T)) : ℂˣ
    := localizedSourceSplitting f V W C.charForSource g S hm * localizedSourceSplitting f W V
    C.charForTarget h T hn
section
variable {F : Type*} [Field F] {Δ : Fˣ}
private theorem prod_localizedSourceSplitting_eq_one {n m : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ m) {Place : Type*} (P : Finset Place) (LocalField : Place → Type*) [∀ v,
    Field (LocalField v)] (embed : ∀ v, F →+* LocalField v) (χ : ∀ v, ((QuadraticAlgebra (LocalField
    v) ((Units.map (embed v).toMonoidHom Δ) : (LocalField v)) 0)ˣ →* ℂˣ)) (h_hilbert : ∀ a b : Fˣ, ∏
    v ∈ P, TauCeti.hilbertSymbol (Units.map (embed v).toMonoidHom a) (Units.map (embed
    v).toMonoidHom b) = 1) (h_hecke : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, ∏ v ∈ P, χ v (Units.map
    (quadScalarMapHom (embed v) Δ).toMonoidHom α) = 1) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra
    F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) : ∏ v ∈ P,
    localizedSourceSplitting (embed v) V W (χ v) g S hm = 1 := by
  have hhasse : ∏ v ∈ P, hasseInvariant (mapHermitianSpace (embed v) W) = 1 := by
    unfold hasseInvariant mapHermitianSpace
    rw [Finset.prod_comm]
    exact Finset.prod_eq_one fun ij _ => h_hilbert (W.diag ij.1) (W.diag ij.2)
  have hfac (v : Place) : localizedSourceSplitting (embed v) V W (χ v) g S hm = χ v (Units.map
      (quadScalarMapHom (embed v) Δ).toMonoidHom (kudlaCayleyElem V g S hm)) * signToComplex
      (hasseInvariant (mapHermitianSpace (embed v) W)) ^ S.card := by
    unfold localizedSourceSplitting kudlaSourceSplitting
    rw [kudlaCayleyElem_mapHermitianSpace (embed v) V g S hm, map_pow]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, h_hecke (kudlaCayleyElem V g S hm), one_mul, Finset.prod_pow, ←
    map_prod, hhasse, signToComplex_one, one_pow]
theorem prod_jointSplitting_one {n m : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ m) {Place : Type*} (P : Finset Place) (LocalField : Place → Type*) [∀ v,
    Field (LocalField v)] (embed : ∀ v, F →+* LocalField v) (chars : ∀ v, SplittingCharPair
    (LocalField v) (Units.map (embed v).toMonoidHom Δ)) (h_hilbert : ∀ a b : Fˣ, ∏ v ∈ P,
    TauCeti.hilbertSymbol (Units.map (embed v).toMonoidHom a) (Units.map (embed v).toMonoidHom b) =
    1) (h_hecke_src : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, ∏ v ∈ P, (chars v).charForSource
    (Units.map (quadScalarMapHom (embed v) Δ).toMonoidHom α) = 1) (h_hecke_tgt : ∀ α :
    (QuadraticAlgebra F (Δ : F) 0)ˣ, ∏ v ∈ P, (chars v).charForTarget (Units.map (quadScalarMapHom
    (embed v) Δ).toMonoidHom α) = 1) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S
    : Finset (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) (h : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F (Δ : F) 0)) (T : Finset (Fin m)) (hn : IsUnit (cayleyMinorDet W h T)) : ∏ v
    ∈ P, localizedJointSplitting (embed v) V W (chars v) g S hm h T hn = 1 := by
  simp only [localizedJointSplitting, Finset.prod_mul_distrib, prod_localizedSourceSplitting_eq_one
    V W P LocalField embed (fun v => (chars v).charForSource) h_hilbert h_hecke_src g S hm,
    prod_localizedSourceSplitting_eq_one W V P LocalField embed (fun v => (chars v).charForTarget)
    h_hilbert h_hecke_tgt h T hn, mul_one]
end
section
variable {F : Type*} [Field F] [NumberField F] {Δ : Fˣ}
/-- Localization of a number-field `HermitianSpace F Δ n` at a finite place `v`. -/
noncomputable def localizeAtFinitePlace {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (V : HermitianSpace F
    Δ n) : HermitianSpace (v.adicCompletion F) (Units.map (algebraMap F (v.adicCompletion
    F)).toMonoidHom Δ) n := mapHermitianSpace (algebraMap F (v.adicCompletion F)) V
/-- Localization of a number-field `HermitianSpace F Δ n` at a real place `w`. -/
noncomputable def localizeAtRealPlace {n : ℕ} (w : { w : InfinitePlace F // w.IsReal }) (V :
    HermitianSpace F Δ n) : HermitianSpace ℝ (Units.map (InfinitePlace.embedding_of_isReal
    w.2).toMonoidHom Δ) n := mapHermitianSpace (InfinitePlace.embedding_of_isReal w.2) V
private theorem map_unit_eq_unitAtFinitePlace (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) : Units.map
    (algebraMap F (v.adicCompletion F)).toMonoidHom a = v.unitAtFinitePlace a := Units.ext (by simp)
private theorem map_unit_eq_unitAtRealPlace {K : Type*} [Field K] (w : { w : InfinitePlace K //
    w.IsReal }) (a : Kˣ) : Units.map (InfinitePlace.embedding_of_isReal w.2).toMonoidHom a =
    TauCeti.unitAtRealPlace w a := Units.ext (by simp)
theorem finiteMulSupp_finiteHasse {n : ℕ} (V : HermitianSpace F Δ n) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) => hasseInvariant
    (localizeAtFinitePlace v V) := by
  classical
  let pairs := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)
  refine (pairs.finite_toSet.biUnion fun ij _ =>
    TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace (V.diag ij.1) (V.diag ij.2)).subset
    fun v hv => ?_
  by_contra hnone
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnone
  exact hv (Finset.prod_eq_one fun ij hij => by
    dsimp only [localizeAtFinitePlace, mapHermitianSpace]
    rw [map_unit_eq_unitAtFinitePlace, map_unit_eq_unitAtFinitePlace]
    exact hnone ij hij)
/-- **Global Hasse Reciprocity** for Hermitian spaces over `[NumberField F]`. -/
theorem globalHasseProd_eq_one {n : ℕ} (V : HermitianSpace F Δ n) : (∏ᶠ v :
    HeightOneSpectrum (𝓞 F), hasseInvariant (localizeAtFinitePlace v V)) * (∏ᶠ w : { w :
    InfinitePlace F // w.IsReal }, hasseInvariant (localizeAtRealPlace w V)) = 1 := by
  classical
  let pairs := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)
  let S : Finset (HeightOneSpectrum (𝓞 F)) := pairs.biUnion fun ij =>
    (TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace (V.diag ij.1) (V.diag
    ij.2)).toFinset
  have hsupp_V : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      hasseInvariant (localizeAtFinitePlace v V)) ⊆ S := fun v hv => by
    by_contra hvS
    exact hv (Finset.prod_eq_one fun ij hij => by
      dsimp only [localizeAtFinitePlace, mapHermitianSpace]
      rw [map_unit_eq_unitAtFinitePlace, map_unit_eq_unitAtFinitePlace]
      by_contra hne
      exact hvS (Finset.mem_biUnion.mpr ⟨ij, hij, (Set.Finite.mem_toFinset _).mpr hne⟩))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_V, finprod_eq_prod_of_fintype]
  unfold hasseInvariant localizeAtFinitePlace localizeAtRealPlace mapHermitianSpace
  dsimp only
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ), ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ij hij => ?_
  simp_rw [map_unit_eq_unitAtFinitePlace, map_unit_eq_unitAtRealPlace]
  rw [← finprod_eq_prod_of_mulSupport_subset _ (fun v hv => Finset.mem_biUnion.mpr ⟨ij, hij,
    (Set.Finite.mem_toFinset _).mpr hv⟩)]
  exact TauCeti.hilbertSymbol_productFormula (V.diag ij.1) (V.diag ij.2)
private theorem globalSourceSplitting_numberField_eq_one {n m : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ m) (finChar : ∀ v : HeightOneSpectrum (𝓞 F), ((QuadraticAlgebra
    (v.adicCompletion F) ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom Δ) :
    (v.adicCompletion F)) 0)ˣ →* ℂˣ)) (realChar : ∀ w : { w : InfinitePlace F // w.IsReal },
    ((QuadraticAlgebra ℝ ((Units.map (InfinitePlace.embedding_of_isReal w.2).toMonoidHom Δ) : ℝ) 0)ˣ
    →* ℂˣ)) (hχ_fin : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, Function.HasFiniteMulSupport fun v :
    HeightOneSpectrum (𝓞 F) => finChar v (Units.map (quadScalarMapHom (algebraMap F
    (v.adicCompletion F)) Δ).toMonoidHom α)) (hχ_prod : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, (∏ᶠ v
    : HeightOneSpectrum (𝓞 F), finChar v (Units.map (quadScalarMapHom (algebraMap F
    (v.adicCompletion F)) Δ).toMonoidHom α)) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal }, realChar
    w (Units.map (quadScalarMapHom (InfinitePlace.embedding_of_isReal w.2) Δ).toMonoidHom α)) = 1)
    (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit
    (cayleyMinorDet V g S)) : Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
    localizedSourceSplitting (algebraMap F (v.adicCompletion F)) V W (finChar v) g S hm) ∧ (∏ᶠ v :
    HeightOneSpectrum (𝓞 F), localizedSourceSplitting (algebraMap F (v.adicCompletion F)) V W
    (finChar v) g S hm) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal }, localizedSourceSplitting
    (InfinitePlace.embedding_of_isReal w.2) V W (realChar w) g S hm) = 1 := by
  classical
  let fMap (v : HeightOneSpectrum (𝓞 F)) := Units.map (quadScalarMapHom (algebraMap F
    (v.adicCompletion F)) Δ).toMonoidHom (kudlaCayleyElem V g S hm)
  let rMap (w : { w : InfinitePlace F // w.IsReal }) := Units.map (quadScalarMapHom
    (InfinitePlace.embedding_of_isReal w.2) Δ).toMonoidHom (kudlaCayleyElem V g S hm)
  have hW_raw := finiteMulSupp_finiteHasse W
  have hsub : Function.mulSupport (fun v =>
      signToComplex (hasseInvariant (localizeAtFinitePlace v W)) ^ S.card) ⊆
      hW_raw.toFinset := fun v hv => (Set.Finite.mem_toFinset hW_raw).mpr (by
        by_contra h1
        simp only [Function.mem_mulSupport, not_not] at h1
        exact hv (by simp [h1]))
  have hW_fin : Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) => signToComplex
      (hasseInvariant (localizeAtFinitePlace v W)) ^ S.card) := hW_raw.toFinset.finite_toSet.subset
        hsub
  have hfac_f (v : HeightOneSpectrum (𝓞 F)) : localizedSourceSplitting (algebraMap F
      (v.adicCompletion F)) V W (finChar v) g S hm = finChar v (fMap v) * signToComplex
      (hasseInvariant (localizeAtFinitePlace v W)) ^ S.card := by
    unfold localizedSourceSplitting kudlaSourceSplitting localizeAtFinitePlace
    rw [kudlaCayleyElem_mapHermitianSpace _ V g S hm, map_pow]
  have hfac_r (w : { w : InfinitePlace F // w.IsReal }) : localizedSourceSplitting
      (InfinitePlace.embedding_of_isReal w.2) V W (realChar w) g S hm = realChar w (rMap w) *
      signToComplex (hasseInvariant (localizeAtRealPlace w W)) ^ S.card := by
    unfold localizedSourceSplitting kudlaSourceSplitting localizeAtRealPlace
    rw [kudlaCayleyElem_mapHermitianSpace _ V g S hm, map_pow]
  refine ⟨by
    simp_rw [hfac_f]
    exact (hχ_fin (kudlaCayleyElem V g S hm)).mul hW_fin, ?_⟩
  have hW_prod : (∏ᶠ v, signToComplex (hasseInvariant (localizeAtFinitePlace v W)) ^ S.card) * (∏ᶠ
      w, signToComplex (hasseInvariant (localizeAtRealPlace w W)) ^ S.card) = 1 := by
    have hHW := globalHasseProd_eq_one W
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun v hv => (Set.Finite.mem_toFinset hW_raw).mpr
      hv), finprod_eq_prod_of_fintype] at hHW
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, finprod_eq_prod_of_fintype, Finset.prod_pow,
      Finset.prod_pow, ← mul_pow, ← map_prod, ← map_prod, ← map_mul, hHW, signToComplex_one,
      one_pow]
  simp_rw [hfac_f, hfac_r]
  rw [finprod_mul_distrib (hχ_fin _) hW_fin, finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
    mul_mul_mul_comm, hχ_prod (kudlaCayleyElem V g S hm), hW_prod, mul_one]
/-- **Global Kudla Splitting Product Formula**: product over all places of `F` equals `1`. -/
theorem globalSplittingProd_one {n m : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ m) (finChars : ∀ v : HeightOneSpectrum (𝓞 F), SplittingCharPair
    (v.adicCompletion F) (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom Δ)) (realChars :
    ∀ w : { w : InfinitePlace F // w.IsReal }, SplittingCharPair ℝ (Units.map
    (InfinitePlace.embedding_of_isReal w.2).toMonoidHom Δ)) (hsrc_fin : ∀ α : (QuadraticAlgebra F (Δ
    : F) 0)ˣ, Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) => (finChars
    v).charForSource (Units.map (quadScalarMapHom (algebraMap F (v.adicCompletion F)) Δ).toMonoidHom
    α)) (hsrc_prod : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, (∏ᶠ v : HeightOneSpectrum (𝓞 F),
    (finChars v).charForSource (Units.map (quadScalarMapHom (algebraMap F (v.adicCompletion F))
    Δ).toMonoidHom α)) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal }, (realChars w).charForSource
    (Units.map (quadScalarMapHom (InfinitePlace.embedding_of_isReal w.2) Δ).toMonoidHom α)) = 1)
    (htgt_fin : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, Function.HasFiniteMulSupport fun v :
    HeightOneSpectrum (𝓞 F) => (finChars v).charForTarget (Units.map (quadScalarMapHom (algebraMap F
    (v.adicCompletion F)) Δ).toMonoidHom α)) (htgt_prod : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, (∏ᶠ
    v : HeightOneSpectrum (𝓞 F), (finChars v).charForTarget (Units.map (quadScalarMapHom (algebraMap
    F (v.adicCompletion F)) Δ).toMonoidHom α)) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal },
    (realChars w).charForTarget (Units.map (quadScalarMapHom (InfinitePlace.embedding_of_isReal w.2)
    Δ).toMonoidHom α)) = 1) (g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S : Finset
    (Fin n)) (hm : IsUnit (cayleyMinorDet V g S)) (h : Matrix (Fin m) (Fin m) (QuadraticAlgebra F (Δ
    : F) 0)) (T : Finset (Fin m)) (hn : IsUnit (cayleyMinorDet W h T)) : (∏ᶠ v : HeightOneSpectrum
    (𝓞 F), localizedJointSplitting (algebraMap F (v.adicCompletion F)) V W (finChars v) g S hm h T
    hn) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal }, localizedJointSplitting
    (InfinitePlace.embedding_of_isReal w.2) V W (realChars w) g S hm h T hn) = 1 := by
  classical
  obtain ⟨hf1, hp1⟩ := globalSourceSplitting_numberField_eq_one V W
    (fun v => (finChars v).charForSource) (fun w => (realChars w).charForSource) hsrc_fin hsrc_prod
    g S hm
  obtain ⟨hf2, hp2⟩ := globalSourceSplitting_numberField_eq_one W V
    (fun v => (finChars v).charForTarget) (fun w => (realChars w).charForTarget) htgt_fin htgt_prod
    h T hn
  dsimp only [localizedJointSplitting]
  rw [finprod_mul_distrib hf1 hf2, finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
    mul_mul_mul_comm, hp1, hp2, mul_one]
/-- **Global Metaplectic Cover Coherence**: in `MetaplecticCover G`, multiplying the finite-place
and real-place central Kudla splitting products via `mpMul c` yields `mpOne`. -/
theorem globalSplit_mpEmbed_mpOne {n m : ℕ} (V : HermitianSpace F Δ n) (W :
    HermitianSpace F Δ m) {G : Type*} [Group G] {c : G → G → ℂˣ} (hc : IsNormalizedTwoCocycle c)
    (finChars : ∀ v : HeightOneSpectrum (𝓞 F), SplittingCharPair (v.adicCompletion F) (Units.map
    (algebraMap F (v.adicCompletion F)).toMonoidHom Δ)) (realChars : ∀ w : { w : InfinitePlace F //
    w.IsReal }, SplittingCharPair ℝ (Units.map (InfinitePlace.embedding_of_isReal w.2).toMonoidHom
    Δ)) (hsrc_fin : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, Function.HasFiniteMulSupport fun v :
    HeightOneSpectrum (𝓞 F) => (finChars v).charForSource (Units.map (quadScalarMapHom (algebraMap F
    (v.adicCompletion F)) Δ).toMonoidHom α)) (hsrc_prod : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, (∏ᶠ
    v : HeightOneSpectrum (𝓞 F), (finChars v).charForSource (Units.map (quadScalarMapHom (algebraMap
    F (v.adicCompletion F)) Δ).toMonoidHom α)) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal },
    (realChars w).charForSource (Units.map (quadScalarMapHom (InfinitePlace.embedding_of_isReal w.2)
    Δ).toMonoidHom α)) = 1) (htgt_fin : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ,
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) => (finChars v).charForTarget
    (Units.map (quadScalarMapHom (algebraMap F (v.adicCompletion F)) Δ).toMonoidHom α)) (htgt_prod :
    ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, (∏ᶠ v : HeightOneSpectrum (𝓞 F), (finChars
    v).charForTarget (Units.map (quadScalarMapHom (algebraMap F (v.adicCompletion F)) Δ).toMonoidHom
    α)) * (∏ᶠ w : { w : InfinitePlace F // w.IsReal }, (realChars w).charForTarget (Units.map
    (quadScalarMapHom (InfinitePlace.embedding_of_isReal w.2) Δ).toMonoidHom α)) = 1) (g : Matrix
    (Fin n) (Fin n) (QuadraticAlgebra F (Δ : F) 0)) (S : Finset (Fin n)) (hm : IsUnit
    (cayleyMinorDet V g S)) (h : Matrix (Fin m) (Fin m) (QuadraticAlgebra F (Δ : F) 0)) (T : Finset
    (Fin m)) (hn : IsUnit (cayleyMinorDet W h T)) : mpMul c (mpCentralEmbed (G := G) (∏ᶠ v :
    HeightOneSpectrum (𝓞 F), localizedJointSplitting (algebraMap F (v.adicCompletion F)) V W
    (finChars v) g S hm h T hn)) (mpCentralEmbed (G := G) (∏ᶠ w : { w : InfinitePlace F // w.IsReal
    }, localizedJointSplitting (InfinitePlace.embedding_of_isReal w.2) V W (realChars w) g S hm h T
    hn)) = mpOne := by
  rw [mpMul_mpCentralEmbed hc, globalSplittingProd_one V W finChars realChars
    hsrc_fin hsrc_prod htgt_fin htgt_prod g S hm h T hn, mpCentralEmbed_one]
theorem gaussNeg2_multiRamified : (∏ᶠ w : { w : InfinitePlace ℚ // w.IsReal },
    hasseInvariant (localizeAtRealPlace w gaussianNegativeRankTwo)) = -1 ∧ (∏ᶠ v : HeightOneSpectrum
    (𝓞 ℚ), hasseInvariant (localizeAtFinitePlace v gaussianNegativeRankTwo)) = -1 := by
  classical
  have hreal_prod : (∏ᶠ w : { w : InfinitePlace ℚ // w.IsReal }, hasseInvariant (localizeAtRealPlace
      w gaussianNegativeRankTwo)) = -1 := by
    rw [finprod_eq_prod_of_fintype, Fintype.prod_subsingleton _ ⟨Rat.infinitePlace,
      Rat.isReal_infinitePlace⟩]
    unfold hasseInvariant localizeAtRealPlace mapHermitianSpace gaussianNegativeRankTwo
    dsimp only
    have hfilt : Finset.univ.filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2) = {(0, 1)} := by decide
    rw [hfilt, Finset.prod_singleton]
    dsimp only
    have hneg1 : Units.map (InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace).toMonoidHom
        (![(-1 : ℚˣ), Units.mk0 (-2) (by norm_num)] 0) = (-1 : ℝˣ) := Units.ext (by simp)
    have hneg2 : Units.map (InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace).toMonoidHom
        (![(-1 : ℚˣ), Units.mk0 (-2) (by norm_num)] 1) = Units.mk0 (-2) (by norm_num) :=
      Units.ext (by simp)
    rw [hneg1, hneg2, TauCeti.hilbertSymbol_real]
    norm_num
  refine ⟨hreal_prod, ?_⟩
  have hglob := globalHasseProd_eq_one gaussianNegativeRankTwo
  rw [hreal_prod] at hglob
  exact mul_right_cancel (b := (-1 : ℤˣ)) (hglob.trans (by decide))
end
section
variable {F : Type*} [Field F] {Δ : Fˣ}
/-- Local target splitting factor with incoherent Hasse flip `ε_{v₀}(V) ↦ -ε_{v₀}(V)` at `v₀`. -/
noncomputable def incoherentReflSplitting (h2 : (2 : F) ≠ 0) {n m : ℕ} (V : HermitianSpace F Δ n) (W
    : HermitianSpace F Δ m) {Place : Type*} [DecidableEq Place] (v₀ v : Place) (LocalField : Place →
    Type*) [∀ p, Field (LocalField p)] (embed : ∀ p, F →+* LocalField p) (χ_W : ∀ p,
    ((QuadraticAlgebra (LocalField p) ((Units.map (embed p).toMonoidHom Δ) : (LocalField p)) 0)ˣ →*
    ℂˣ)) (k : Fin m) : ℂˣ := χ_W v (kudlaCayleyElem (mapHermitianSpace (embed v) W)
    ((coordReflection Δ k).map (quadScalarMapHom (embed v) Δ)) {k} (isUnit_cayleyMinorDet_map (embed
    v) W (coordReflection Δ k) {k} (isUnit_minorDet_coordRefl h2 W k))) * signToComplex
    (if v = v₀ then -hasseInvariant (mapHermitianSpace (embed v) V) else hasseInvariant
    (mapHermitianSpace (embed v) V))
/-- **Sharpness 1**: flipping a single local Hasse sign `ε_{v₀}(V)` negates global product. -/
theorem incoherentFlip_prod_neg1 (h2 : (2 : F) ≠ 0) {Δ : Fˣ} {n m : ℕ} (V :
    HermitianSpace F Δ n) (W : HermitianSpace F Δ m) {Place : Type*} [DecidableEq Place] (P : Finset
    Place) {v₀ : Place} (hv₀ : v₀ ∈ P) (LocalField : Place → Type*) [∀ v, Field (LocalField v)]
    (embed : ∀ v, F →+* LocalField v) (χ_W : ∀ v, ((QuadraticAlgebra (LocalField v) ((Units.map
    (embed v).toMonoidHom Δ) : (LocalField v)) 0)ˣ →* ℂˣ)) (h_hilbert : ∀ a b : Fˣ, ∏ v ∈ P,
    TauCeti.hilbertSymbol (Units.map (embed v).toMonoidHom a) (Units.map (embed v).toMonoidHom b) =
    1) (h_hecke_tgt : ∀ α : (QuadraticAlgebra F (Δ : F) 0)ˣ, ∏ v ∈ P, χ_W v (Units.map
    (quadScalarMapHom (embed v) Δ).toMonoidHom α) = 1) (k : Fin m) : (∏ v ∈ P,
    incoherentReflSplitting h2 V W v₀ v LocalField embed χ_W k) = -1 ∧ (∏ v ∈ P,
    incoherentReflSplitting h2 V W v₀ v LocalField embed χ_W k) ≠ 1 := by
  have hcoh_one := prod_localizedSourceSplitting_eq_one W V P LocalField embed χ_W
    h_hilbert h_hecke_tgt (coordReflection Δ k) {k} (isUnit_minorDet_coordRefl h2 W k)
  have hflip (v : Place) : incoherentReflSplitting h2 V W v₀ v LocalField embed χ_W k = (if v = v₀
      then (-1 : ℂˣ) else 1) * localizedSourceSplitting (embed v) W V (χ_W v) (coordReflection Δ k)
      {k} (isUnit_minorDet_coordRefl h2 W k) := by
    unfold incoherentReflSplitting localizedSourceSplitting kudlaSourceSplitting
    rw [Finset.card_singleton, pow_one]
    by_cases hv : v = v₀
    · subst hv
      simp only [ite_true]
      rw [neg_eq_neg_one_mul, map_mul, signToComplex_neg_one]
      ac_rfl
    · simp [hv]
  have hprod : (∏ v ∈ P, incoherentReflSplitting h2 V W v₀ v LocalField embed χ_W k) = -1 := by
    simp_rw [hflip]
    rw [Finset.prod_mul_distrib, hcoh_one, mul_one,
      Finset.prod_eq_single v₀ (fun v _ hvv0 => by simp [hvv0]) (fun hnot => False.elim (hnot hv₀))]
    simp
  rw [hprod]
  exact ⟨rfl, fun hbad => by norm_num [Units.ext_iff] at hbad⟩
/-- **Sharpness 1 in `MetaplecticCover`**: an incoherent Hasse flip obstructs triviality in `Mp`. -/
theorem incoherentFlip_ne_mpOne (h2 : (2 : F) ≠ 0) {Δ : Fˣ} {n m : ℕ} (V :
    HermitianSpace F Δ n) (W : HermitianSpace F Δ m) {G : Type*} [Group G] {c : G → G → ℂˣ} (hc :
    IsNormalizedTwoCocycle c) {Place : Type*} [DecidableEq Place] (P : Finset Place) {v₀ : Place}
    (hv₀ : v₀ ∈ P) (LocalField : Place → Type*) [∀ v, Field (LocalField v)] (embed : ∀ v, F →+*
    LocalField v) (χ_W : ∀ v, ((QuadraticAlgebra (LocalField v) ((Units.map (embed v).toMonoidHom Δ)
    : (LocalField v)) 0)ˣ →* ℂˣ)) (h_hilbert : ∀ a b : Fˣ, ∏ v ∈ P, TauCeti.hilbertSymbol (Units.map
    (embed v).toMonoidHom a) (Units.map (embed v).toMonoidHom b) = 1) (h_hecke_tgt : ∀ α :
    (QuadraticAlgebra F (Δ : F) 0)ˣ, ∏ v ∈ P, χ_W v (Units.map (quadScalarMapHom (embed v)
    Δ).toMonoidHom α) = 1) (k : Fin m) : mpCentralEmbed (G := G) (∏ v ∈ P, incoherentReflSplitting
    h2 V W v₀ v LocalField embed χ_W k) ≠ mpOne := fun hEq =>
    (incoherentFlip_prod_neg1 h2 V W P hv₀ LocalField embed χ_W h_hilbert
    h_hecke_tgt k).2 ((metaplectic_short_exact hc).1
      (by rwa [mpCentralEmbed_one]))
/-- **Sharpness 2**: unnegated self-sum satisfies `ε(V ⊕ V) = (d(V), d(V))_F`. -/
theorem hasseInv_selfOrthSum_eq (hF : IsBimultiplicativeHilbert F) {Δ : Fˣ} {n :
    ℕ} (V : HermitianSpace F Δ n) : hasseInvariant (selfOrthSum V) = TauCeti.hilbertSymbol
    (gramDiscr V) (gramDiscr V) := by
  unfold selfOrthSum
  rw [hasseInvariant_orthSum hF V V, units_int_mul_self, one_mul]
theorem selfOrthSum_ne_doubled4 : hasseInvariant (doubledSpace
    realObstructionRankFour) = 1 ∧ hasseInvariant (selfOrthSum realObstructionRankFour) = -1 ∧
    hasseInvariant (selfOrthSum realObstructionRankFour) ≠ hasseInvariant (doubledSpace
    realObstructionRankFour) := by
  have hd : gramDiscr realObstructionRankFour = -1 :=
    Units.ext (by simp [gramDiscr, realObstructionRankFour, Fin.prod_univ_four])
  have hdoub : hasseInvariant (doubledSpace realObstructionRankFour) = 1 := by
    rw [hasseInv_doubledSpace two_ne_zero isBimultHilbert_real]
    have h6 : Nat.choose 4 2 = 2 * 3 := by decide
    rw [h6, pow_mul, units_int_sq, one_pow]
  have hself : hasseInvariant (selfOrthSum realObstructionRankFour) = -1 := by
    rw [hasseInv_selfOrthSum_eq isBimultHilbert_real, hd,
      TauCeti.hilbertSymbol_real]
    norm_num
  rw [hdoub, hself]
  exact ⟨rfl, rfl, by decide⟩
/-- **Archimedean Local-to-Doubled Synthesis**: combines `kudlaSplitting_mul` and central-lift
involution in `MetaplecticCover` with doubled vs. self-sum rank-4 Hasse invariants over `ℂ/ℝ`. -/
theorem archSplitting_doubled :
    mpMul (raoCocycle isQuadraticStarGen_complex realQuadChar
        isNondegHerm_complexIdTwo.2.1 isNondegHerm_complexIdTwo.2.2
        isNondegSkew_complexPosI3.2.1
        isNondegSkew_complexPosI3.2.2)
      complexMpCentralNegTwoThree complexMpCentralNegTwoThree = mpOne ∧
    hasseInvariant (doubledSpace realObstructionRankFour) = 1 ∧
    hasseInvariant (selfOrthSum realObstructionRankFour) = -1 :=
  ⟨complexMpNeg_sq_eq_mpOne.1, selfOrthSum_ne_doubled4.1,
   selfOrthSum_ne_doubled4.2.1⟩
end
end RepresentationTheory.ClassicalGroups.CoherentSplittingCompatibility
