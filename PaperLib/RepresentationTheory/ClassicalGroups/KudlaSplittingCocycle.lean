module
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
/-! # Kudla Splitting of the Metaplectic Cover over Unitary Dual Pairs -/
@[expose] public section
open Finset
open scoped Matrix
namespace ClassicalGroups.KudlaSplittingCocycle
/-- Hermitian dual-pair tuple. -/ structure HermitianDualPair (n m : ℕ) (E : Type*) where
  /-- Skew scalar generator. -/ skewGen : E
  /-- Hermitian Gram matrix. -/ hermitianGram : Matrix (Fin n) (Fin n) E
  /-- Skew-Hermitian Gram matrix. -/ skewGram : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E
@[scoped ext] theorem HermitianDualPair.ext {n m : ℕ} {E : Type*} : ∀ {P₁ P₂ : HermitianDualPair n
    m E}, P₁.skewGen = P₂.skewGen → P₁.hermitianGram = P₂.hermitianGram →
    P₁.skewGram = P₂.skewGram → P₁ = P₂ | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Bruhat cell tuple. -/ structure BruhatCellFactorization (m : ℕ) (E : Type*) where
  /-- Left Levi matrix. -/ leftLevi : Matrix (Fin m) (Fin m) E
  /-- Left unipotent block. -/ leftUnip : Matrix (Fin m) (Fin m) E
  /-- Bruhat cell rank. -/ cellRank : ℕ
  /-- Right Levi matrix. -/ rightLevi : Matrix (Fin m) (Fin m) E
  /-- Right unipotent block. -/ rightUnip : Matrix (Fin m) (Fin m) E
private def splitFinEquiv (m r : ℕ) (hr : r ≤ m) : Fin r ⊕ Fin (m - r) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
private theorem negOne_det_unit (m : ℕ) (E : Type*) [Field E] : IsUnit (-1 : Matrix (Fin m) (Fin m)
    E).det := isUnit_iff_exists_inv.mpr ⟨(-1 : Matrix (Fin m) (Fin m) E).det,
  by rw [← Matrix.det_mul, neg_mul_neg, Matrix.one_mul, Matrix.det_one]⟩
/-- Split skew matrix. -/ def splitSkewMatrix (m : ℕ) (E : Type*) [Field E] : Matrix (Fin m ⊕ Fin m)
  (Fin m ⊕ Fin m) E := Matrix.fromBlocks 0 1 (-1) 0
@[scoped simp] theorem splitSkewMatrix_mul_self (m : ℕ) (E : Type*) [Field E] : splitSkewMatrix m E
  * splitSkewMatrix m E = -1 := by
  simp [splitSkewMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
/-- First-`r` projector. -/ def projFirst (m r : ℕ) (E : Type*) [Field E] : Matrix (Fin m) (Fin m) E
  := Matrix.diagonal fun i ↦ if i.val < r then 1 else 0
private def projComp (m r : ℕ) (E : Type*) [Field E] : Matrix (Fin m) (Fin m) E :=
  1 - projFirst m r E
private theorem projFirst_mul_self (m r : ℕ) (E : Type*) [Field E] :
    projFirst m r E * projFirst m r E = projFirst m r E := by
  rw [projFirst, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i ↦ Decidable.byCases (fun hi : i.val < r ↦ by
    simp [hi]) (fun hi ↦ by simp [hi]))
/-- Partial Weyl matrix. -/ def partialWeyl (m r : ℕ) (E : Type*) [Field E] : Matrix (Fin m ⊕ Fin m)
  (Fin m ⊕ Fin m) E := Matrix.fromBlocks (1 - projFirst m r E) (projFirst m r E) (-projFirst m r E)
  (1 - projFirst m r E)
/-- Longest Weyl matrix. -/ def longestWeyl (m : ℕ) (E : Type*) [Field E] : Matrix (Fin m ⊕ Fin m)
  (Fin m ⊕ Fin m) E := partialWeyl m m E
@[scoped simp] theorem partialWeyl_zero (m : ℕ) (E : Type*) [Field E] : partialWeyl m 0 E = 1 := by
  simp [partialWeyl, show projFirst m 0 E = 0 from Matrix.ext fun i j ↦ by simp [projFirst],
    Matrix.fromBlocks_one]
@[scoped simp] theorem det_partialWeyl (m r : ℕ) (E : Type*) [Field E] :
    (partialWeyl m r E).det = 1 := by
  have hp := projFirst_mul_self m r E
  have htri : Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) E) (-projFirst m r E) 0 1 *
      partialWeyl m r E * Matrix.fromBlocks 1 (-projFirst m r E) 0 1 =
      Matrix.fromBlocks 1 0 (-projFirst m r E) 1 := by
    rw [partialWeyl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    exact ⟨by simp [hp], by simp [mul_sub, hp], by simp, by simp [hp]⟩
  simpa [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂] using
    congrArg Matrix.det htri
section FieldMatrices
variable {m r : ℕ} {E : Type*} [Field E]
private theorem mat_inv_of_mul_one {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α E}
  (hA : IsUnit A.det) (h : A * B = 1) : A⁻¹ = B :=
  by simpa [h] using (Matrix.nonsing_inv_mul_cancel_left A B hA)
private theorem sq_mul_eq_one_comm {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α E} (h :
  A * B = 1) : B * A = 1 := by
  have hA := isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩
  rw [← mat_inv_of_mul_one hA h, Matrix.nonsing_inv_mul A hA]
/-- Gram direct sum. -/ def hermitianOrthSum {n₁ n₂ : ℕ} (H₁ : Matrix (Fin n₁) (Fin n₁) E) (H₂ :
  Matrix (Fin n₂) (Fin n₂) E) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E := (Matrix.fromBlocks H₁ 0
  0 H₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
@[scoped simp] theorem det_hermitianOrthSum {n₁ n₂ : ℕ} (H₁ : Matrix (Fin n₁) (Fin n₁) E) (H₂ :
  Matrix (Fin n₂) (Fin n₂) E) : (hermitianOrthSum H₁ H₂).det = H₁.det * H₂.det := by
  rw [hermitianOrthSum, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
/-- Siegel unipotent. -/ def siegelUnipotent (b : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m)
  (Fin m ⊕ Fin m) E := Matrix.fromBlocks 1 b 0 1
theorem siegelUnipotent_mul (b₁ b₂ : Matrix (Fin m) (Fin m) E) : siegelUnipotent b₁ *
  siegelUnipotent b₂ = siegelUnipotent (b₁ + b₂) := by
  simp [siegelUnipotent, Matrix.fromBlocks_multiply, add_comm]
@[scoped simp] theorem det_siegelUnipotent (b : Matrix (Fin m) (Fin m) E) : (siegelUnipotent b).det
  = 1 := by rw [siegelUnipotent, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
/-- Bruhat cell rank. -/ noncomputable def bruhatRank (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)
  : ℕ := g.toBlocks₂₁.rank
theorem bruhatRank_le (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : bruhatRank g ≤ m :=
  g.toBlocks₂₁.rank_le_height
private theorem affine_projFirst_eq_diag (a b : E) :
    a • (1 : Matrix (Fin m) (Fin m) E) + b • projFirst m r E =
      Matrix.diagonal (fun i : Fin m ↦ if i.val < r then a + b else a) :=
  Matrix.ext fun i j ↦ (eq_or_ne i j).elim (fun h ↦ h ▸ Decidable.byCases
    (fun hi : i.val < r ↦ by simp [projFirst, hi]) (fun hi ↦ by simp [projFirst, hi]))
    (fun hij ↦ by simp [projFirst, hij])
private theorem det_one_add_comp_mul_projFirst (X : Matrix (Fin m) (Fin m) E) : (1 + projComp m r E
  * X * projFirst m r E).det = 1 := by
  have hcomp : projComp m r E = Matrix.diagonal (fun i : Fin m ↦ if i.val < r then (0 : E) else 1)
    := by simpa [projComp, sub_eq_add_neg] using
      affine_projFirst_eq_diag (m := m) (r := r) (1 : E) (-1)
  have hlow : (1 + projComp m r E * X * projFirst m r E).IsLowerTriangular := fun i j hij ↦ by
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt (id hij : i < j)), zero_add, hcomp,
      projFirst, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact Decidable.byCases (fun hi : i.val < r ↦ by simp only [hi, ↓reduceIte, zero_mul])
      (fun hi ↦ Decidable.byCases (fun hj : j.val < r ↦ False.elim (hi (lt_trans hij hj)))
        (fun hj ↦ by simp only [hi, hj, ↓reduceIte, mul_zero]))
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Matrix.add_apply, Matrix.one_apply_eq, hcomp, projFirst, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  exact Decidable.byCases (fun hi : i.val < r ↦ by simp [hi]) (fun hi ↦ by simp [hi])
private theorem det_signedProj (hr : r ≤ m) (c : E) : (projComp m r E + c • projFirst m r E).det = c
  ^ r := by
  have hdiag : projComp m r E + c • projFirst m r E =
      Matrix.diagonal (fun i : Fin m ↦ if i.val < r then c else 1) := by
    have hlin : projComp m r E + c • projFirst m r E =
        (1 : E) • (1 : Matrix (Fin m) (Fin m) E) + (c - 1) • projFirst m r E := by
      rw [projComp, one_smul, sub_smul, one_smul]
      abel
    simpa [hlin] using affine_projFirst_eq_diag (m := m) (r := r) (1 : E) (c - 1)
  have hsub : (projComp m r E + c • projFirst m r E).submatrix (splitFinEquiv m r hr)
      (splitFinEquiv m r hr) = Matrix.fromBlocks (c • (1 : Matrix (Fin r) (Fin r) E)) 0 0
        (1 : Matrix (Fin (m - r)) (Fin (m - r)) E) := by
    rw [hdiag, Matrix.submatrix_diagonal_equiv, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ←
      Matrix.diagonal_one, Matrix.fromBlocks_diagonal]
    exact congrArg Matrix.diagonal (funext fun x ↦ Sum.casesOn x
      (fun i₁ ↦ by simp [splitFinEquiv, i₁.isLt]) (fun _ ↦ by simp [splitFinEquiv]))
  rw [← Matrix.det_submatrix_equiv_self (splitFinEquiv m r hr), hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, Matrix.det_one, Fintype.card_fin, mul_one, mul_one]
end FieldMatrices
@[scoped simp] theorem siegelUnipotent_zero (m : ℕ) (E : Type*) [Field E] : siegelUnipotent (0 :
  Matrix (Fin m) (Fin m) E) = 1 := by simp [siegelUnipotent, Matrix.fromBlocks_one]
@[scoped simp] theorem bruhatRank_one (m : ℕ) (E : Type*) [Field E] : bruhatRank (1 : Matrix (Fin m
  ⊕ Fin m) (Fin m ⊕ Fin m) E) = 0 := by
  rw [bruhatRank, (by simp [← Matrix.fromBlocks_one] : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m)
    E).toBlocks₂₁ = 0), Matrix.rank_zero]
theorem bruhatRank_partialWeyl {m r : ℕ} (E : Type*) [Field E] (hr : r ≤ m) : bruhatRank
  (partialWeyl m r E) = r := by
  classical
  have hdiag : -projFirst m r E = Matrix.diagonal (fun i : Fin m ↦ if i.val < r then (-1 : E)
      else 0) := by simpa using affine_projFirst_eq_diag (m := m) (r := r) (0 : E) (-1 : E)
  change (-projFirst m r E).rank = r
  rw [hdiag, Matrix.rank_diagonal, ← Fintype.card_fin r]
  exact Fintype.card_congr ⟨fun x ↦ ⟨x.1.val, not_le.mp fun hge ↦ x.2 (by simp [hge])⟩,
    fun y ↦ ⟨⟨y.val, lt_of_lt_of_le y.isLt hr⟩, by simp [y.isLt]⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Fin.ext rfl⟩
@[scoped simp] theorem bruhatRank_longestWeyl (m : ℕ) (E : Type*) [Field E] : bruhatRank
  (longestWeyl m E) = m := bruhatRank_partialWeyl E (le_refl m)
@[scoped simp] theorem conjTranspose_splitSkewMatrix (m : ℕ) (E : Type*) [Field E] [StarRing E] :
  (splitSkewMatrix m E)ᴴ = -splitSkewMatrix m E := by
  simp [splitSkewMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
section UnitaryBruhat
variable {n m r : ℕ} {E : Type*} [Field E] [StarRing E]
private theorem star_inv_eq (z : E) : star z⁻¹ = (star z)⁻¹ := map_inv₀ (starRingEnd E) z
/-- Involutive norm. -/ def quadNorm (z : E) : E := z * star z
@[scoped simp] theorem quadNorm_one : quadNorm (1 : E) = 1 := by simp [quadNorm]
theorem quadNorm_mul (z w : E) : quadNorm (z * w) = quadNorm z * quadNorm w := by
  simpa only [quadNorm, star_mul] using (by ring : z * w * (star w * star z) = z * star z * (w *
    star w))
@[scoped simp] theorem star_quadNorm (z : E) : star (quadNorm z) = quadNorm z := by
  simp only [quadNorm, star_mul, star_star]
/-- Fixed scalar. -/ def IsFixedScalar (x : E) : Prop := star x = x
/-- Norm element. -/ def IsNormElement (x : E) : Prop := ∃ z : E, z ≠ 0 ∧ quadNorm z = x
/-- Skew generator. -/ def IsSkewGenerator (δ : E) : Prop := δ ≠ 0 ∧ star δ = -δ
private theorem isFixedScalar_neg_one : IsFixedScalar (-1 : E) := by simp [IsFixedScalar]
private theorem isFixedScalar_neg_one_pow (k : ℕ) : IsFixedScalar ((-1 : E) ^ k) := by
  simp [IsFixedScalar]
private theorem isFixedScalar_mul {x y : E} (hx : IsFixedScalar x) (hy : IsFixedScalar y) :
  IsFixedScalar (x * y) := by rw [IsFixedScalar, star_mul, hx, hy, mul_comm]
private theorem isFixedScalar_inv {x : E} (hx : IsFixedScalar x) : IsFixedScalar x⁻¹ := by
  rw [IsFixedScalar, star_inv_eq, hx]
private theorem isFixedScalar_sq_of_skew {δ : E} (hδ : IsSkewGenerator δ) : IsFixedScalar (δ ^ 2) :=
  by simpa only [IsFixedScalar, sq, star_mul, hδ.2] using (by ring : -δ * -δ = δ * δ)
private theorem quadNorm_ne_zero {z : E} (hz : z ≠ 0) : quadNorm z ≠ 0 := mul_ne_zero hz
  (star_ne_zero.mpr hz)
private theorem isNormElement_mul :
    ∀ {x y : E}, IsNormElement x → IsNormElement y → IsNormElement (x * y)
  | _, _, ⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩ => ⟨z * w, mul_ne_zero hz hw, quadNorm_mul z w⟩
private theorem isNormElement_inv : ∀ {x : E}, IsNormElement x → IsNormElement x⁻¹
  | _, ⟨z, hz, rfl⟩ => ⟨z⁻¹, inv_ne_zero hz, by rw [quadNorm, quadNorm, star_inv_eq, mul_inv]⟩
/-- Gram. -/ def IsNondegenerateHermitian (H : Matrix (Fin n) (Fin n) E) : Prop :=
  H.IsHermitian ∧ IsUnit H.det
theorem isFixedScalar_det_of_isHermitian {H : Matrix (Fin n) (Fin n) E} (hH : H.IsHermitian) :
  IsFixedScalar H.det := by rw [IsFixedScalar, ← Matrix.det_conjTranspose, hH.eq]
/-- Unitary dual pair. -/ def IsSplitUnitaryDualPair (P : HermitianDualPair n m E) : Prop := 2 ≤ n ∧
  1 ≤ m ∧ IsSkewGenerator P.skewGen ∧ IsNondegenerateHermitian P.hermitianGram ∧
  P.skewGram = splitSkewMatrix m E
/-- Split unitary. -/ def IsSplitUnitary (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Prop :=
  gᴴ * splitSkewMatrix m E * g = splitSkewMatrix m E
/-- Adjoint inverse. -/ def unitaryAdjInv (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
  Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks g.toBlocks₂₂ᴴ (-g.toBlocks₁₂ᴴ) (-g.toBlocks₂₁ᴴ) g.toBlocks₁₁ᴴ
private theorem unitaryAdjInv_eq_neg_mul (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    unitaryAdjInv g = -splitSkewMatrix m E * gᴴ * splitSkewMatrix m E := by
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks g]
  simp [splitSkewMatrix, unitaryAdjInv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply]
theorem isSplitUnitary_mul {g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (h₁ : IsSplitUnitary g₁) (h₂ : IsSplitUnitary g₂) : IsSplitUnitary (g₁ * g₂) := by
  rw [IsSplitUnitary, Matrix.conjTranspose_mul, (by simp only [Matrix.mul_assoc] : g₂ᴴ * g₁ᴴ *
    splitSkewMatrix m E * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * splitSkewMatrix m E * g₁) * g₂), h₁, h₂]
theorem unitaryAdjInv_mul_self {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (hg : IsSplitUnitary g) : unitaryAdjInv g * g = 1 := by
  rw [unitaryAdjInv_eq_neg_mul, (by simp only [Matrix.mul_assoc] : -splitSkewMatrix m E * gᴴ *
    splitSkewMatrix m E * g = -splitSkewMatrix m E * (gᴴ * splitSkewMatrix m E * g)), hg,
    Matrix.neg_mul, splitSkewMatrix_mul_self, neg_neg]
private theorem mul_unitaryAdjInv_self {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hg :
  IsSplitUnitary g) : g * unitaryAdjInv g = 1 := sq_mul_eq_one_comm (unitaryAdjInv_mul_self hg)
private theorem unitary_adjInv {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (hg : IsSplitUnitary g) : IsSplitUnitary (unitaryAdjInv g) := by
  have hR := mul_unitaryAdjInv_self hg
  have hRstar : (unitaryAdjInv g)ᴴ * gᴴ = 1 :=
    by simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hR
  have ha : (unitaryAdjInv g)ᴴ * splitSkewMatrix m E * unitaryAdjInv g =
      ((unitaryAdjInv g)ᴴ * gᴴ) * splitSkewMatrix m E * (g * unitaryAdjInv g) := by
    conv_lhs => rw [← hg]
    simp only [Matrix.mul_assoc]
  rw [IsSplitUnitary, ha, hRstar, hR, Matrix.one_mul, Matrix.mul_one]
/-- Siegel Levi matrix. -/ noncomputable def siegelLevi (a : Matrix (Fin m) (Fin m) E) :
  Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks a 0 0 a⁻¹ᴴ
/-- Siegel parabolic. -/ def IsSiegelParabolic (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
  Prop := IsSplitUnitary g ∧ g.toBlocks₂₁ = 0
theorem siegelLevi_mul {a₁ a₂ : Matrix (Fin m) (Fin m) E} (h₁ : IsUnit a₁.det)
    (h₂ : IsUnit a₂.det) : siegelLevi a₁ * siegelLevi a₂ = siegelLevi (a₁ * a₂) := by
  have hmul : (a₁ * a₂) * (a₂⁻¹ * a₁⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc a₁ a₂ a₂⁻¹, Matrix.mul_nonsing_inv a₂ h₂,
      Matrix.mul_one, Matrix.mul_nonsing_inv a₁ h₁]
  simp [siegelLevi, Matrix.fromBlocks_multiply, mat_inv_of_mul_one ((Matrix.det_mul a₁ a₂).symm ▸
    h₁.mul h₂) hmul, Matrix.conjTranspose_mul]
private theorem parabolic_levi {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) :
    IsSiegelParabolic (siegelLevi a) := by
  have h1 : aᴴ * a⁻¹ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul a ha, Matrix.conjTranspose_one]
  exact ⟨by simp [IsSplitUnitary, siegelLevi, splitSkewMatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, h1, Matrix.nonsing_inv_mul a ha], rfl⟩
private theorem parabolic_unip {b : Matrix (Fin m) (Fin m) E} (hb : b.IsHermitian) :
  IsSiegelParabolic (siegelUnipotent b) := ⟨by simp [IsSplitUnitary, siegelUnipotent,
  splitSkewMatrix, Matrix.fromBlocks_conjTranspose, hb.eq, Matrix.fromBlocks_multiply], rfl⟩
private theorem parabolic_mul {p₁ p₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (h₁ :
  IsSiegelParabolic p₁) (h₂ : IsSiegelParabolic p₂) : IsSiegelParabolic (p₁ * p₂) := by
  refine ⟨isSplitUnitary_mul h₁.1 h₂.1, ?_⟩
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₁, ← Matrix.fromBlocks_toBlocks p₂]
  simp [Matrix.fromBlocks_multiply, h₁.2, h₂.2]
private theorem parabolic_adjInv {p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (hp : IsSiegelParabolic p) : IsSiegelParabolic (unitaryAdjInv p) :=
  ⟨unitary_adjInv hp.1, by simp [unitaryAdjInv, hp.2]⟩
private theorem parabolic_blocks_mul {p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hp :
  IsSiegelParabolic p) : p.toBlocks₂₂ᴴ * p.toBlocks₁₁ = 1 ∧ p.toBlocks₁₁ * p.toBlocks₂₂ᴴ = 1 ∧
  p.toBlocks₂₂ᴴ * p.toBlocks₁₂ - p.toBlocks₁₂ᴴ * p.toBlocks₂₂ = 0 := by
  have hL : unitaryAdjInv p * Matrix.fromBlocks p.toBlocks₁₁ p.toBlocks₁₂ 0 p.toBlocks₂₂ =
      Matrix.fromBlocks 1 0 0 1 := by
    conv_lhs => rw [← hp.2, Matrix.fromBlocks_toBlocks]
    rw [unitaryAdjInv_mul_self hp.1, Matrix.fromBlocks_one]
  rw [unitaryAdjInv, hp.2, Matrix.conjTranspose_zero, neg_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at hL
  exact ⟨by simpa using hL.1, sq_mul_eq_one_comm (by simpa using hL.1),
    by simpa [sub_eq_add_neg] using hL.2.1⟩
theorem siegelParabolic_levi_decomp {p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hp :
  IsSiegelParabolic p) : IsUnit p.toBlocks₁₁.det ∧ IsUnit p.toBlocks₂₂.det ∧ (p.toBlocks₁₁⁻¹ *
  p.toBlocks₁₂).IsHermitian ∧ p = siegelLevi p.toBlocks₁₁ * siegelUnipotent (p.toBlocks₁₁⁻¹ *
  p.toBlocks₁₂) := by
  obtain ⟨hdHa, hadH, hdb⟩ := parabolic_blocks_mul hp
  have haU := isUnit_iff_exists_inv.mpr ⟨p.toBlocks₂₂ᴴ.det,
    by rw [← Matrix.det_mul, hadH, Matrix.det_one]⟩
  have hinvEq : p.toBlocks₁₁⁻¹ = p.toBlocks₂₂ᴴ := mat_inv_of_mul_one haU hadH
  refine ⟨haU, isUnit_iff_ne_zero.mpr fun h0 ↦ by simpa [h0] using congrArg Matrix.det hdHa, ?_, ?_⟩
  · simpa only [Matrix.IsHermitian, hinvEq, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using (sub_eq_zero.mp hdb).symm
  · conv_lhs => rw [← Matrix.fromBlocks_toBlocks p, hp.2,
      (by simpa using (congrArg Matrix.conjTranspose hinvEq).symm : p.toBlocks₂₂ = p.toBlocks₁₁⁻¹ᴴ)]
    simp [siegelLevi, siegelUnipotent, Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv_cancel_left _ _ haU]
theorem det_siegelLevi {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) : (siegelLevi a).det =
  a.det * (star a.det)⁻¹ := by
  rw [siegelLevi, Matrix.det_fromBlocks_zero₂₁, Matrix.det_conjTranspose,
    eq_inv_of_mul_eq_one_left (show a⁻¹.det * a.det = 1 by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul a ha, Matrix.det_one]), star_inv_eq]
end UnitaryBruhat
theorem isSplitUnitary_one (m : ℕ) (E : Type*) [Field E] [StarRing E] : IsSplitUnitary (1 : Matrix
  (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) := by simp [IsSplitUnitary]
@[scoped simp] theorem siegelLevi_one (m : ℕ) (E : Type*) [Field E] [StarRing E] : siegelLevi (1 :
  Matrix (Fin m) (Fin m) E) = 1 := by simp [siegelLevi, Matrix.fromBlocks_one]
private theorem proj_props (m r : ℕ) (E : Type*) [Field E] [StarRing E] : projFirst m r E *
  projFirst m r E = projFirst m r E ∧ (projFirst m r E)ᴴ = projFirst m r E ∧ (projComp m r E)ᴴ =
  projComp m r E ∧ projFirst m r E * projComp m r E = 0 ∧ projComp m r E * projFirst m r E = 0 ∧
  projComp m r E * projComp m r E = projComp m r E := by
  have hP2 := projFirst_mul_self m r E
  have hPH : (projFirst m r E)ᴴ = projFirst m r E := (Matrix.diagonal_conjTranspose _).trans
    (congrArg Matrix.diagonal (funext fun i ↦ Decidable.byCases (fun hi : i.val < r ↦ by simp [hi])
      (fun hi ↦ by simp [hi])))
  have hPQ : projFirst m r E * projComp m r E = 0 :=
    by rw [projComp, mul_sub, mul_one, hP2, sub_self]
  refine ⟨hP2, hPH, by rw [projComp, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH], hPQ,
    by rw [projComp, sub_mul, one_mul, hP2, sub_self], ?_⟩
  rw [show projComp m r E * projComp m r E = (1 - projFirst m r E) * projComp m r E from rfl,
    sub_mul, Matrix.one_mul, hPQ, sub_zero]
theorem isSplitUnitary_partialWeyl (m r : ℕ) (E : Type*) [Field E] [StarRing E] : IsSplitUnitary
  (partialWeyl m r E) := by
  obtain ⟨hp, hPH, hQH, hp0', hp0, hQ2⟩ := proj_props m r E
  rw [projComp] at hQH hp0' hp0 hQ2
  have hsub1 : (projFirst m r E - 1) * (1 - projFirst m r E) + -projFirst m r E = -1 := by
    simpa only [(by abel : projFirst m r E - 1 = -(1 - projFirst m r E)), Matrix.neg_mul, hQ2]
      using (by abel : -(1 - projFirst m r E) + -projFirst m r E = -1)
  rw [IsSplitUnitary, partialWeyl, splitSkewMatrix, Matrix.fromBlocks_conjTranspose, hQH,
    Matrix.conjTranspose_neg, hPH, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hp, hp0, hp0', hQ2, hsub1, (by rw [sub_mul, Matrix.one_mul, hp, sub_self] : (projFirst m r E
    - 1) * projFirst m r E = 0)]
private theorem longestWeyl_mul_self (m : ℕ) (E : Type*) [Field E] [StarRing E] : longestWeyl m E *
  longestWeyl m E = siegelLevi (-1 : Matrix (Fin m) (Fin m) E) := by
  have hp : projFirst m m E = 1 :=
    (Matrix.diagonal_one (α := E) (n := Fin m)) ▸ congrArg Matrix.diagonal (funext fun i ↦
      by simp [i.isLt])
  rw [(by simp [longestWeyl, partialWeyl, splitSkewMatrix, hp] : longestWeyl m E = splitSkewMatrix m
    E), splitSkewMatrix_mul_self, siegelLevi, mat_inv_of_mul_one (negOne_det_unit m E) (by
      rw [neg_mul_neg, Matrix.one_mul]), Matrix.conjTranspose_neg, Matrix.conjTranspose_one, ←
    Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
section UnitaryBruhatFactorization
variable {n m r : ℕ} {E : Type*} [Field E] [StarRing E]
theorem bruhatRank_siegelParabolic_mul_mul {p₁ p₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hp₁ :
  IsSiegelParabolic p₁) (hp₂ : IsSiegelParabolic p₂) (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)
  : bruhatRank (p₁ * g * p₂) = bruhatRank g := by
  have hc : (p₁ * g * p₂).toBlocks₂₁ = p₁.toBlocks₂₂ * g.toBlocks₂₁ * p₂.toBlocks₁₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₁, ← Matrix.fromBlocks_toBlocks g,
      ← Matrix.fromBlocks_toBlocks p₂, hp₁.2, hp₂.2]
    simp [Matrix.fromBlocks_multiply]
  rw [bruhatRank, hc, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (siegelParabolic_levi_decomp hp₂).1,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (siegelParabolic_levi_decomp hp₁).2.1, bruhatRank]
/-- Bruhat evaluation. -/ noncomputable def evalBruhatFactorization (F : BruhatCellFactorization m
  E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := siegelLevi F.leftLevi * siegelUnipotent
  F.leftUnip * partialWeyl m F.cellRank E * siegelLevi F.rightLevi * siegelUnipotent F.rightUnip
/-- Levi-unipotent pair. -/ def IsHermitianLeviUnip (a b : Matrix (Fin m) (Fin m) E) : Prop :=
  IsUnit a.det ∧ b.IsHermitian
private theorem levi_unip_parabolic {a b : Matrix (Fin m) (Fin m) E} (h : IsHermitianLeviUnip a b) :
  IsSiegelParabolic (siegelLevi a * siegelUnipotent b) ∧ (siegelLevi a * siegelUnipotent
  b).toBlocks₁₁ = a := ⟨parabolic_mul (parabolic_levi h.1) (parabolic_unip h.2), by simp
  [siegelLevi, siegelUnipotent, Matrix.fromBlocks_multiply]⟩
/-- Bruhat factorization predicate. -/ def IsBruhatFactorization (g : Matrix (Fin m ⊕ Fin m) (Fin m
  ⊕ Fin m) E) (F : BruhatCellFactorization m E) : Prop := F.cellRank ≤ m ∧ IsHermitianLeviUnip
  F.leftLevi F.leftUnip ∧ IsHermitianLeviUnip F.rightLevi F.rightUnip ∧ evalBruhatFactorization F =
  g
theorem exists_bruhatFactorization {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hg :
  IsSplitUnitary g) : ∃ F : BruhatCellFactorization m E, IsBruhatFactorization g F := by
  classical
  obtain ⟨V₀, U₀, e₀, hV₀, hU₀, hnorm⟩ := Matrix.exists_rank_normal_form g.toBlocks₂₁
  let r := g.toBlocks₂₁.rank
  have hr : r ≤ m := g.toBlocks₂₁.rank_le_height
  let e₁ : Fin r ⊕ Fin (Fintype.card (Fin m) - r) ≃ Fin r ⊕ Fin (m - r) := Equiv.sumCongr
    (Equiv.refl (Fin r)) (finCongr (by simp [r]))
  let σ : Fin m ≃ Fin m := (e₀.trans (e₁.trans (splitFinEquiv m r hr))).symm
  have hσsub : ((Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) E) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin m) - r)) (Fin (Fintype.card (Fin m) - r)) E)).submatrix
      e₀ e₀).submatrix σ σ = projFirst m r E := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.submatrix_diagonal_equiv, Matrix.submatrix_diagonal_equiv, projFirst]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    obtain ⟨x, rfl⟩ := (splitFinEquiv m r hr).surjective i
    simp only [Function.comp_apply, σ, Equiv.symm_trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
    exact Sum.casesOn x (fun i₁ ↦ by simp [e₁, splitFinEquiv, i₁.isLt]) (fun _ ↦ by simp [e₁,
      splitFinEquiv])
  have hsub_one : ∀ {A B : Matrix (Fin m) (Fin m) E}, A * B = 1 → A.submatrix σ id * B.submatrix id
    σ = 1 := fun hAB ↦ by
    ext i k
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [← Matrix.mul_apply, hAB]
    simp only [Matrix.one_apply, σ.injective.eq_iff]
  let L₀ : Matrix (Fin m) (Fin m) E := -(V₀.submatrix σ id)
  let R₀ : Matrix (Fin m) (Fin m) E := U₀.submatrix id σ
  have hL₀det : IsUnit L₀.det := isUnit_iff_exists_inv.mpr ⟨(-(V₀⁻¹.submatrix id σ)).det, by
    rw [← Matrix.det_mul, show L₀ * -(V₀⁻¹.submatrix id σ) = 1 by
      simpa only [L₀, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
        hsub_one (Matrix.mul_nonsing_inv V₀ ((Matrix.isUnit_iff_isUnit_det V₀).mp hV₀)),
      Matrix.det_one]⟩
  have hR₀det : IsUnit R₀.det := isUnit_iff_exists_inv.mpr ⟨(U₀⁻¹.submatrix σ id).det, by
    rw [← Matrix.det_mul, sq_mul_eq_one_comm (hsub_one (Matrix.nonsing_inv_mul U₀
      ((Matrix.isUnit_iff_isUnit_det U₀).mp hU₀))), Matrix.det_one]⟩
  let pL₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks L₀⁻¹ᴴ 0 0 L₀
  have hpL₀ : IsSiegelParabolic pL₀ := by
    have h1 : L₀⁻¹ * L₀ = 1 := Matrix.nonsing_inv_mul L₀ hL₀det
    exact ⟨by simp [IsSplitUnitary, splitSkewMatrix, pL₀, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, h1,
      (by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one] : L₀ᴴ * L₀⁻¹ᴴ = 1)], rfl⟩
  set g₁ := pL₀ * g * siegelLevi R₀
  have hg₁ : IsSplitUnitary g₁ := isSplitUnitary_mul (isSplitUnitary_mul hpL₀.1 hg) (parabolic_levi
    hR₀det).1
  obtain ⟨hP2, hPH, hQH, hPQ, -, -⟩ := proj_props m r E
  set P := projFirst m r E
  set Q := projComp m r E
  have hg₁C : g₁.toBlocks₂₁ = -P := by
    rw [show g₁.toBlocks₂₁ = -((V₀ * g.toBlocks₂₁ * U₀).submatrix σ σ) by
      dsimp only [g₁, pL₀, siegelLevi, L₀, R₀]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
      exact Matrix.ext fun i k ↦ by
        simp [Matrix.fromBlocks_multiply, Matrix.mul_apply, Matrix.submatrix_apply], hnorm]
    exact congrArg Neg.neg hσsub
  set D := g₁.toBlocks₂₂
  have hDP : D * P = P * Dᴴ := by
    have hg₁_R : Matrix.fromBlocks g₁.toBlocks₁₁ g₁.toBlocks₁₂ (-P) D * unitaryAdjInv g₁ =
      Matrix.fromBlocks 1 0 0 1 := by
      conv_lhs => rw [← hg₁C, Matrix.fromBlocks_toBlocks]
      rw [mul_unitaryAdjInv_self hg₁, Matrix.fromBlocks_one]
    rw [unitaryAdjInv, hg₁C, Matrix.conjTranspose_neg, hPH, neg_neg, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_inj] at hg₁_R
    exact (neg_add_eq_zero.mp (Matrix.neg_mul P Dᴴ ▸ hg₁_R.2.2.1)).symm
  have hPDP_eq : P * D * P = D * P := by
    rw [Matrix.mul_assoc P D P, hDP, ← Matrix.mul_assoc P P Dᴴ, hP2, ← hDP]
  have hbR_herm : (P * D * P).IsHermitian := by
    rw [Matrix.IsHermitian, hPDP_eq, Matrix.conjTranspose_mul, hPH, ← hDP]
  set w := partialWeyl m r E
  set h := g₁ * siegelUnipotent (P * D * P) * unitaryAdjInv w
  have hhP : IsSiegelParabolic h := by
    refine ⟨isSplitUnitary_mul (isSplitUnitary_mul hg₁ (parabolic_unip hbR_herm).1) (unitary_adjInv
      (isSplitUnitary_partialWeyl m r E)), ?_⟩
    dsimp only [h]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g₁, hg₁C]
    simp only [siegelUnipotent, unitaryAdjInv, w, partialWeyl, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
    rw [show 1 - projFirst m r E = Q from rfl, show projFirst m r E = P from rfl,
      Matrix.conjTranspose_neg, neg_neg, hPH, hQH, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.neg_mul, hPQ, neg_zero, zero_add, add_mul]
    rw [(by noncomm_ring : P * (P * D * P) * P = (P * P) * D * (P * P)), hP2, hPDP_eq,
      neg_add_cancel]
  set qL := unitaryAdjInv pL₀ * h
  set qR := siegelUnipotent (-(P * D * P)) * unitaryAdjInv (siegelLevi R₀)
  obtain ⟨ha₁, -, hb₁, hp₁_eq⟩ := siegelParabolic_levi_decomp (show IsSiegelParabolic qL from
    parabolic_mul (parabolic_adjInv hpL₀) hhP)
  obtain ⟨ha₂, -, hb₂, hp₂_eq⟩ := siegelParabolic_levi_decomp (show IsSiegelParabolic qR from
    parabolic_mul (parabolic_unip hbR_herm.neg) (parabolic_adjInv (parabolic_levi hR₀det)))
  refine ⟨⟨qL.toBlocks₁₁, qL.toBlocks₁₁⁻¹ * qL.toBlocks₁₂, r, qR.toBlocks₁₁, qR.toBlocks₁₁⁻¹ *
    qR.toBlocks₁₂⟩, hr, ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩, ?_⟩
  dsimp only [evalBruhatFactorization]
  rw [Matrix.mul_assoc _ (siegelLevi qR.toBlocks₁₁), ← hp₁_eq, ← hp₂_eq, (by simp only [qL, qR, h,
    w, Matrix.mul_assoc] : qL * partialWeyl m r E * qR = unitaryAdjInv pL₀ * g₁ * (siegelUnipotent
    (P * D * P) * (unitaryAdjInv w * w) * siegelUnipotent (-(P * D * P))) * unitaryAdjInv
    (siegelLevi R₀)), unitaryAdjInv_mul_self (isSplitUnitary_partialWeyl m r E), Matrix.mul_one,
    siegelUnipotent_mul, add_neg_cancel, siegelUnipotent_zero, Matrix.mul_one, (by simp only [g₁,
    Matrix.mul_assoc] : unitaryAdjInv pL₀ * g₁ * unitaryAdjInv (siegelLevi R₀) = (unitaryAdjInv pL₀
    * pL₀) * g * (siegelLevi R₀ * unitaryAdjInv (siegelLevi R₀))), unitaryAdjInv_mul_self hpL₀.1,
    mul_unitaryAdjInv_self (parabolic_levi hR₀det).1, Matrix.one_mul, Matrix.mul_one]
theorem bruhatFactorization_cellRank_eq {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} {F :
  BruhatCellFactorization m E} (hF : IsBruhatFactorization g F) : F.cellRank = bruhatRank g := by
  rcases hF with ⟨hr, hL, hR, rfl⟩
  rw [(by simp only [evalBruhatFactorization, Matrix.mul_assoc] : evalBruhatFactorization F =
    (siegelLevi F.leftLevi * siegelUnipotent F.leftUnip) * partialWeyl m F.cellRank E * (siegelLevi
    F.rightLevi * siegelUnipotent F.rightUnip)), bruhatRank_siegelParabolic_mul_mul
    (levi_unip_parabolic hL).1 (levi_unip_parabolic hR).1, bruhatRank_partialWeyl E hr]
theorem bruhatRank_eq_zero_iff {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hg : IsSplitUnitary
  g) : bruhatRank g = 0 ↔ IsSiegelParabolic g := by
  refine ⟨fun hr ↦ ?_, fun hp ↦ by rw [bruhatRank, hp.2, Matrix.rank_zero]⟩
  obtain ⟨F, hF⟩ := exists_bruhatFactorization hg
  have hr0 : F.cellRank = 0 := (bruhatFactorization_cellRank_eq hF).trans hr
  rcases hF with ⟨_, hL, hR, rfl⟩
  rw [(by simp [evalBruhatFactorization, hr0, Matrix.mul_assoc] : evalBruhatFactorization F =
    (siegelLevi F.leftLevi * siegelUnipotent F.leftUnip) * (siegelLevi F.rightLevi * siegelUnipotent
    F.rightUnip))]
  exact parabolic_mul (levi_unip_parabolic hL).1 (levi_unip_parabolic hR).1
private theorem block_tri_det {M N : Matrix (Fin m) (Fin m) E} (hPMQ : projFirst m r E * M *
  projComp m r E = 0) (hNP : (projFirst m r E * N * projFirst m r E) * (projFirst m r E * M *
  projFirst m r E) = projFirst m r E) : M.det = (projFirst m r E * M * projFirst m r E + projComp m
  r E).det * (projFirst m r E + projComp m r E * M * projComp m r E).det := by
  obtain ⟨hP2, -, -, hPQ, hQP, hQ2⟩ := proj_props m r E
  have hPQ1 : projFirst m r E + projComp m r E = 1 := by rw [projComp, add_sub_cancel]
  set P := projFirst m r E
  set Q := projComp m r E
  have h1 : (1 + Q * (M * P * N) * P) * (P * M * P + Q) = P * M * P + Q + Q * M * P :=
    (by noncomm_ring : _ = P * M * P + Q + Q * M * ((P * N * P) * (P * M * P)) +
      Q * (M * P * N) * (P * Q)).trans (by rw [hNP, hPQ, Matrix.mul_zero, add_zero])
  have h2 : (P * M * P + Q + Q * M * P) * (P + Q * M * Q) = M := by
    have hsum : P * M * P + Q * M * Q + Q * M * P = (P + Q) * M * (P + Q) := by
      conv_lhs => rw [← add_zero (P * M * P), ← hPMQ]
      noncomm_ring
    rw [(by noncomm_ring : (P * M * P + Q + Q * M * P) * (P + Q * M * Q) = P * M * (P * P) + P * M *
      (P * Q) * M * Q + Q * P + (Q * Q) * M * Q + Q * M * (P * P) + Q * M * (P * Q) * M * Q), hP2,
      hPQ, hQP, hQ2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [hsum, hPQ1, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [← h2, ← h1]
  rw [Matrix.det_mul, Matrix.det_mul, det_one_add_comp_mul_projFirst, one_mul]
theorem bruhatDetRatio_mem_norm {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} {F₁ F₂ :
  BruhatCellFactorization m E} (h₁ : IsBruhatFactorization g F₁) (h₂ : IsBruhatFactorization g F₂) :
  IsNormElement ((F₁.leftLevi * F₁.rightLevi).det * ((F₂.leftLevi * F₂.rightLevi).det)⁻¹) := by
  have hr_eq : F₁.cellRank = F₂.cellRank := (bruhatFactorization_cellRank_eq h₁).trans
    (bruhatFactorization_cellRank_eq h₂).symm
  rcases h₁ with ⟨_, hL₁, hR₁, heval₁⟩
  rcases h₂ with ⟨_, hL₂, hR₂, heval₂⟩
  set r := F₁.cellRank
  obtain ⟨hp₁, hp₁_11⟩ := levi_unip_parabolic hL₁
  obtain ⟨hq₁, hq₁_11⟩ := levi_unip_parabolic hR₁
  obtain ⟨hp₂, hp₂_11⟩ := levi_unip_parabolic hL₂
  obtain ⟨hq₂, hq₂_11⟩ := levi_unip_parabolic hR₂
  set p₁ := siegelLevi F₁.leftLevi * siegelUnipotent F₁.leftUnip
  set q₁ := siegelLevi F₁.rightLevi * siegelUnipotent F₁.rightUnip
  set p₂ := siegelLevi F₂.leftLevi * siegelUnipotent F₂.leftUnip
  set q₂ := siegelLevi F₂.rightLevi * siegelUnipotent F₂.rightUnip
  set PM := unitaryAdjInv p₂ * p₁
  set QM := q₂ * unitaryAdjInv q₁
  have hPM : IsSiegelParabolic PM := parabolic_mul (parabolic_adjInv hp₂) hp₁
  have hPWQ : PM * partialWeyl m r E = partialWeyl m r E * QM := by
    have h12 := heval₁.trans heval₂.symm
    rw [evalBruhatFactorization, evalBruhatFactorization, ← hr_eq] at h12
    conv_lhs => rw [← Matrix.mul_one (PM * partialWeyl m r E), ← mul_unitaryAdjInv_self hq₁.1]
    rw [(by simp only [PM, q₁, Matrix.mul_assoc] : PM * partialWeyl m r E * (q₁ * unitaryAdjInv q₁)
      = unitaryAdjInv p₂ * (p₁ * partialWeyl m r E * q₁) * unitaryAdjInv q₁), (by simpa only [p₁,
      q₁, p₂, q₂, Matrix.mul_assoc] using h12 : p₁ * partialWeyl m r E * q₁ = p₂ * partialWeyl m r E
      * q₂), (by simp only [QM, Matrix.mul_assoc] : unitaryAdjInv p₂ * (p₂ * partialWeyl m r E * q₂)
      * unitaryAdjInv q₁ = (unitaryAdjInv p₂ * p₂) * partialWeyl m r E * QM), unitaryAdjInv_mul_self
      hp₂.1, Matrix.one_mul]
  obtain ⟨hP2, hPH, hQH, hPQ, hQP, hQ2⟩ := proj_props m r E
  have hPQ1 : projFirst m r E + projComp m r E = 1 := by rw [projComp, add_sub_cancel]
  set P := projFirst m r E
  set Q := projComp m r E
  set A := PM.toBlocks₁₁
  set D := PM.toBlocks₂₂
  set U := QM.toBlocks₁₁
  have hPWQ_blk : Matrix.fromBlocks A PM.toBlocks₁₂ 0 D * Matrix.fromBlocks Q P (-P) Q =
    Matrix.fromBlocks Q P (-P) Q * Matrix.fromBlocks U QM.toBlocks₁₂ 0 QM.toBlocks₂₂ := by
    have hEq := hPWQ
    conv at hEq =>
      rw [partialWeyl, show 1 - projFirst m r E = Q from rfl, show projFirst m r E = P from rfl, ←
        Matrix.fromBlocks_toBlocks PM, ← Matrix.fromBlocks_toBlocks QM, hPM.2, (parabolic_mul hq₂
        (parabolic_adjInv hq₁)).2]
    exact hEq
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hPWQ_blk
  have hDP : D * P = P * U := neg_inj.mp (by
    simpa only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      Matrix.neg_mul] using hPWQ_blk.2.2.1)
  have hAQ : A * Q = Q * U * Q := by
    simpa only [Matrix.mul_zero, add_zero, Matrix.mul_neg, add_mul, Matrix.neg_mul,
      Matrix.mul_assoc, hQ2, hPQ, neg_zero] using congrArg (· * Q) hPWQ_blk.1
  have hPAQ : P * A * Q = 0 := by
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul,
      Matrix.zero_mul]
  have hPUQ : P * U * Q = 0 := by rw [← hDP, Matrix.mul_assoc, hPQ, Matrix.mul_zero]
  have hPDH : P * Dᴴ = Uᴴ * P := by
    simpa only [Matrix.conjTranspose_mul, hPH] using congrArg Matrix.conjTranspose hDP
  have hPUHP_PAP : (P * Uᴴ * P) * (P * A * P) = P := by
    rw [(by noncomm_ring : (P * Uᴴ * P) * (P * A * P) = P * Uᴴ * (P * P) * A * P), hP2, (by
      noncomm_ring : P * Uᴴ * P * A * P = P * (Uᴴ * P) * A * P), ← hPDH, (by noncomm_ring : P * (P *
      Dᴴ) * A * P = (P * P) * (Dᴴ * A) * P), hP2, (parabolic_blocks_mul hPM).1, Matrix.mul_one, hP2]
  have hBlockInv : (P * Uᴴ * P + Q) * (P * A * P + Q) = 1 :=
    (by noncomm_ring : _ = (P * Uᴴ * P) * (P * A * P) + P * Uᴴ * (P * Q) +
      (Q * P) * A * P + Q * Q).trans
      (by rw [hPUHP_PAP, hPQ, hQP, hQ2, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
        add_zero, add_zero, hPQ1])
  have hPAHP_PUP : (P * Aᴴ * P) * (P * U * P) = P := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPH, Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose hPUHP_PAP
  have hUdet : U.det = (P * U * P + Q).det * (P + Q * A * Q).det :=
    (by rw [Matrix.mul_assoc Q A Q, hAQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2] :
      Q * A * Q = Q * U * Q).symm ▸ block_tri_det hPUQ hPAHP_PUP
  have hUstarA : star (P * U * P + Q).det * (P * A * P + Q).det = 1 := by
    rw [← Matrix.det_conjTranspose, (by rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hPH, hQH, Matrix.mul_assoc] : (P * U * P + Q)ᴴ = P * Uᴴ * P + Q), ←
      Matrix.det_mul, hBlockInv, Matrix.det_one]
  have hPdet_rel : F₂.leftLevi.det * A.det = F₁.leftLevi.det := by
    rw [show A = p₂.toBlocks₂₂ᴴ * F₁.leftLevi by
      dsimp only [A, PM]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₂, ← Matrix.fromBlocks_toBlocks p₁,
        hp₂.2, hp₁.2, unitaryAdjInv, Matrix.fromBlocks_multiply]
      simp [hp₁_11], ← Matrix.det_mul, ← Matrix.mul_assoc, ← hp₂_11,
      (parabolic_blocks_mul hp₂).2.1, Matrix.one_mul]
  have hQdet_rel : U.det * F₁.rightLevi.det = F₂.rightLevi.det := by
    rw [show U = F₂.rightLevi * q₁.toBlocks₂₂ᴴ by
      dsimp only [U, QM]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks q₂, ← Matrix.fromBlocks_toBlocks q₁,
        hq₂.2, hq₁.2, unitaryAdjInv, Matrix.fromBlocks_multiply]
      simp [hq₂_11], ← Matrix.det_mul, Matrix.mul_assoc, ← hq₁_11,
      (parabolic_blocks_mul hq₁).1, Matrix.mul_one]
  refine ⟨(P * A * P + Q).det, right_ne_zero_of_mul_eq_one hUstarA, ?_⟩
  refine (eq_mul_inv_iff_mul_eq₀ ((Matrix.det_mul F₂.leftLevi F₂.rightLevi).symm ▸ mul_ne_zero
    hL₂.1.ne_zero hR₂.1.ne_zero)).mpr ?_
  rw [quadNorm, Matrix.det_mul, Matrix.det_mul, ← hPdet_rel, ← hQdet_rel, block_tri_det hPAQ
    hPUHP_PAP, hUdet]
  exact (by ring : _ = (star (P * A * P + Q).det * (P * U * P + Q).det) *
      (F₂.leftLevi.det * ((P * A * P + Q).det * (P + Q * A * Q).det) * F₁.rightLevi.det)).trans
    (by rw [show star (P * A * P + Q).det * (P * U * P + Q).det = 1 by
      simpa [star_mul, star_star] using congrArg star hUstarA, one_mul])
/-- Bruhat determinant. -/ noncomputable def kudlaBruhatDet (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin
  m) E) : E := by
  classical
  exact if hg : IsSplitUnitary g then ((exists_bruhatFactorization hg).choose.leftLevi *
    (exists_bruhatFactorization hg).choose.rightLevi).det else 1
theorem kudlaBruhatDet_of_factorization {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} {F :
  BruhatCellFactorization m E} (hg : IsSplitUnitary g) (hF : IsBruhatFactorization g F) :
  IsNormElement (kudlaBruhatDet g * ((F.leftLevi * F.rightLevi).det)⁻¹) := by
  classical
  simpa only [kudlaBruhatDet, hg, ↓reduceDIte] using bruhatDetRatio_mem_norm
    (exists_bruhatFactorization hg).choose_spec hF
private theorem kudlaBruhatDet_ne_zero (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
  kudlaBruhatDet g ≠ 0 := by
  classical
  by_cases hg : IsSplitUnitary g
  · have hF := (exists_bruhatFactorization hg).choose_spec
    simpa only [kudlaBruhatDet, hg, ↓reduceDIte, Matrix.det_mul] using mul_ne_zero hF.2.1.1.ne_zero
      hF.2.2.1.1.ne_zero
  · simp [kudlaBruhatDet, hg]
theorem kudlaBruhatDet_mul_star_inv {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hg :
  IsSplitUnitary g) : kudlaBruhatDet g * (star (kudlaBruhatDet g))⁻¹ = g.det := by
  classical
  simp only [kudlaBruhatDet, hg, ↓reduceDIte]
  set F := (exists_bruhatFactorization hg).choose
  rcases (exists_bruhatFactorization hg).choose_spec with ⟨_, hL, hR, heval⟩
  rw [← heval, evalBruhatFactorization]
  simp only [Matrix.det_mul, det_siegelLevi hL.1, det_siegelLevi hR.1, det_siegelUnipotent,
    det_partialWeyl, star_mul, mul_inv]
  ring
/-- Determinant defect. -/ noncomputable def bruhatDetDefect (g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m
  ⊕ Fin m) E) : E := kudlaBruhatDet (g₁ * g₂) * (kudlaBruhatDet g₁ * kudlaBruhatDet g₂)⁻¹
private theorem bruhatDetDefect_ne_zero (g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
  bruhatDetDefect g₁ g₂ ≠ 0 := mul_ne_zero (kudlaBruhatDet_ne_zero _) (inv_ne_zero (mul_ne_zero
  (kudlaBruhatDet_ne_zero _) (kudlaBruhatDet_ne_zero _)))
theorem isFixedScalar_bruhatDetDefect {g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (h₁ :
  IsSplitUnitary g₁) (h₂ : IsSplitUnitary g₂) : IsFixedScalar (bruhatDetDefect g₁ g₂) := by
  have hr : bruhatDetDefect g₁ g₂ * (star (bruhatDetDefect g₁ g₂))⁻¹ = (kudlaBruhatDet (g₁ * g₂) *
    (star (kudlaBruhatDet (g₁ * g₂)))⁻¹) * ((kudlaBruhatDet g₁ * (star (kudlaBruhatDet g₁))⁻¹) *
    (kudlaBruhatDet g₂ * (star (kudlaBruhatDet g₂))⁻¹))⁻¹ := by
    simp only [bruhatDetDefect, star_mul, star_inv_eq, mul_inv, inv_inv]
    ring
  have hd0 : (g₁ * g₂).det ≠ 0 := kudlaBruhatDet_mul_star_inv (isSplitUnitary_mul h₁ h₂) ▸
    mul_ne_zero (kudlaBruhatDet_ne_zero _) (inv_ne_zero (star_ne_zero.mpr (kudlaBruhatDet_ne_zero
    _)))
  rw [kudlaBruhatDet_mul_star_inv (isSplitUnitary_mul h₁ h₂), kudlaBruhatDet_mul_star_inv h₁,
    kudlaBruhatDet_mul_star_inv h₂, ← Matrix.det_mul, mul_inv_cancel₀ hd0] at hr
  rw [IsFixedScalar, ← one_mul (star _)]
  exact ((mul_inv_eq_iff_eq_mul₀ (star_ne_zero.mpr (bruhatDetDefect_ne_zero g₁ g₂))).mp hr).symm
theorem bruhatDetDefect_cocycle (g₁ g₂ g₃ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
  bruhatDetDefect g₁ g₂ * bruhatDetDefect (g₁ * g₂) g₃ = bruhatDetDefect g₁ (g₂ * g₃) *
  bruhatDetDefect g₂ g₃ := by
  simp only [bruhatDetDefect, Matrix.mul_assoc, mul_inv]
  have h1 : kudlaBruhatDet (g₁ * g₂) * (kudlaBruhatDet (g₁ * g₂))⁻¹ =
      kudlaBruhatDet (g₂ * g₃) * (kudlaBruhatDet (g₂ * g₃))⁻¹ := by
    rw [mul_inv_cancel₀ (kudlaBruhatDet_ne_zero _), mul_inv_cancel₀ (kudlaBruhatDet_ne_zero _)]
  exact (by ring : _ = (kudlaBruhatDet (g₁ * g₂) * (kudlaBruhatDet (g₁ * g₂))⁻¹) * (kudlaBruhatDet
    (g₁ * (g₂ * g₃)) * (kudlaBruhatDet g₁)⁻¹ * (kudlaBruhatDet g₂)⁻¹ * (kudlaBruhatDet g₃)⁻¹)).trans
    ((congrArg (· * _) h1).trans (by ring))
end UnitaryBruhatFactorization
/-- Weil invariants. -/ structure LocalWeilInvariants (n m : ℕ) (E : Type*) where
  /-- Hermitian dual pair. -/ dualPair : HermitianDualPair n m E
  /-- Local quadratic character. -/ etaChar : E → Circle
  /-- Local Hilbert symbol. -/ hilbertSymbol : E → E → Circle
  /-- Rank-one Weil base. -/ weilBase : Circle
  /-- Rescaled Weil factor. -/ weilScale : E → Circle
/-- Diagonal Weil index. -/ def normQuadWeilIndex {n m r : ℕ} {E : Type*} [Field E] (W :
  LocalWeilInvariants n m E) (q : Fin r → E) : Circle := W.weilScale (∏ i : Fin r, q i)
/-- Bruhat sign. -/ noncomputable def hermitianCellSign {n m : ℕ} {E : Type*} [Field E] (W :
  LocalWeilInvariants n m E) (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Circle := W.etaChar
  W.dualPair.hermitianGram.det ^ bruhatRank g
section RaoCocycleTheory
variable {n m : ℕ} {E : Type*} [Field E] [StarRing E]
/-- Quadratic character. -/ def IsLocalQuadraticChar (η : E → Circle) : Prop := η 1 = 1 ∧ (∀ x y :
  E, IsFixedScalar x → IsFixedScalar y → x ≠ 0 → y ≠ 0 → η (x * y) = η x * η y) ∧ (∀ x : E,
  IsFixedScalar x → x ≠ 0 → η x ^ 2 = 1) ∧ (∀ z : E, z ≠ 0 → η (quadNorm z) = 1)
/-- Hilbert symbol. -/ def IsLocalHilbertSymbol (δ : E) (η : E → Circle) (hilb : E → E → Circle) :
  Prop := (∀ a b : E, IsFixedScalar a → IsFixedScalar b → hilb a b = hilb b a) ∧ (∀ a₁ a₂ b : E,
  IsFixedScalar a₁ → IsFixedScalar a₂ → IsFixedScalar b → a₁ ≠ 0 → a₂ ≠ 0 → b ≠ 0 → hilb (a₁ * a₂) b
  = hilb a₁ b * hilb a₂ b) ∧ (∀ a : E, IsFixedScalar a → a ≠ 0 → hilb a a ^ 2 = 1 ∧ hilb a (-a) = 1)
  ∧ (∀ b : E, IsFixedScalar b → b ≠ 0 → hilb (δ ^ 2) b = η b)
/-- Weil index axioms. -/ def IsLocalWeilIndex (hilb : E → E → Circle) (γ₀ : Circle) (γ₁ : E →
  Circle) : Prop := γ₁ 1 = 1 ∧ (∀ a c : E, IsFixedScalar a → IsFixedScalar c → a ≠ 0 → c ≠ 0 → γ₁ (a
  * c ^ 2) = γ₁ a) ∧ (∀ a b : E, IsFixedScalar a → IsFixedScalar b → a ≠ 0 → b ≠ 0 → γ₁ a * γ₁ b *
  (γ₁ (a * b))⁻¹ = hilb a b) ∧ γ₀ ^ 2 * γ₁ (-1) = 1
/-- Admissible tuple. -/ def IsAdmissibleWeilInvariants (W : LocalWeilInvariants n m E) : Prop :=
  IsSplitUnitaryDualPair W.dualPair ∧ IsLocalQuadraticChar W.etaChar ∧
  IsLocalHilbertSymbol W.dualPair.skewGen W.etaChar W.hilbertSymbol ∧
  IsLocalWeilIndex W.hilbertSymbol W.weilBase W.weilScale
theorem hilbertSymbol_mul_right {δ : E} {η : E → Circle} {hilb : E → E → Circle} (hH :
  IsLocalHilbertSymbol δ η hilb) {a b₁ b₂ : E} (ha : IsFixedScalar a) (hb₁ : IsFixedScalar b₁) (hb₂
  : IsFixedScalar b₂) (ha0 : a ≠ 0) (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0) :
  hilb a (b₁ * b₂) = hilb a b₁ * hilb a b₂ := by
  rw [hH.1 a (b₁ * b₂) ha (isFixedScalar_mul hb₁ hb₂), hH.2.1 b₁ b₂ a hb₁ hb₂ ha hb₁0 hb₂0 ha0,
    hH.1 b₁ a hb₁ ha, hH.1 b₂ a hb₂ ha]
theorem hilbertSymbol_sq_eq_one {δ : E} {η : E → Circle} {hilb : E → E → Circle} {γ₀ : Circle} {γ₁ :
  E → Circle} (hH : IsLocalHilbertSymbol δ η hilb) (hW : IsLocalWeilIndex hilb γ₀ γ₁) {a b : E} (ha
  : IsFixedScalar a) (hb : IsFixedScalar b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : hilb a b ^ 2 = 1 := by
  have hγ_ab : γ₁ (a ^ 2 * b) = γ₁ b := mul_comm (a ^ 2) b ▸ hW.2.1 b a hb ha hb0 ha0
  rw [sq, ← hH.2.1 a a b ha ha hb ha0 ha0 hb0, ← sq, ← hW.2.2.1 (a ^ 2) b
    (sq a ▸ isFixedScalar_mul ha ha) hb (pow_ne_zero 2 ha0) hb0,
    (by simpa [hW.1] using hW.2.1 1 a (star_one E) ha one_ne_zero ha0 : γ₁ (a ^ 2) = 1),
    hγ_ab, one_mul, mul_inv_cancel]
theorem hilbertSymbol_quadNorm_right {δ : E} {η : E → Circle} {hilb : E → E → Circle} (hη :
  IsLocalQuadraticChar η) (hH : IsLocalHilbertSymbol δ η hilb) {z : E} (hz : z ≠ 0) : hilb (δ ^ 2)
  (quadNorm z) = 1 := by
  rw [hH.2.2.2 (quadNorm z) (star_quadNorm z) (quadNorm_ne_zero hz), hη.2.2.2 z hz]
theorem weilScale_pow_four {δ : E} {η : E → Circle} {hilb : E → E → Circle} {γ₀ : Circle} {γ₁ : E →
  Circle} (hH : IsLocalHilbertSymbol δ η hilb) (hW : IsLocalWeilIndex hilb γ₀ γ₁) {a : E} (ha :
  IsFixedScalar a) (ha0 : a ≠ 0) : γ₁ a ^ 4 = 1 := by
  have hrel := hW.2.2.1 a a ha ha ha0 ha0
  rw [← sq, ← sq, (by simpa [hW.1] using hW.2.1 1 a (star_one E) ha one_ne_zero ha0 :
    γ₁ (a ^ 2) = 1), inv_one, mul_one] at hrel
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hrel, (hH.2.2.1 a ha ha0).1]
theorem diagQuadWeilIndex_hyperbolic {W : LocalWeilInvariants n m E} (hW :
  IsAdmissibleWeilInvariants W) {a : E} (ha : IsFixedScalar a) (ha0 : a ≠ 0) : W.weilBase *
  W.weilScale a * (W.weilBase * W.weilScale (-a)) = 1 := by
  rcases hW with ⟨_, _, hH, hWI⟩
  have hprod := hWI.2.2.1 a (-a) ha (by rw [IsFixedScalar, star_neg, ha]) ha0 (neg_ne_zero.mpr ha0)
  rw [(hH.2.2.1 a ha ha0).2, (by ring : a * -a = (-1 : E) * a ^ 2), hWI.2.1 (-1) a
    isFixedScalar_neg_one ha (neg_ne_zero.mpr one_ne_zero) ha0] at hprod
  rw [(by ac_rfl : W.weilBase * W.weilScale a * (W.weilBase * W.weilScale (-a)) = (W.weilBase *
    W.weilBase) * (W.weilScale a * W.weilScale (-a))), ← sq, mul_inv_eq_one.mp hprod, hWI.2.2.2]
theorem normQuadWeilIndex_orthSum {r₁ r₂ : ℕ} {W : LocalWeilInvariants n m E} (hW :
  IsAdmissibleWeilInvariants W) (q₁ : Fin r₁ → E) (q₂ : Fin r₂ → E) (hq₁ : ∀ i, IsFixedScalar (q₁ i)
  ∧ q₁ i ≠ 0) (hq₂ : ∀ j, IsFixedScalar (q₂ j) ∧ q₂ j ≠ 0) : normQuadWeilIndex W q₁ *
  normQuadWeilIndex W q₂ = normQuadWeilIndex W (Fin.append q₁ q₂) * W.hilbertSymbol (∏ i, q₁ i) (∏
  j, q₂ j) := by
  rw [normQuadWeilIndex, normQuadWeilIndex, normQuadWeilIndex, show
    (∏ k : Fin (r₁ + r₂), Fin.append q₁ q₂ k) = (∏ i, q₁ i) * (∏ j, q₂ j) by
      rw [Fin.prod_univ_add]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp)
        (Finset.prod_congr rfl fun _ _ ↦ by simp),
    ← hW.2.2.2.2.2.1 _ _
      (by simpa [IsFixedScalar, map_prod] using Finset.prod_congr rfl fun i _ ↦ (hq₁ i).1)
      (by simpa [IsFixedScalar, map_prod] using Finset.prod_congr rfl fun j _ ↦ (hq₂ j).1)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hq₁ i).2)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hq₂ j).2)]
  generalize W.weilScale ((∏ i, q₁ i) * ∏ j, q₂ j) = u₁₂
  rw [(by ac_rfl : u₁₂ * (W.weilScale (∏ i, q₁ i) * W.weilScale (∏ j, q₂ j) * u₁₂⁻¹) = W.weilScale
    (∏ i, q₁ i) * W.weilScale (∏ j, q₂ j) * (u₁₂ * u₁₂⁻¹)), mul_inv_cancel, mul_one]
/-- Unitary Weil factor. -/ def unitaryWeilFactor (W : LocalWeilInvariants n m E) : Circle :=
  W.weilScale (quadNorm W.dualPair.skewGen)
/-- Rao two-cocycle. -/ noncomputable def raoCocycle (W : LocalWeilInvariants n m E) (g₁ g₂ : Matrix
  (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Circle := W.etaChar (bruhatDetDefect g₁ g₂) ^ n *
  (unitaryWeilFactor W ^ n * W.etaChar W.dualPair.hermitianGram.det) ^ ((bruhatRank g₁ : ℤ) +
  (bruhatRank g₂ : ℤ) - (bruhatRank (g₁ * g₂) : ℤ))
theorem norm_coe_raoCocycle (W : LocalWeilInvariants n m E) (g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕
  Fin m) E) : ‖(raoCocycle W g₁ g₂ : ℂ)‖ = 1 := Circle.norm_coe _
theorem raoCocycle_mul_assoc {W : LocalWeilInvariants n m E} (hW : IsAdmissibleWeilInvariants W) {g₁
  g₂ g₃ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (h₁ : IsSplitUnitary g₁) (h₂ : IsSplitUnitary
  g₂) (h₃ : IsSplitUnitary g₃) : raoCocycle W g₁ g₂ * raoCocycle W (g₁ * g₂) g₃ = raoCocycle W g₁
  (g₂ * g₃) * raoCocycle W g₂ g₃ := by
  have hqAn : W.etaChar (bruhatDetDefect g₁ g₂) ^ n * W.etaChar (bruhatDetDefect (g₁ * g₂) g₃) ^ n =
    W.etaChar (bruhatDetDefect g₁ (g₂ * g₃)) ^ n * W.etaChar (bruhatDetDefect g₂ g₃) ^ n := by
    rw [← mul_pow, ← hW.2.1.2.1 _ _ (isFixedScalar_bruhatDetDefect h₁ h₂)
      (isFixedScalar_bruhatDetDefect (isSplitUnitary_mul h₁ h₂) h₃) (bruhatDetDefect_ne_zero g₁ g₂)
      (bruhatDetDefect_ne_zero (g₁ * g₂) g₃), bruhatDetDefect_cocycle, hW.2.1.2.1 _ _
      (isFixedScalar_bruhatDetDefect h₁ (isSplitUnitary_mul h₂ h₃)) (isFixedScalar_bruhatDetDefect
      h₂ h₃) (bruhatDetDefect_ne_zero g₁ (g₂ * g₃)) (bruhatDetDefect_ne_zero g₂ g₃), mul_pow]
  rw [raoCocycle, raoCocycle, raoCocycle, raoCocycle, Matrix.mul_assoc g₁ g₂ g₃]
  generalize unitaryWeilFactor W ^ n * W.etaChar W.dualPair.hermitianGram.det = c₀
  have hcomm : ∀ a b : Circle, ∀ e₁ e₂ : ℤ, a * c₀ ^ e₁ * (b * c₀ ^ e₂) = (a * b) * c₀ ^ (e₁ + e₂)
    := fun a b e₁ e₂ ↦ zpow_add c₀ e₁ e₂ ▸ by ac_rfl
  rw [hcomm, hcomm]
  exact congrArg₂ (· * ·) hqAn (congrArg (c₀ ^ ·) (by ring))
theorem raoCocycle_siegelParabolic {W : LocalWeilInvariants n m E} (hW : IsAdmissibleWeilInvariants
  W) {p₁ p₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hp₁ : IsSiegelParabolic p₁) (hp₂ :
  IsSiegelParabolic p₂) : raoCocycle W p₁ p₂ = 1 := by
  have hp₁₂ := parabolic_mul hp₁ hp₂
  have hFp : ∀ {p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}, IsSiegelParabolic p →
      IsUnit p.toBlocks₁₁.det ∧ IsNormElement (kudlaBruhatDet p * p.toBlocks₁₁.det⁻¹) :=
    fun {p} hp ↦ by
      obtain ⟨ha, -, hb, heq⟩ := siegelParabolic_levi_decomp hp
      simpa only [Matrix.mul_one] using And.intro ha (kudlaBruhatDet_of_factorization
        (F := ⟨p.toBlocks₁₁, p.toBlocks₁₁⁻¹ * p.toBlocks₁₂, 0, 1, 0⟩) hp.1 ⟨Nat.zero_le m, ⟨ha, hb⟩,
          ⟨by simp, Matrix.isHermitian_zero⟩,
          by simpa [evalBruhatFactorization, partialWeyl_zero] using heq.symm⟩)
  obtain ⟨⟨ha₁, hn₁⟩, ⟨ha₂, hn₂⟩, ⟨-, hn₁₂⟩⟩ := (⟨hFp hp₁, hFp hp₂, hFp hp₁₂⟩ : _ ∧ _ ∧ _)
  have ha₁₂_eq : (p₁ * p₂).toBlocks₁₁ = p₁.toBlocks₁₁ * p₂.toBlocks₁₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks p₁, ← Matrix.fromBlocks_toBlocks p₂, hp₁.2, hp₂.2]
    simp [Matrix.fromBlocks_multiply]
  have hqnorm : IsNormElement (bruhatDetDefect p₁ p₂) := by
    convert isNormElement_mul hn₁₂ (isNormElement_inv (isNormElement_mul hn₁ hn₂)) using 1
    rw [bruhatDetDefect, ha₁₂_eq, Matrix.det_mul]
    simp only [mul_inv, inv_inv]
    exact ((by ring : _ = kudlaBruhatDet (p₁ * p₂) * ((kudlaBruhatDet p₁)⁻¹ *
      (kudlaBruhatDet p₂)⁻¹) * (p₁.toBlocks₁₁.det * p₁.toBlocks₁₁.det⁻¹) * (p₂.toBlocks₁₁.det *
      p₂.toBlocks₁₁.det⁻¹)).trans (by
      rw [mul_inv_cancel₀ ha₁.ne_zero, mul_inv_cancel₀ ha₂.ne_zero, mul_one, mul_one])).symm
  rcases hqnorm with ⟨z, hz, hzq⟩
  simp [raoCocycle, ← hzq, hW.2.1.2.2.2 z hz, (bruhatRank_eq_zero_iff hp₁.1).mpr hp₁,
    (bruhatRank_eq_zero_iff hp₂.1).mpr hp₂, (bruhatRank_eq_zero_iff hp₁₂.1).mpr hp₁₂]
private theorem map_neg_one_pow (f : E → Circle) (hf1 : f 1 = 1)
    (hfm : ∀ x y : E, IsFixedScalar x → IsFixedScalar y → x ≠ 0 → y ≠ 0 → f (x * y) = f x * f y) :
    ∀ k : ℕ, f ((-1 : E) ^ k) = f (-1) ^ k
  | 0 => by simp [hf1]
  | d + 1 => by
    rw [pow_succ, hfm _ _ (isFixedScalar_neg_one_pow d) isFixedScalar_neg_one (pow_ne_zero d
      (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr one_ne_zero), map_neg_one_pow f hf1 hfm d,
      pow_succ]
theorem raoCocycle_longestWeyl_self {W : LocalWeilInvariants n m E} (hW : IsAdmissibleWeilInvariants
  W) (hγsq : unitaryWeilFactor W ^ 2 = 1) : raoCocycle W (longestWeyl m E) (longestWeyl m E) =
  W.etaChar (-1) ^ (m * n) := by
  have hwU : IsSplitUnitary (longestWeyl m E) := isSplitUnitary_partialWeyl m m E
  have hnw := kudlaBruhatDet_of_factorization (F := ⟨1, 0, m, 1, 0⟩) hwU ⟨le_refl m,
    ⟨by simp, Matrix.isHermitian_zero⟩, ⟨by simp, Matrix.isHermitian_zero⟩,
    by simp [evalBruhatFactorization, longestWeyl]⟩
  have hnw2 := kudlaBruhatDet_of_factorization (F := ⟨-1, 0, 0, 1, 0⟩) (isSplitUnitary_mul hwU hwU)
    ⟨Nat.zero_le m, ⟨negOne_det_unit m E, Matrix.isHermitian_zero⟩,
      ⟨by simp, Matrix.isHermitian_zero⟩, by simp [evalBruhatFactorization, longestWeyl_mul_self]⟩
  simp only [Matrix.mul_one, Matrix.det_one, inv_one, Matrix.det_neg, Fintype.card_fin] at hnw hnw2
  have hqnorm : IsNormElement (bruhatDetDefect (longestWeyl m E) (longestWeyl m E) *
      ((-1 : E) ^ m)⁻¹) := by
    convert isNormElement_mul hnw2 (isNormElement_inv (isNormElement_mul hnw hnw)) using 1
    simpa only [bruhatDetDefect] using by ring
  rcases hqnorm with ⟨z, hz, hzq⟩
  have hpm0 : (-1 : E) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  have hη_eq : W.etaChar (bruhatDetDefect (longestWeyl m E) (longestWeyl m E)) =
      W.etaChar (-1) ^ m := by
    rw [(by rw [hzq, mul_assoc, inv_mul_cancel₀ hpm0, mul_one] : bruhatDetDefect (longestWeyl m E)
      (longestWeyl m E) = quadNorm z * (-1 : E) ^ m), hW.2.1.2.1 _ _ (star_quadNorm z)
      (isFixedScalar_neg_one_pow m) (quadNorm_ne_zero hz) hpm0, hW.2.1.2.2.2 z hz, one_mul,
      map_neg_one_pow W.etaChar hW.2.1.1 hW.2.1.2.1 m]
  have hbase_sq : (unitaryWeilFactor W ^ n * W.etaChar W.dualPair.hermitianGram.det) ^ 2 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hγsq, one_pow, hW.2.1.2.2.1 _
      (isFixedScalar_det_of_isHermitian hW.1.2.2.2.1.1) hW.1.2.2.2.1.2.ne_zero, mul_one]
  simp only [raoCocycle, hη_eq, ← pow_mul, bruhatRank_longestWeyl, (longestWeyl_mul_self m E).symm ▸
    (bruhatRank_eq_zero_iff (parabolic_levi (negOne_det_unit m E)).1).mpr (parabolic_levi
    (negOne_det_unit m E)), Nat.cast_zero, sub_zero, (by omega : ((m : ℤ) + (m : ℤ)) = ((2 * m : ℕ)
    : ℤ)), zpow_natCast, pow_mul _ 2 m, hbase_sq, one_pow, mul_one]
end RaoCocycleTheory
/-- Kudla parameters. -/ structure KudlaSplittingParameters (n m : ℕ) (E : Type*) where
  /-- Local Weil invariants. -/ weilInvariants : LocalWeilInvariants n m E
  /-- Splitting character. -/ splittingChar : E → Circle
@[scoped ext] theorem KudlaSplittingParameters.ext {n m : ℕ} {E : Type*} : ∀ {K₁ K₂ :
    KudlaSplittingParameters n m E}, K₁.weilInvariants = K₂.weilInvariants →
    K₁.splittingChar = K₂.splittingChar → K₁ = K₂ | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Contragredient tuple. -/ noncomputable def contragredientKudlaParameters {n m : ℕ} {E : Type*}
  (K : KudlaSplittingParameters n m E) : KudlaSplittingParameters n m E :=
  ⟨⟨K.weilInvariants.dualPair, K.weilInvariants.etaChar, K.weilInvariants.hilbertSymbol,
  K.weilInvariants.weilBase⁻¹, fun x ↦ (K.weilInvariants.weilScale x)⁻¹⟩, fun z ↦ (K.splittingChar
  z)⁻¹⟩
/-- Orthogonal-sum tuple. -/ noncomputable def orthSumKudlaParameters {n₁ n₂ m : ℕ} {E : Type*}
  [Field E] (K₁ : KudlaSplittingParameters n₁ m E) (K₂ : KudlaSplittingParameters n₂ m E) :
  KudlaSplittingParameters (n₁ + n₂) m E := ⟨⟨⟨K₁.weilInvariants.dualPair.skewGen, hermitianOrthSum
  K₁.weilInvariants.dualPair.hermitianGram K₂.weilInvariants.dualPair.hermitianGram,
  K₁.weilInvariants.dualPair.skewGram⟩, K₁.weilInvariants.etaChar, K₁.weilInvariants.hilbertSymbol,
  K₁.weilInvariants.weilBase, K₁.weilInvariants.weilScale⟩, fun z ↦ K₁.splittingChar z *
  K₂.splittingChar z⟩
/-- Sign automorphism. -/ def negSkewAutomorphism {m : ℕ} {E : Type*} [Field E] (g : Matrix (Fin m ⊕
  Fin m) (Fin m ⊕ Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks
  g.toBlocks₁₁ (-g.toBlocks₁₂) (-g.toBlocks₂₁) g.toBlocks₂₂
private theorem negSkew_mul {m : ℕ} {E : Type*} [Field E] (g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕
  Fin m) E) : negSkewAutomorphism (g₁ * g₂) = negSkewAutomorphism g₁ * negSkewAutomorphism g₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks g₁, ← Matrix.fromBlocks_toBlocks g₂]
  rw [negSkewAutomorphism, negSkewAutomorphism, negSkewAutomorphism, Matrix.fromBlocks_multiply]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj, Matrix.neg_mul, Matrix.mul_neg]
  exact ⟨by simp, by abel, by abel, by simp⟩
section KudlaSplittingTheory
variable {n m : ℕ} {E : Type*} [Field E] [StarRing E]
/-- Kudla parity. -/ def IsKudlaSplittingCharacter (n : ℕ) (η χ : E → Circle) : Prop := χ 1 = 1 ∧ (∀
  z₁ z₂ : E, z₁ ≠ 0 → z₂ ≠ 0 → χ (z₁ * z₂) = χ z₁ * χ z₂) ∧ (∀ x : E, IsFixedScalar x → x ≠ 0 → χ x
  = η x ^ n)
/-- Admissible Kudla tuple. -/ def IsAdmissibleKudlaParams (K : KudlaSplittingParameters n m E) :
  Prop := IsAdmissibleWeilInvariants K.weilInvariants ∧ IsKudlaSplittingCharacter n
  K.weilInvariants.etaChar K.splittingChar
theorem IsAdmissibleKudlaParams.splitting_spec {K : KudlaSplittingParameters n m E} (hK :
  IsAdmissibleKudlaParams K) : 2 ≤ n ∧ 1 ≤ m ∧ K.weilInvariants.dualPair.hermitianGram.IsHermitian ∧
  K.splittingChar 1 = 1 ∧ (∀ z₁ z₂ : E, z₁ ≠ 0 → z₂ ≠ 0 → K.splittingChar (z₁ * z₂) =
  K.splittingChar z₁ * K.splittingChar z₂) := ⟨hK.1.1.1, hK.1.1.2.1, hK.1.1.2.2.2.1.1, hK.2.1,
  hK.2.2.1⟩
theorem splittingChar_quadNorm {η χ : E → Circle} (hη : IsLocalQuadraticChar η) (hχ :
  IsKudlaSplittingCharacter n η χ) {z : E} (hz : z ≠ 0) : χ (quadNorm z) = 1 := by
  rw [hχ.2.2 (quadNorm z) (star_quadNorm z) (quadNorm_ne_zero hz), hη.2.2.2 z hz, one_pow]
/-- Kudla splitting map. -/ noncomputable def kudlaSplittingMap (K : KudlaSplittingParameters n m E)
  (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Circle := K.splittingChar (kudlaBruhatDet g) *
  (unitaryWeilFactor K.weilInvariants ^ n) ^ (-(bruhatRank g : ℤ)) * hermitianCellSign
  K.weilInvariants g
private theorem eval_kudlaSplitting_normTrivial {K : KudlaSplittingParameters n m E} (hχmul : ∀ z₁
  z₂ : E, z₁ ≠ 0 → z₂ ≠ 0 → K.splittingChar (z₁ * z₂) = K.splittingChar z₁ * K.splittingChar z₂)
  (hχnorm : ∀ z : E, z ≠ 0 → K.splittingChar (quadNorm z) = 1) {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕
  Fin m) E} {F : BruhatCellFactorization m E} (hg : IsSplitUnitary g) (hF : IsBruhatFactorization g
  F) : kudlaSplittingMap K g = K.splittingChar (F.leftLevi * F.rightLevi).det * (unitaryWeilFactor
  K.weilInvariants ^ n) ^ (-(F.cellRank : ℤ)) * K.weilInvariants.etaChar
  K.weilInvariants.dualPair.hermitianGram.det ^ F.cellRank := by
  rcases kudlaBruhatDet_of_factorization hg hF with ⟨z, hz, hzq⟩
  have hdet0 : (F.leftLevi * F.rightLevi).det ≠ 0 :=
    (Matrix.det_mul F.leftLevi F.rightLevi).symm ▸ mul_ne_zero hF.2.1.1.ne_zero hF.2.2.1.1.ne_zero
  rw [kudlaSplittingMap, hermitianCellSign, (by rw [hzq, mul_assoc, inv_mul_cancel₀ hdet0, mul_one]
    : kudlaBruhatDet g = quadNorm z * (F.leftLevi * F.rightLevi).det), hχmul _ _ (quadNorm_ne_zero
    hz) hdet0, hχnorm z hz, one_mul, bruhatFactorization_cellRank_eq hF]
theorem kudlaSplittingMap_of_factorization {K : KudlaSplittingParameters n m E} (hK :
  IsAdmissibleKudlaParams K) {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} {F :
  BruhatCellFactorization m E} (hg : IsSplitUnitary g) (hF : IsBruhatFactorization g F) :
  kudlaSplittingMap K g = K.splittingChar (F.leftLevi * F.rightLevi).det * (unitaryWeilFactor
  K.weilInvariants ^ n) ^ (-(F.cellRank : ℤ)) * K.weilInvariants.etaChar
  K.weilInvariants.dualPair.hermitianGram.det ^ F.cellRank := eval_kudlaSplitting_normTrivial
  hK.2.2.1 (fun _ hz ↦ splittingChar_quadNorm hK.1.2.1 hK.2 hz) hg hF
theorem kudlaSplittingMap_one {K : KudlaSplittingParameters n m E} (hK : IsAdmissibleKudlaParams K)
  : kudlaSplittingMap K 1 = 1 := by
  simpa [hK.2.1] using kudlaSplittingMap_of_factorization (F := ⟨1, 0, 0, 1, 0⟩) hK
    (isSplitUnitary_one m E) ⟨Nat.zero_le m, ⟨by simp, Matrix.isHermitian_zero⟩,
      ⟨by simp, Matrix.isHermitian_zero⟩, by simp [evalBruhatFactorization]⟩
theorem kudlaSplittingMap_mul {K : KudlaSplittingParameters n m E} (hK : IsAdmissibleKudlaParams K)
  {g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (h₁ : IsSplitUnitary g₁) (h₂ : IsSplitUnitary
  g₂) : kudlaSplittingMap K (g₁ * g₂) = kudlaSplittingMap K g₁ * kudlaSplittingMap K g₂ * raoCocycle
  K.weilInvariants g₁ g₂ := by
  have hx₁₂0 := mul_ne_zero (kudlaBruhatDet_ne_zero g₁) (kudlaBruhatDet_ne_zero g₂)
  have hχ_mul : K.splittingChar (kudlaBruhatDet (g₁ * g₂)) = K.splittingChar (kudlaBruhatDet g₁) *
      K.splittingChar (kudlaBruhatDet g₂) * K.weilInvariants.etaChar (bruhatDetDefect g₁ g₂) ^ n :=
    by rw [(by rw [bruhatDetDefect, mul_comm (kudlaBruhatDet (g₁ * g₂)), ← mul_assoc,
        mul_inv_cancel₀ hx₁₂0, one_mul] :
        kudlaBruhatDet (g₁ * g₂) = kudlaBruhatDet g₁ * kudlaBruhatDet g₂ * bruhatDetDefect g₁ g₂),
      hK.2.2.1 _ _ hx₁₂0 (bruhatDetDefect_ne_zero g₁ g₂),
      hK.2.2.1 _ _ (kudlaBruhatDet_ne_zero g₁) (kudlaBruhatDet_ne_zero g₂),
      hK.2.2.2 _ (isFixedScalar_bruhatDetDefect h₁ h₂) (bruhatDetDefect_ne_zero g₁ g₂)]
  have hε_inv : K.weilInvariants.etaChar K.weilInvariants.dualPair.hermitianGram.det =
      (K.weilInvariants.etaChar K.weilInvariants.dualPair.hermitianGram.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← sq]
      exact hK.1.2.1.2.2.1 _ (isFixedScalar_det_of_isHermitian hK.1.1.2.2.2.1.1)
        hK.1.1.2.2.2.1.2.ne_zero)
  have hε_zpow : ∀ r : ℕ, K.weilInvariants.etaChar K.weilInvariants.dualPair.hermitianGram.det ^ r =
      K.weilInvariants.etaChar K.weilInvariants.dualPair.hermitianGram.det ^ (-(r : ℤ)) :=
    fun r ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow, ← hε_inv]
  rw [kudlaSplittingMap, kudlaSplittingMap, kudlaSplittingMap, raoCocycle, hermitianCellSign,
    hermitianCellSign, hermitianCellSign, hχ_mul, mul_zpow, hε_zpow (bruhatRank g₁), hε_zpow
    (bruhatRank g₂), hε_zpow (bruhatRank (g₁ * g₂))]
  generalize (bruhatRank g₁ : ℤ) = j₁, (bruhatRank g₂ : ℤ) = j₂, (bruhatRank (g₁ * g₂) : ℤ) = j₁₂
  simp only [← (by ring : -j₁ + -j₂ + (j₁ + j₂ - j₁₂) = -j₁₂), zpow_add, mul_assoc, mul_left_comm,
    mul_comm]
theorem kudlaSplittingMap_siegelParabolic {K : KudlaSplittingParameters n m E} (hK :
  IsAdmissibleKudlaParams K) {a b : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) (hb :
  b.IsHermitian) : kudlaSplittingMap K (siegelLevi a * siegelUnipotent b) = K.splittingChar a.det :=
  by
  simpa using kudlaSplittingMap_of_factorization (F := ⟨a, b, 0, 1, 0⟩) hK
    (parabolic_mul (parabolic_levi ha) (parabolic_unip hb)).1
    ⟨Nat.zero_le m, ⟨ha, hb⟩, ⟨by simp, Matrix.isHermitian_zero⟩,
      by simp [evalBruhatFactorization, partialWeyl_zero]⟩
/-- Projective Weil map on a nontrivial complex module. -/ def IsProjectiveWeilMap {ℋ : Type*}
  [AddCommGroup ℋ] [Module ℂ ℋ] (W : LocalWeilInvariants n m E) (ω₀ : Matrix (Fin m ⊕ Fin m) (Fin m
  ⊕ Fin m) E → (ℋ →ₗ[ℂ] ℋ)) : Prop := Nontrivial ℋ ∧ ω₀ 1 = LinearMap.id ∧ ∀ g₁ g₂ : Matrix (Fin m ⊕
  Fin m) (Fin m ⊕ Fin m) E, IsSplitUnitary g₁ → IsSplitUnitary g₂ → ω₀ (g₁ * g₂) = (raoCocycle W g₁
  g₂ : ℂ) • (ω₀ g₁ ∘ₗ ω₀ g₂)
/-- Split Weil operator. -/ noncomputable def splitWeilOperator {ℋ : Type*} [AddCommGroup ℋ] [Module
  ℂ ℋ] (K : KudlaSplittingParameters n m E) (ω₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E → (ℋ
  →ₗ[ℂ] ℋ)) (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : ℋ →ₗ[ℂ] ℋ := (((kudlaSplittingMap K
  g)⁻¹ : Circle) : ℂ) • ω₀ g
theorem splitWeilOperator_hom {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ] {K :
  KudlaSplittingParameters n m E} (hK : IsAdmissibleKudlaParams K) {ω₀ : Matrix (Fin m ⊕ Fin m) (Fin
  m ⊕ Fin m) E → (ℋ →ₗ[ℂ] ℋ)} (hω : IsProjectiveWeilMap K.weilInvariants ω₀) : splitWeilOperator K
  ω₀ 1 = LinearMap.id ∧ ∀ g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E, IsSplitUnitary g₁ →
  IsSplitUnitary g₂ → splitWeilOperator K ω₀ (g₁ * g₂) = splitWeilOperator K ω₀ g₁ ∘ₗ
  splitWeilOperator K ω₀ g₂ := by
  refine ⟨by simp [splitWeilOperator, kudlaSplittingMap_one hK, hω.2.1], fun g₁ g₂ h₁ h₂ ↦ ?_⟩
  rw [splitWeilOperator, splitWeilOperator, splitWeilOperator, hω.2.2 g₁ g₂ h₁ h₂,
    kudlaSplittingMap_mul hK h₁ h₂, smul_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  exact congrArg (· • (ω₀ g₁ ∘ₗ ω₀ g₂)) (by
    simpa only [Circle.coe_mul] using congrArg (fun u : Circle ↦ (u : ℂ))
      ((fun b₁ b₂ c : Circle ↦ by
        rw [mul_inv, mul_inv, (by ac_rfl : b₁⁻¹ * b₂⁻¹ * c⁻¹ * c = b₁⁻¹ * b₂⁻¹ * (c⁻¹ * c)),
          inv_mul_cancel, mul_one] :
        ∀ b₁ b₂ c : Circle, (b₁ * b₂ * c)⁻¹ * c = b₁⁻¹ * b₂⁻¹) _ _ _))
/-- Determinant twist. -/ noncomputable def twistKudlaByDet (K : KudlaSplittingParameters n m E) (μ
  : E → Circle) : KudlaSplittingParameters n m E := by
  classical
  exact ⟨K.weilInvariants, fun z ↦ if z = 0 then 1 else K.splittingChar z * μ (z * (star z)⁻¹)⟩
/-- Norm-one character. -/ def IsNormOneCharacter (μ : E → Circle) : Prop := μ 1 = 1 ∧ ∀ u₁ u₂ : E,
  quadNorm u₁ = 1 → quadNorm u₂ = 1 → μ (u₁ * u₂) = μ u₁ * μ u₂
theorem kudlaSplittingMap_twistByDet {K : KudlaSplittingParameters n m E} (hK :
  IsAdmissibleKudlaParams K) {μ : E → Circle} (hμ : IsNormOneCharacter μ) : IsAdmissibleKudlaParams
  (twistKudlaByDet K μ) ∧ ∀ g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E, IsSplitUnitary g →
  kudlaSplittingMap (twistKudlaByDet K μ) g = μ g.det * kudlaSplittingMap K g := by
  classical
  have hqn_ratio : ∀ z : E, z ≠ 0 → quadNorm (z * (star z)⁻¹) = 1 := fun z hz ↦ by
    rw [quadNorm, star_mul, star_inv_eq, star_star, (by ring : z * (star z)⁻¹ * (z⁻¹ * star z) = (z
      * z⁻¹) * ((star z)⁻¹ * star z)), mul_inv_cancel₀ hz, inv_mul_cancel₀ (star_ne_zero.mpr hz),
      mul_one]
  refine ⟨⟨hK.1, by simp [twistKudlaByDet, hK.2.1, hμ.1], fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun x hx hx0 ↦ by
      simp only [twistKudlaByDet, hx0, ↓reduceIte]
      rw [hx, mul_inv_cancel₀ hx0, hμ.1, mul_one, hK.2.2.2 x hx hx0]⟩, fun g hg ↦ by
      simp only [kudlaSplittingMap, twistKudlaByDet, kudlaBruhatDet_ne_zero g, ↓reduceIte]
      rw [kudlaBruhatDet_mul_star_inv hg]
      ac_rfl⟩
  simp only [twistKudlaByDet, mul_ne_zero hz₁ hz₂, hz₁, hz₂, ↓reduceIte]
  rw [hK.2.2.1 z₁ z₂ hz₁ hz₂, star_mul, mul_inv, (by ring : z₁ * z₂ * ((star z₂)⁻¹ * (star z₁)⁻¹) =
    (z₁ * (star z₁)⁻¹) * (z₂ * (star z₂)⁻¹)), hμ.2 _ _ (hqn_ratio z₁ hz₁) (hqn_ratio z₂ hz₂)]
  ac_rfl
/-- Polarized Weil map. -/ noncomputable def polarizedProjectiveWeilMap
    (K : KudlaSplittingParameters n m E) (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) := ⟨⟨fun p ↦ (((kudlaSplittingMap K g : Circle) : ℂ) * p.1,
  ((kudlaSplittingMap (twistKudlaByDet K K.splittingChar) g : Circle) : ℂ) * p.2), fun x y ↦
  Prod.ext (mul_add _ x.1 y.1) (mul_add _ x.2 y.2)⟩, fun c x ↦
  Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm])⟩
theorem isProjectiveWeilMap_polarized {K : KudlaSplittingParameters n m E}
    (hK : IsAdmissibleKudlaParams K) :
    IsProjectiveWeilMap K.weilInvariants (polarizedProjectiveWeilMap K) := by
  have hK' : IsAdmissibleKudlaParams (twistKudlaByDet K K.splittingChar) :=
    (kudlaSplittingMap_twistByDet hK ⟨hK.2.1, fun u₁ u₂ hu₁ hu₂ ↦ hK.2.2.1 u₁ u₂
      (fun h0 ↦ by simp [quadNorm, h0] at hu₁) (fun h0 ↦ by simp [quadNorm, h0] at hu₂)⟩).1
  refine ⟨inferInstance, LinearMap.ext fun p ↦ Prod.ext (by simp [polarizedProjectiveWeilMap,
    kudlaSplittingMap_one hK]) (by simp [polarizedProjectiveWeilMap, kudlaSplittingMap_one hK']),
    fun g₁ g₂ h₁ h₂ ↦ LinearMap.ext fun p ↦ Prod.ext ?_ ?_⟩
  · simp [polarizedProjectiveWeilMap, kudlaSplittingMap_mul hK h₁ h₂, Circle.coe_mul]
    ring
  · simp [polarizedProjectiveWeilMap, kudlaSplittingMap_mul hK' h₁ h₂,
      show (twistKudlaByDet K K.splittingChar).weilInvariants = K.weilInvariants from rfl,
      Circle.coe_mul]
    ring
theorem kudlaSplittingMap_orthSum {n₁ n₂ : ℕ} {K₁ : KudlaSplittingParameters n₁ m E} {K₂ :
  KudlaSplittingParameters n₂ m E} (hK₁ : IsAdmissibleKudlaParams K₁) (hK₂ : IsAdmissibleKudlaParams
  K₂) (hη : K₂.weilInvariants.etaChar = K₁.weilInvariants.etaChar) (hγ : unitaryWeilFactor
  K₂.weilInvariants = unitaryWeilFactor K₁.weilInvariants) (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin
  m) E) : kudlaSplittingMap (orthSumKudlaParameters K₁ K₂) g = kudlaSplittingMap K₁ g *
  kudlaSplittingMap K₂ g := by
  unfold kudlaSplittingMap hermitianCellSign
  rw [show unitaryWeilFactor (orthSumKudlaParameters K₁ K₂).weilInvariants = unitaryWeilFactor
    K₁.weilInvariants from rfl, hγ, hη]
  dsimp only [orthSumKudlaParameters]
  rw [det_hermitianOrthSum, pow_add, mul_zpow, hK₁.1.2.1.2.1 _ _ (isFixedScalar_det_of_isHermitian
    hK₁.1.1.2.2.2.1.1) (isFixedScalar_det_of_isHermitian hK₂.1.1.2.2.2.1.1)
    hK₁.1.1.2.2.2.1.2.ne_zero hK₂.1.1.2.2.2.1.2.ne_zero, mul_pow]
  ac_rfl
theorem isAdmissibleKudla_contragredient {K : KudlaSplittingParameters n m E} (hK :
  IsAdmissibleKudlaParams K) : IsAdmissibleKudlaParams (contragredientKudlaParameters K) := by
  refine ⟨⟨hK.1.1, hK.1.2.1, hK.1.2.2.1, by simp [contragredientKudlaParameters, hK.1.2.2.2.1], fun
    a c ha hc ha0 hc0 ↦ by simp [contragredientKudlaParameters, hK.1.2.2.2.2.1 a c ha hc ha0 hc0],
    fun a b ha hb ha0 hb0 ↦ ?_, by simp [contragredientKudlaParameters, inv_pow, ← mul_inv,
    hK.1.2.2.2.2.2.2]⟩, by simp [contragredientKudlaParameters, hK.2.1], fun z₁ z₂ hz₁ hz₂ ↦ by simp
    [contragredientKudlaParameters, hK.2.2.1 z₁ z₂ hz₁ hz₂, mul_comm], fun x hx hx0 ↦ ?_⟩
  · have hsq := sq (K.weilInvariants.hilbertSymbol a b) ▸
      hilbertSymbol_sq_eq_one hK.1.2.2.1 hK.1.2.2.2 ha hb ha0 hb0
    dsimp only [contragredientKudlaParameters]
    rw [← inv_eq_of_mul_eq_one_right hsq, ← hK.1.2.2.2.2.2.1 a b ha hb ha0 hb0, mul_inv, mul_inv,
      inv_inv]
  · have hsq := sq (K.weilInvariants.etaChar x) ▸ hK.1.2.1.2.2.1 x hx hx0
    dsimp only [contragredientKudlaParameters]
    rw [hK.2.2.2 x hx hx0, ← inv_pow, inv_eq_of_mul_eq_one_right hsq]
private theorem unitary_negSkew {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hg : IsSplitUnitary
  g) : IsSplitUnitary (negSkewAutomorphism g) := by
  have hH : (negSkewAutomorphism g)ᴴ = negSkewAutomorphism gᴴ := by
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks g]
    simp [negSkewAutomorphism, Matrix.fromBlocks_conjTranspose]
  have h := congrArg negSkewAutomorphism hg
  rw [negSkew_mul, negSkew_mul, show negSkewAutomorphism (splitSkewMatrix m E) = -splitSkewMatrix m
    E by simp [negSkewAutomorphism, splitSkewMatrix, Matrix.fromBlocks_neg], ← hH] at h
  simpa only [IsSplitUnitary, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h
theorem kudlaSplittingMap_doubling_cancel {K : KudlaSplittingParameters n m E} (hK :
  IsAdmissibleKudlaParams K) {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hg : IsSplitUnitary g)
  : kudlaSplittingMap K g * (K.splittingChar (-1) ^ bruhatRank g * kudlaSplittingMap
  (contragredientKudlaParameters K) (negSkewAutomorphism g)) = 1 := by
  obtain ⟨F, hF⟩ := exists_bruhatFactorization hg
  have hr_eq : F.cellRank = bruhatRank g := bruhatFactorization_cellRank_eq hF
  rcases hF with ⟨hr, hL, hR, heval⟩
  obtain ⟨hP2, hPH, hQH, hPQ, hQP, hQ2⟩ := proj_props m F.cellRank E
  have hPQ1 : projFirst m F.cellRank E + projComp m F.cellRank E = 1 := add_sub_cancel _ _
  set P := projFirst m F.cellRank E
  set Q := projComp m F.cellRank E
  set J_r : Matrix (Fin m) (Fin m) E := Q - P
  have hJr_sq : J_r * J_r = 1 := by
    rw [show J_r = Q - P from rfl, sub_mul, mul_sub, mul_sub, hQ2, hQP, hPQ, hP2, sub_zero,
      zero_sub, sub_neg_eq_add, add_comm, hPQ1]
  have hJr_unit : IsUnit J_r.det :=
    isUnit_iff_exists_inv.mpr ⟨J_r.det, by rw [← Matrix.det_mul, hJr_sq, Matrix.det_one]⟩
  have hJr_H : J_rᴴ = J_r := by rw [show J_r = Q - P from rfl, Matrix.conjTranspose_sub, hQH, hPH]
  have hJr_inv : J_r⁻¹ = J_r := mat_inv_of_mul_one hJr_unit hJr_sq
  have hJr_det : J_r.det = (-1 : E) ^ F.cellRank := by
    simpa [J_r, Q, P, sub_eq_add_neg] using det_signedProj hr (-1 : E)
  set F_neg : BruhatCellFactorization m E := ⟨F.leftLevi * J_r, -(J_r * F.leftUnip * J_r),
    F.cellRank, F.rightLevi, -F.rightUnip⟩
  have hF_neg : IsBruhatFactorization (negSkewAutomorphism g) F_neg := by
    refine ⟨hr, ⟨(Matrix.det_mul F.leftLevi J_r).symm ▸ hL.1.mul hJr_unit, Matrix.IsHermitian.neg
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJr_H,
        hL.2.eq, Matrix.mul_assoc])⟩, ⟨hR.1, hR.2.neg⟩, ?_⟩
    have hnw : negSkewAutomorphism (partialWeyl m F.cellRank E) =
        siegelLevi J_r * partialWeyl m F.cellRank E := by
      rw [negSkewAutomorphism, siegelLevi, partialWeyl, hJr_inv, hJr_H, Matrix.fromBlocks_multiply]
      simp [P, (by rw [show J_r = Q - P from rfl, show 1 - P = Q from rfl, sub_mul, hQ2, hPQ,
        sub_zero] : J_r * (1 - P) = 1 - P), (by rw [show J_r = Q - P from rfl, sub_mul, hQP, hP2,
        zero_sub] : J_r * P = -P)]
    have hcomm : siegelUnipotent (-F.leftUnip) * siegelLevi J_r =
        siegelLevi J_r * siegelUnipotent (-(J_r * F.leftUnip * J_r)) := by
      rw [siegelUnipotent, siegelLevi, siegelUnipotent, hJr_inv, hJr_H, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
      exact ⟨by simp, by simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
        Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hJr_sq, Matrix.one_mul],
        by simp, by simp⟩
    rw [← heval, evalBruhatFactorization, evalBruhatFactorization]
    dsimp only [F_neg]
    rw [negSkew_mul, negSkew_mul, negSkew_mul, negSkew_mul, hnw, ← siegelLevi_mul hL.1 hJr_unit]
    simp only [negSkewAutomorphism, siegelLevi, siegelUnipotent, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      neg_zero]
    simpa only [siegelLevi, siegelUnipotent, Matrix.mul_assoc] using congrArg
      (fun M ↦ M * partialWeyl m F.cellRank E * siegelLevi F.rightLevi *
        siegelUnipotent (-F.rightUnip))
      (by rw [hcomm, ← Matrix.mul_assoc (siegelLevi F.leftLevi)] :
        siegelLevi F.leftLevi * (siegelUnipotent (-F.leftUnip) * siegelLevi J_r) =
          siegelLevi F.leftLevi * siegelLevi J_r * siegelUnipotent (-(J_r * F.leftUnip * J_r))).symm
  rw [kudlaSplittingMap_of_factorization hK hg ⟨hr, hL, hR, heval⟩,
    kudlaSplittingMap_of_factorization (isAdmissibleKudla_contragredient hK) (unitary_negSkew hg)
    hF_neg, ← hr_eq]
  dsimp only [F_neg, contragredientKudlaParameters, unitaryWeilFactor]
  rw [show (F.leftLevi * J_r * F.rightLevi).det =
      (F.leftLevi * F.rightLevi).det * (-1 : E) ^ F.cellRank by
      simpa only [Matrix.det_mul, hJr_det] using by ring,
    hK.2.2.1 _ _ ((Matrix.det_mul F.leftLevi F.rightLevi).symm ▸
      mul_ne_zero hL.1.ne_zero hR.1.ne_zero) (pow_ne_zero F.cellRank (neg_ne_zero.mpr one_ne_zero)),
    map_neg_one_pow K.splittingChar hK.2.1 (fun x y _ _ ↦ hK.2.2.1 x y) F.cellRank, inv_pow,
    inv_zpow, mul_inv (K.splittingChar (F.leftLevi * F.rightLevi).det),
    ((fun a b c d : Circle ↦ by ac_rfl) : ∀ a b c d : Circle,
      a * c * d * (b * (a⁻¹ * b⁻¹ * c⁻¹ * d)) = (a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) * (d * d)),
    mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul, one_mul, ← sq, ← pow_mul,
    mul_comm F.cellRank 2, pow_mul, hK.1.2.1.2.2.1 _
      (isFixedScalar_det_of_isHermitian hK.1.1.2.2.2.1.1) hK.1.1.2.2.2.1.2.ne_zero, one_pow]
/-- Unramified tuple. -/ def IsUnramifiedKudla (isInt : E → Prop) (K : KudlaSplittingParameters n m
  E) : Prop := (∀ u : E, u ≠ 0 → isInt u → isInt u⁻¹ → K.splittingChar u = 1) ∧ unitaryWeilFactor
  K.weilInvariants = 1 ∧ K.weilInvariants.etaChar K.weilInvariants.dualPair.hermitianGram.det = 1
theorem kudlaSplittingMap_unramified_eq_one {isInt : E → Prop} {K : KudlaSplittingParameters n m E}
  (hK : IsAdmissibleKudlaParams K) (hunr : IsUnramifiedKudla isInt K) {k : Matrix (Fin m ⊕ Fin m)
  (Fin m ⊕ Fin m) E} {F : BruhatCellFactorization m E} (hk : IsSplitUnitary k) (hF :
  IsBruhatFactorization k F) (hint : isInt (F.leftLevi * F.rightLevi).det ∧ isInt ((F.leftLevi *
  F.rightLevi).det)⁻¹) : kudlaSplittingMap K k = 1 := by
  rw [kudlaSplittingMap_of_factorization hK hk hF, hunr.1 _ ((Matrix.det_mul F.leftLevi
    F.rightLevi).symm ▸ mul_ne_zero hF.2.1.1.ne_zero hF.2.2.1.1.ne_zero) hint.1 hint.2, hunr.2.1,
    hunr.2.2]
  simp
end KudlaSplittingTheory
/-- Adelic family. -/ structure AdelicSplittingFamily (Place : Type*) (n m : ℕ) (E : Type*) where
  /-- Global Hermitian dual pair. -/ globalDualPair : HermitianDualPair n m E
  /-- Local Kudla parameters. -/ localParams : Place → KudlaSplittingParameters n m E
section GlobalReciprocity
variable {Place : Type*} {n m : ℕ} {E : Type*} [Field E] [StarRing E]
/-- Global reciprocity. -/ def IsGlobalReciprocityFamily (S : Finset Place) (A :
  AdelicSplittingFamily Place n m E) : Prop := (∀ v ∈ S, IsAdmissibleKudlaParams (A.localParams v) ∧
  (A.localParams v).weilInvariants.dualPair = A.globalDualPair) ∧ (∀ a b : E, IsFixedScalar a →
  IsFixedScalar b → a ≠ 0 → b ≠ 0 → (∏ v ∈ S, (A.localParams v).weilInvariants.hilbertSymbol a b) =
  1) ∧ (∏ v ∈ S, unitaryWeilFactor (A.localParams v).weilInvariants) = 1 ∧ (∀ z : E, z ≠ 0 → (∏ v ∈
  S, (A.localParams v).splittingChar z) = 1)
theorem global_etaChar_prod_eq_one {S : Finset Place} {A : AdelicSplittingFamily Place n m E} (hA :
  IsGlobalReciprocityFamily S A) (hδ : IsSkewGenerator A.globalDualPair.skewGen) {x : E} (hx :
  IsFixedScalar x) (hx0 : x ≠ 0) : (∏ v ∈ S, (A.localParams v).weilInvariants.etaChar x) = 1 := by
  rw [show (∏ v ∈ S, (A.localParams v).weilInvariants.etaChar x) =
      ∏ v ∈ S, (A.localParams v).weilInvariants.hilbertSymbol (A.globalDualPair.skewGen ^ 2) x from
    Finset.prod_congr rfl fun v hv ↦ by
      simpa [(hA.1 v hv).2] using ((hA.1 v hv).1.1.2.2.1.2.2.2 x hx hx0).symm]
  exact hA.2.1 _ x (isFixedScalar_sq_of_skew hδ) hx (pow_ne_zero 2 hδ.1) hx0
theorem global_kudlaSplitting_prod_eq_one {S : Finset Place} {A : AdelicSplittingFamily Place n m E}
  (hA : IsGlobalReciprocityFamily S A) (hDP : IsSplitUnitaryDualPair A.globalDualPair) {γ : Matrix
  (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hγ : IsSplitUnitary γ) : (∏ v ∈ S, kudlaSplittingMap
  (A.localParams v) γ) = 1 := by
  obtain ⟨F, hF⟩ := exists_bruhatFactorization hγ
  have hdet0 : (F.leftLevi * F.rightLevi).det ≠ 0 := (Matrix.det_mul F.leftLevi F.rightLevi).symm ▸
    mul_ne_zero hF.2.1.1.ne_zero hF.2.2.1.1.ne_zero
  rw [Finset.prod_congr rfl fun v hv ↦ (kudlaSplittingMap_of_factorization (hA.1 v hv).1 hγ
    hF).trans (by rw [(hA.1 v hv).2, zpow_neg, zpow_natCast]), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow, Finset.prod_pow,
    Finset.prod_pow, hA.2.2.2 _ hdet0, hA.2.2.1, global_etaChar_prod_eq_one hA hDP.2.2.1
    (isFixedScalar_det_of_isHermitian hDP.2.2.2.1.1) hDP.2.2.2.1.2.ne_zero, one_pow, one_pow,
    inv_one, mul_one, mul_one]
theorem global_raoCocycle_prod_eq_one {S : Finset Place} {A : AdelicSplittingFamily Place n m E} (hA
  : IsGlobalReciprocityFamily S A) (hDP : IsSplitUnitaryDualPair A.globalDualPair) {γ₁ γ₂ : Matrix
  (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (h₁ : IsSplitUnitary γ₁) (h₂ : IsSplitUnitary γ₂) : (∏ v ∈ S,
  raoCocycle (A.localParams v).weilInvariants γ₁ γ₂) = 1 := by
  have hcan : ∀ b₁ b₂ c : Circle, (b₁ * b₂ * c) * b₁⁻¹ * b₂⁻¹ = c := fun b₁ b₂ c ↦ by
    rw [(by ac_rfl : (b₁ * b₂ * c) * b₁⁻¹ * b₂⁻¹ = c * (b₁ * b₁⁻¹) * (b₂ * b₂⁻¹)), mul_inv_cancel,
      mul_inv_cancel, mul_one, mul_one]
  have hrel : ∀ v ∈ S, raoCocycle (A.localParams v).weilInvariants γ₁ γ₂ = kudlaSplittingMap
    (A.localParams v) (γ₁ * γ₂) * (kudlaSplittingMap (A.localParams v) γ₁)⁻¹ * (kudlaSplittingMap
    (A.localParams v) γ₂)⁻¹ := fun v hv ↦ by rw [kudlaSplittingMap_mul (hA.1 v hv).1 h₁ h₂, hcan]
  rw [Finset.prod_congr rfl hrel, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib, global_kudlaSplitting_prod_eq_one hA hDP
    (isSplitUnitary_mul h₁ h₂), global_kudlaSplitting_prod_eq_one hA hDP h₁,
    global_kudlaSplitting_prod_eq_one hA hDP h₂, inv_one, mul_one, mul_one]
end GlobalReciprocity
/-- Sign char. -/ noncomputable def archimedeanEta (z : ℂ) : Circle := if z.re < 0 then -1 else 1
/-- Hilbert sym. -/ noncomputable def archimedeanHilbert (a b : ℂ) : Circle :=
  if a.re < 0 ∧ b.re < 0 then -1 else 1
/-- Weil base. -/ noncomputable def archimedeanWeilBase : Circle := Circle.exp (Real.pi * (4 : ℝ)⁻¹)
/-- Weil scale. -/ noncomputable def archimedeanWeilScale (a : ℂ) : Circle :=
  if a.re < 0 then Circle.exp (-(Real.pi * (2 : ℝ)⁻¹)) else 1
/-- Unit-circle phase. -/ noncomputable def archimedeanUnitPhase (z : ℂ) : Circle := if hz : z = 0
  then 1 else ⟨z * ((‖z‖ : ℂ))⁻¹, mem_sphere_zero_iff_norm.mpr (by
    simpa only [norm_mul, norm_inv, Complex.norm_real, norm_norm] using
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz))⟩
/-- Signature `(1, 1)` pair. -/ noncomputable def archimedeanDualPairRankTwo :
  HermitianDualPair 2 2 ℂ := ⟨Complex.I, Matrix.diagonal (fun i : Fin 2 ↦ if i.val = 0 then 1
  else -1), splitSkewMatrix 2 ℂ⟩
/-- Rank-`(3, 2)` pair. -/ noncomputable def archimedeanDualPairRankThree : HermitianDualPair 3 2 ℂ
  := ⟨Complex.I, 1, splitSkewMatrix 2 ℂ⟩
/-- Rank-`(3, 1)` pair. -/ noncomputable def archimedeanDualPairThreeOne : HermitianDualPair 3 1 ℂ
  := ⟨Complex.I, 1, splitSkewMatrix 1 ℂ⟩
/-- Big-cell. -/ def bigCellFactorizationRankTwo : BruhatCellFactorization 2 ℂ := ⟨1, 0, 2, 1, 0⟩
/-- Rank-`3` cell. -/ def partialCellFactorizationRankThree : BruhatCellFactorization 3 ℂ :=
  ⟨(2 : ℂ) • 1, 1, 1, (3 : ℂ) • 1, (2 : ℂ) • 1⟩
/-- Rank-`(2, 2)` Weil tuple. -/ noncomputable def archimedeanWeilInvariantsRankTwo :
  LocalWeilInvariants 2 2 ℂ := ⟨archimedeanDualPairRankTwo, archimedeanEta, archimedeanHilbert,
  archimedeanWeilBase, archimedeanWeilScale⟩
/-- Rank-`(3, 2)` Weil tuple. -/ noncomputable def archimedeanWeilInvariantsRankThree :
  LocalWeilInvariants 3 2 ℂ := ⟨archimedeanDualPairRankThree, archimedeanEta, archimedeanHilbert,
  archimedeanWeilBase, archimedeanWeilScale⟩
/-- Rank-`(3, 1)` Weil tuple. -/ noncomputable def archimedeanWeilInvariantsThreeOne :
  LocalWeilInvariants 3 1 ℂ := ⟨archimedeanDualPairThreeOne, archimedeanEta, archimedeanHilbert,
  archimedeanWeilBase, archimedeanWeilScale⟩
/-- Rank-`(2, 2)` Kudla tuple. -/ noncomputable def archimedeanKudlaParamsRankTwo :
  KudlaSplittingParameters 2 2 ℂ := ⟨archimedeanWeilInvariantsRankTwo,
  fun z ↦ archimedeanUnitPhase z ^ 2⟩
/-- Rank-`(3, 2)` Kudla tuple. -/ noncomputable def archimedeanKudlaParamsRankThree :
  KudlaSplittingParameters 3 2 ℂ := ⟨archimedeanWeilInvariantsRankThree,
  fun z ↦ archimedeanUnitPhase z ^ 3⟩
/-- Rank-`(3, 1)` Kudla tuple. -/ noncomputable def archimedeanKudlaParamsThreeOne :
  KudlaSplittingParameters 3 1 ℂ := ⟨archimedeanWeilInvariantsThreeOne,
  fun z ↦ archimedeanUnitPhase z ^ 3⟩
/-- Rank-`(2, 2)` projective Weil map. -/ noncomputable def archimedeanProjectiveWeilRankTwo :
  Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ → ((ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) :=
  polarizedProjectiveWeilMap archimedeanKudlaParamsRankTwo
/-- Rank-`(3, 2)` projective Weil map. -/ noncomputable def archimedeanProjectiveWeilRankThree :
  Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ → ((ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) :=
  polarizedProjectiveWeilMap archimedeanKudlaParamsRankThree
/-- Rank-`(2, 2)` adelic pair. -/ noncomputable def pairedAdelicFamilyRankTwo :
  AdelicSplittingFamily (Fin 2) 2 2 ℂ := ⟨archimedeanDualPairRankTwo, fun v ↦ if v.val = 0 then
  archimedeanKudlaParamsRankTwo else contragredientKudlaParameters archimedeanKudlaParamsRankTwo⟩
/-- Rank-`(3, 2)` adelic pair. -/ noncomputable def pairedAdelicFamilyRankThree :
  AdelicSplittingFamily (Fin 2) 3 2 ℂ := ⟨archimedeanDualPairRankThree, fun v ↦ if v.val = 0 then
  archimedeanKudlaParamsRankThree
  else contragredientKudlaParameters archimedeanKudlaParamsRankThree⟩
private theorem fixed_im_zero {x : ℂ} (hx : IsFixedScalar x) : x.im = 0 := Complex.conj_eq_iff_im.mp
  hx
private theorem fixed_re_ne_zero {x : ℂ} (hx : IsFixedScalar x) (hx0 : x ≠ 0) : x.re ≠ 0 :=
  fun hre ↦ hx0 (Complex.ext hre (fixed_im_zero hx))
private theorem fixed_mul_re {x y : ℂ} (hx : IsFixedScalar x) (hy : IsFixedScalar y) : (x * y).re =
  x.re * y.re := by simp [Complex.mul_re, fixed_im_zero hx, fixed_im_zero hy]
private theorem archimedeanUnitPhase_mul {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
  archimedeanUnitPhase (z₁ * z₂) = archimedeanUnitPhase z₁ * archimedeanUnitPhase z₂ := by
  simp only [archimedeanUnitPhase, hz₁, hz₂, mul_ne_zero hz₁ hz₂, ↓reduceDIte]
  refine Circle.ext (show z₁ * z₂ * ((‖z₁ * z₂‖ : ℂ))⁻¹ =
    z₁ * ((‖z₁‖ : ℂ))⁻¹ * (z₂ * ((‖z₂‖ : ℂ))⁻¹) by
    rw [norm_mul, Complex.ofReal_mul, mul_inv]
    ring)
private theorem archimedeanUnitPhase_eq_eta {x : ℂ} (hx : IsFixedScalar x) (hx0 : x ≠ 0) :
  archimedeanUnitPhase x = archimedeanEta x := by
  have hx_eq : x = (x.re : ℂ) := Complex.ext rfl (fixed_im_zero hx)
  simp only [archimedeanUnitPhase, archimedeanEta, hx0, ↓reduceDIte]
  rcases lt_or_gt_of_ne (fixed_re_ne_zero hx hx0) with hxn | hxp
  · simp only [hxn, ↓reduceIte]
    refine Circle.ext (show x * ((‖x‖ : ℂ))⁻¹ = -1 by
      rw [show (‖x‖ : ℂ) = -x by
        conv_lhs => rw [hx_eq]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hxn, Complex.ofReal_neg, ← hx_eq],
        inv_neg, mul_neg, mul_inv_cancel₀ hx0])
  · simp only [not_lt.mpr hxp.le, ↓reduceIte]
    refine Circle.ext (show x * ((‖x‖ : ℂ))⁻¹ = 1 by
      rw [show (‖x‖ : ℂ) = x by
        conv_lhs => rw [hx_eq]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxp, ← hx_eq], mul_inv_cancel₀ hx0])
theorem isLocalQuadraticChar_archimedeanEta : IsLocalQuadraticChar archimedeanEta :=
  ⟨by simp [archimedeanEta], fun x y hx hy hx0 hy0 ↦ by
    rw [← archimedeanUnitPhase_eq_eta (isFixedScalar_mul hx hy) (mul_ne_zero hx0 hy0), ←
      archimedeanUnitPhase_eq_eta hx hx0, ← archimedeanUnitPhase_eq_eta hy hy0,
      archimedeanUnitPhase_mul hx0 hy0], fun x _ _ ↦ Decidable.byCases
    (fun h : x.re < 0 ↦ by
      simpa only [archimedeanEta, h, ↓reduceIte] using Circle.ext (by norm_num))
    (fun h ↦ by simp [archimedeanEta, h]), fun z _ ↦ by simp [archimedeanEta, quadNorm,
    not_lt.mpr (add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im))]⟩
theorem isLocalHilbertSymbol_archimedean :
    IsLocalHilbertSymbol Complex.I archimedeanEta archimedeanHilbert :=
  ⟨fun a b _ _ ↦ by simp only [archimedeanHilbert, and_comm],
  fun a₁ a₂ b ha₁ ha₂ _ ha₁0 ha₂0 _ ↦ Decidable.byCases
    (fun hbr : b.re < 0 ↦ by simpa only [archimedeanHilbert, archimedeanEta, hbr, and_true] using
      isLocalQuadraticChar_archimedeanEta.2.1 a₁ a₂ ha₁ ha₂ ha₁0 ha₂0)
    (fun hbr ↦ by simp [archimedeanHilbert, hbr]), fun a _ _ ↦ ⟨Decidable.byCases
    (fun h : a.re < 0 ↦ by
      simpa only [archimedeanHilbert, h, and_self, ↓reduceIte] using Circle.ext (by norm_num))
    (fun h ↦ by simp [archimedeanHilbert, h]),
    ite_eq_right_iff.mpr fun hand ↦ by linarith [Complex.neg_re a, hand.1, hand.2]⟩,
  fun b _ _ ↦ by simp [archimedeanHilbert, archimedeanEta]⟩
theorem isLocalWeilIndex_archimedean : IsLocalWeilIndex archimedeanHilbert archimedeanWeilBase
  archimedeanWeilScale := by
  have hexp_neg_pi : Circle.exp (-Real.pi) = -1 := Circle.ext (by
    rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one])
  refine ⟨by simp [archimedeanWeilScale], fun a c ha hc _ hc0 ↦ ?_, fun a b ha hb ha0 hb0 ↦ ?_, ?_⟩
  · have hc2_re : 0 < (c ^ 2).re := (sq c ▸ fixed_mul_re hc hc) ▸ mul_self_pos.mpr (fixed_re_ne_zero
      hc hc0)
    unfold archimedeanWeilScale
    rw [fixed_mul_re ha (sq c ▸ isFixedScalar_mul hc hc)]
    exact Decidable.byCases (fun hneg : a.re < 0 ↦ by simp [hneg, mul_neg_of_neg_of_pos hneg
      hc2_re]) (fun hneg ↦ by simp [hneg, not_lt.mpr (mul_nonneg (not_lt.mp hneg) hc2_re.le)])
  · unfold archimedeanWeilScale archimedeanHilbert
    rw [fixed_mul_re ha hb]
    rcases lt_or_gt_of_ne (fixed_re_ne_zero ha ha0) with hna | hpa
    · rcases lt_or_gt_of_ne (fixed_re_ne_zero hb hb0) with hnb | hpb
      · simp only [hna, hnb, not_lt.mpr (mul_pos_of_neg_of_neg hna hnb).le, and_self, ↓reduceIte,
        inv_one, mul_one, ← Circle.exp_add, (by ring : -(Real.pi * (2 : ℝ)⁻¹) + -(Real.pi * (2 :
        ℝ)⁻¹) = -Real.pi), hexp_neg_pi]
      · simp [hna, not_lt.mpr hpb.le, mul_neg_of_neg_of_pos hna hpb]
    · rcases lt_or_gt_of_ne (fixed_re_ne_zero hb hb0) with hnb | hpb
      · simp [not_lt.mpr hpa.le, hnb, mul_neg_of_pos_of_neg hpa hnb]
      · simp [not_lt.mpr hpa.le, not_lt.mpr hpb.le, not_lt.mpr (mul_pos hpa hpb).le]
  · simp only [archimedeanWeilBase, archimedeanWeilScale, show (-1 : ℂ).re < 0 by norm_num,
    ↓reduceIte, sq, ← Circle.exp_add]
    rw [(by ring : Real.pi * (4 : ℝ)⁻¹ + Real.pi * (4 : ℝ)⁻¹ + -(Real.pi * (2 : ℝ)⁻¹) = 0),
      Circle.exp_zero]
theorem isKudlaSplittingCharacter_archimedeanPow (n : ℕ) : IsKudlaSplittingCharacter n
  archimedeanEta (fun z ↦ archimedeanUnitPhase z ^ n) := ⟨show archimedeanUnitPhase 1 ^ n = 1 by
      rw [(Circle.ext (by simp [archimedeanUnitPhase]) : archimedeanUnitPhase 1 = 1), one_pow],
    fun z₁ z₂ hz₁ hz₂ ↦ by simp [archimedeanUnitPhase_mul hz₁ hz₂, mul_pow],
    fun x hx hx0 ↦ congrArg (· ^ n) (archimedeanUnitPhase_eq_eta hx hx0)⟩
private theorem isAdmissibleKudla_archUnit (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
  IsAdmissibleKudlaParams (⟨⟨⟨Complex.I, 1, splitSkewMatrix m ℂ⟩, archimedeanEta,
  archimedeanHilbert, archimedeanWeilBase, archimedeanWeilScale⟩, fun z ↦ archimedeanUnitPhase z ^
  n⟩ : KudlaSplittingParameters n m ℂ) := ⟨⟨⟨hn, hm, ⟨Complex.I_ne_zero, by simp⟩,
  ⟨Matrix.isHermitian_one, by simp⟩, rfl⟩, isLocalQuadraticChar_archimedeanEta,
  isLocalHilbertSymbol_archimedean, isLocalWeilIndex_archimedean⟩,
  isKudlaSplittingCharacter_archimedeanPow n⟩
theorem isBruhatFactorization_archimedeanCells : IsBruhatFactorization (longestWeyl 2 ℂ)
  bigCellFactorizationRankTwo ∧ IsBruhatFactorization (evalBruhatFactorization
  partialCellFactorizationRankThree) partialCellFactorizationRankThree := ⟨⟨le_rfl, ⟨by simp
  [bigCellFactorizationRankTwo], Matrix.isHermitian_zero⟩, ⟨by simp [bigCellFactorizationRankTwo],
  Matrix.isHermitian_zero⟩, by simp [bigCellFactorizationRankTwo, evalBruhatFactorization,
  longestWeyl]⟩, ⟨by decide, ⟨isUnit_iff_ne_zero.mpr (by simp [partialCellFactorizationRankThree]),
  Matrix.isHermitian_one⟩, ⟨isUnit_iff_ne_zero.mpr (by simp [partialCellFactorizationRankThree]),
  by simp [partialCellFactorizationRankThree, Matrix.IsHermitian]⟩, rfl⟩⟩
theorem isAdmissibleKudla_rankTwo : IsAdmissibleKudlaParams archimedeanKudlaParamsRankTwo := by
  unfold archimedeanKudlaParamsRankTwo archimedeanWeilInvariantsRankTwo archimedeanDualPairRankTwo
  refine ⟨⟨⟨by omega, by omega, ⟨Complex.I_ne_zero, by simp⟩, ⟨?_, ?_⟩, rfl⟩,
    isLocalQuadraticChar_archimedeanEta, isLocalHilbertSymbol_archimedean,
    isLocalWeilIndex_archimedean⟩, isKudlaSplittingCharacter_archimedeanPow 2⟩
  · exact (Matrix.diagonal_conjTranspose _).trans (congrArg Matrix.diagonal (funext fun i ↦
      Decidable.byCases (fun hi : i = 0 ↦ by simp [hi]) (fun hi ↦ by simp [hi])))
  · exact isUnit_iff_ne_zero.mpr (by simp [Matrix.det_diagonal, Fin.prod_univ_two])
theorem isAdmissibleKudla_rankThree : IsAdmissibleKudlaParams archimedeanKudlaParamsRankThree :=
  isAdmissibleKudla_archUnit 3 2 (by omega) (by omega)
theorem isAdmissibleKudla_threeOne : IsAdmissibleKudlaParams archimedeanKudlaParamsThreeOne :=
  isAdmissibleKudla_archUnit 3 1 (by omega) (by omega)
theorem isProjectiveWeilMap_archimedean : IsProjectiveWeilMap archimedeanWeilInvariantsRankTwo
  archimedeanProjectiveWeilRankTwo ∧ IsProjectiveWeilMap archimedeanWeilInvariantsRankThree
  archimedeanProjectiveWeilRankThree := ⟨isProjectiveWeilMap_polarized isAdmissibleKudla_rankTwo,
  isProjectiveWeilMap_polarized isAdmissibleKudla_rankThree⟩
private theorem isGlobalReciprocity_paired {n m : ℕ} {K : KudlaSplittingParameters n m ℂ}
    (hK : IsAdmissibleKudlaParams K) (hH : K.weilInvariants.hilbertSymbol = archimedeanHilbert) :
    IsGlobalReciprocityFamily Finset.univ (⟨K.weilInvariants.dualPair, fun v : Fin 2 ↦
      if v.val = 0 then K else contragredientKudlaParameters K⟩) :=
  ⟨fun v _ ↦ Decidable.byCases (fun hv : v.val = 0 ↦ by simp [hv, hK])
    (fun hv : v.val ≠ 0 ↦ ⟨by simp [hv, isAdmissibleKudla_contragredient hK],
      by simp [hv, contragredientKudlaParameters]⟩), fun a b ha hb ha0 hb0 ↦ by
    simpa [Fin.prod_univ_two, contragredientKudlaParameters, hH, ← sq] using
      hilbertSymbol_sq_eq_one isLocalHilbertSymbol_archimedean isLocalWeilIndex_archimedean ha hb
        ha0 hb0, by simp [Fin.prod_univ_two, contragredientKudlaParameters, unitaryWeilFactor],
  fun z _ ↦ by simp [Fin.prod_univ_two, contragredientKudlaParameters]⟩
theorem isGlobalReciprocityFamily_pairedRankTwo :
  IsGlobalReciprocityFamily Finset.univ pairedAdelicFamilyRankTwo :=
  isGlobalReciprocity_paired isAdmissibleKudla_rankTwo rfl
theorem isGlobalReciprocityFamily_pairedRankThree :
  IsGlobalReciprocityFamily Finset.univ pairedAdelicFamilyRankThree :=
  isGlobalReciprocity_paired isAdmissibleKudla_rankThree rfl
theorem raoCocycle_threeOne_weyl_eq_neg_one : raoCocycle archimedeanWeilInvariantsThreeOne
  (longestWeyl 1 ℂ) (longestWeyl 1 ℂ) = -1 ∧ raoCocycle archimedeanWeilInvariantsThreeOne
  (longestWeyl 1 ℂ) (longestWeyl 1 ℂ) ≠ 1 := by
  have hval : raoCocycle archimedeanWeilInvariantsThreeOne (longestWeyl 1 ℂ) (longestWeyl 1 ℂ) = -1
      := by
    rw [raoCocycle_longestWeyl_self (W := archimedeanWeilInvariantsThreeOne)
      isAdmissibleKudla_threeOne.1 (by simp [unitaryWeilFactor, archimedeanWeilInvariantsThreeOne,
      archimedeanDualPairThreeOne, archimedeanWeilScale, quadNorm])]
    simpa only [archimedeanWeilInvariantsThreeOne, archimedeanEta, show (-1 : ℂ).re < 0 by norm_num,
      ↓reduceIte, one_mul] using Circle.ext (by norm_num)
  exact ⟨hval, fun h1 ↦ absurd (congrArg (fun u : Circle ↦ (u : ℂ)) (hval.symm.trans h1))
    (by norm_num)⟩
/-- Rank-one unipotent shift. -/ noncomputable def rankOneUnipShift (m : ℕ) {E : Type*} [Field E]
  (s : E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  partialWeyl m 1 E * siegelUnipotent ((-s⁻¹) • projFirst m 1 E)
theorem parityMismatch_not_splits_raoCocycle {n m : ℕ} {E : Type*} [Field E] [StarRing E] {W :
  LocalWeilInvariants n m E} (hW : IsAdmissibleWeilInvariants W) {χ : E → Circle} (hχmul : ∀ z₁ z₂ :
  E, z₁ ≠ 0 → z₂ ≠ 0 → χ (z₁ * z₂) = χ z₁ * χ z₂) (hχnorm : ∀ z : E, z ≠ 0 → χ (quadNorm z) = 1) {s
  : E} (hs_fix : IsFixedScalar s) (hs0 : s ≠ 0) (hmis : χ s ≠ W.etaChar s ^ n) : IsSplitUnitary
  (rankOneUnipShift m s) ∧ IsSplitUnitary (partialWeyl m 1 E) ∧ kudlaSplittingMap ⟨W, χ⟩
  (rankOneUnipShift m s * partialWeyl m 1 E) ≠ kudlaSplittingMap ⟨W, χ⟩ (rankOneUnipShift m s) *
  kudlaSplittingMap ⟨W, χ⟩ (partialWeyl m 1 E) * raoCocycle W (rankOneUnipShift m s) (partialWeyl m
  1 E) := by
  have hm : 1 ≤ m := hW.1.2.1
  obtain ⟨hE1_2, hE1_H, hQ1_H, hEQ, hQE, hQ1_2⟩ := proj_props m 1 E
  set E₁ := projFirst m 1 E
  set Q₁ := projComp m 1 E
  have hbs_herm : ((-s⁻¹) • E₁).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_neg, isFixedScalar_inv hs_fix, hE1_H]
  set g₁ := rankOneUnipShift m s
  set g₂ := partialWeyl m 1 E
  have hg₁ : IsSplitUnitary g₁ :=
    isSplitUnitary_mul (isSplitUnitary_partialWeyl m 1 E) (parabolic_unip hbs_herm).1
  have hg₂ : IsSplitUnitary g₂ := isSplitUnitary_partialWeyl m 1 E
  refine ⟨hg₁, hg₂, ?_⟩
  have hFg₁ : IsBruhatFactorization g₁ ⟨1, 0, 1, 1, (-s⁻¹) • E₁⟩ := ⟨hm, ⟨by simp,
    Matrix.isHermitian_zero⟩, ⟨by simp, hbs_herm⟩, by simp [evalBruhatFactorization, g₁, E₁,
    rankOneUnipShift, neg_smul]⟩
  have hFg₂ : IsBruhatFactorization g₂ ⟨1, 0, 1, 1, 0⟩ := ⟨hm, ⟨by simp, Matrix.isHermitian_zero⟩,
    ⟨by simp, Matrix.isHermitian_zero⟩, by simp [evalBruhatFactorization, g₂]⟩
  have hmul_QE : ∀ c : E, (Q₁ + c • E₁) * Q₁ = Q₁ ∧ (Q₁ + c • E₁) * E₁ = c • E₁ := fun c ↦
    ⟨by rw [add_mul, hQ1_2, smul_mul_assoc, hEQ, smul_zero, add_zero],
      by rw [add_mul, hQE, zero_add, smul_mul_assoc, hE1_2]⟩
  set a_s : Matrix (Fin m) (Fin m) E := Q₁ + s • E₁
  have has_mul : a_s * (Q₁ + s⁻¹ • E₁) = 1 := by
    rw [mul_add, (hmul_QE s).1, mul_smul_comm, (hmul_QE s).2, smul_smul, inv_mul_cancel₀ hs0,
      one_smul]
    exact sub_add_cancel 1 E₁
  have has_unit : IsUnit a_s.det := isUnit_iff_exists_inv.mpr ⟨(Q₁ + s⁻¹ • E₁).det,
    by rw [← Matrix.det_mul, has_mul, Matrix.det_one]⟩
  have has_det : a_s.det = s := by simpa [a_s, Q₁, E₁] using det_signedProj hm s
  have hFg₁₂ : IsBruhatFactorization (g₁ * g₂) ⟨a_s, s⁻¹ • E₁, 1, 1, s • E₁⟩ := by
    refine ⟨hm, ⟨has_unit, by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        isFixedScalar_inv hs_fix, hE1_H]⟩, ⟨by simp, by rw [Matrix.IsHermitian,
        Matrix.conjTranspose_smul, hs_fix, hE1_H]⟩, ?_⟩
    have hasinvH : a_s⁻¹ᴴ = Q₁ + s⁻¹ • E₁ := by
      rw [mat_inv_of_mul_one has_unit has_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        hQ1_H, isFixedScalar_inv hs_fix, hE1_H]
    have has_sE : (Q₁ + s • E₁) * (s⁻¹ • E₁) = E₁ := by
      rw [mul_smul_comm, (hmul_QE s).2, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    dsimp only [g₁, g₂, evalBruhatFactorization, rankOneUnipShift, a_s]
    rw [siegelLevi_one, Matrix.mul_one, siegelLevi, siegelUnipotent, siegelUnipotent, partialWeyl,
      siegelUnipotent, hasinvH, show 1 - projFirst m 1 E = Q₁ from rfl, show projFirst m 1 E = E₁
      from rfl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    exact ⟨by simp [has_sE, (hmul_QE s).1, hE1_2, hQ1_2, hQE], by simp only [Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, has_sE, (hmul_QE s).1, (hmul_QE s).2, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.neg_mul, add_mul, hQE, hEQ, hE1_2, smul_zero, smul_neg]
                                                                  abel,
      by simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, add_mul, hEQ, hQE, neg_zero, Matrix.mul_smul,
        Matrix.smul_mul, hE1_2, smul_zero, smul_neg, neg_smul, neg_neg],
      by simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
           (hmul_QE s⁻¹).1, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
           Matrix.neg_mul, hEQ, hE1_2, hQ1_2, smul_zero, neg_zero, neg_smul]
         rw [hQE, Matrix.zero_mul, neg_zero, smul_zero, zero_add, smul_neg, smul_smul,
           mul_inv_cancel₀ hs0, one_smul]⟩
  have hq_norm : IsNormElement (bruhatDetDefect g₁ g₂ * s⁻¹) := by
    have hn₁ := kudlaBruhatDet_of_factorization hg₁ hFg₁
    have hn₂ := kudlaBruhatDet_of_factorization hg₂ hFg₂
    have hn₁₂ := kudlaBruhatDet_of_factorization (isSplitUnitary_mul hg₁ hg₂) hFg₁₂
    simp only [Matrix.mul_one, Matrix.det_one, inv_one, has_det] at hn₁ hn₂ hn₁₂
    convert isNormElement_mul hn₁₂ (isNormElement_inv (isNormElement_mul hn₁ hn₂)) using 1
    simpa only [bruhatDetDefect] using by ring
  rcases hq_norm with ⟨z₀, hz₀, hzq⟩
  intro hsplit
  rw [eval_kudlaSplitting_normTrivial (K := ⟨W, χ⟩) hχmul hχnorm (isSplitUnitary_mul hg₁ hg₂) hFg₁₂,
    eval_kudlaSplitting_normTrivial (K := ⟨W, χ⟩) hχmul hχnorm hg₁ hFg₁,
    eval_kudlaSplitting_normTrivial (K := ⟨W, χ⟩) hχmul hχnorm hg₂ hFg₂, raoCocycle, ←
    bruhatFactorization_cellRank_eq hFg₁, ← bruhatFactorization_cellRank_eq hFg₂, ←
    bruhatFactorization_cellRank_eq hFg₁₂] at hsplit
  simp only [Matrix.mul_one, Matrix.det_one, has_det,
    (by simpa only [quadNorm_one] using hχnorm 1 one_ne_zero : χ 1 = 1), one_mul, Nat.cast_one,
    add_sub_cancel_right, zpow_one, pow_one, zpow_neg_one] at hsplit
  rw [(by rw [hzq, mul_assoc, inv_mul_cancel₀ hs0, mul_one] : bruhatDetDefect g₁ g₂ = quadNorm z₀ *
    s), hW.2.1.2.1 _ _ (star_quadNorm z₀) hs_fix (quadNorm_ne_zero hz₀) hs0, hW.2.1.2.2.2 z₀ hz₀,
    one_mul, ((fun b γ ε : Circle ↦ by ac_rfl) : ∀ b γ ε : Circle, γ⁻¹ * ε * (γ⁻¹ * ε) * (b * (γ *
    ε)) = b * (γ⁻¹ * γ) * (ε * ε) * γ⁻¹ * ε), inv_mul_cancel, ← sq, hW.2.1.2.2.1 _
    (isFixedScalar_det_of_isHermitian hW.1.2.2.2.1.1) hW.1.2.2.2.1.2.ne_zero, mul_one,
    mul_one] at hsplit
  exact hmis (mul_right_cancel (mul_right_cancel hsplit))
/-- Trivial unit character. -/ noncomputable def trivialUnitChar : ℂ → Circle := Function.const ℂ 1
theorem trivialUnitChar_not_splits_rankThree :
    kudlaSplittingMap ⟨archimedeanWeilInvariantsRankThree, trivialUnitChar⟩
      (rankOneUnipShift 2 (-1 : ℂ) * partialWeyl 2 1 ℂ) ≠ kudlaSplittingMap
      ⟨archimedeanWeilInvariantsRankThree, trivialUnitChar⟩ (rankOneUnipShift 2 (-1 : ℂ)) *
      kudlaSplittingMap ⟨archimedeanWeilInvariantsRankThree, trivialUnitChar⟩ (partialWeyl 2 1 ℂ) *
      raoCocycle archimedeanWeilInvariantsRankThree (rankOneUnipShift 2 (-1 : ℂ)) (partialWeyl 2 1
      ℂ) := (parityMismatch_not_splits_raoCocycle (isAdmissibleKudla_rankThree.1 :
  IsAdmissibleWeilInvariants archimedeanWeilInvariantsRankThree) (fun _ _ _ _ ↦ by
  simp [trivialUnitChar]) (fun _ _ ↦ rfl) isFixedScalar_neg_one (neg_ne_zero.mpr one_ne_zero)
  fun h1 ↦ by
    dsimp only [trivialUnitChar, archimedeanKudlaParamsRankThree,
      archimedeanWeilInvariantsRankThree, archimedeanEta, Function.const_apply] at h1
    simp only [show (-1 : ℂ).re < 0 by norm_num, ↓reduceIte] at h1
    exact absurd (congrArg (fun u : Circle ↦ (u : ℂ)) h1) (by norm_num)).2.2
end ClassicalGroups.KudlaSplittingCocycle
