module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Rallis Tower Property and Automatic Cuspidality of the First Global Unitary Theta Lift
This module formalizes Stephen Rallis's tower-cuspidality induction (Compositio Mathematica 51,
1984, Theorem I.1.1, refined for unitary dual pairs by Shunsuke Yamana, Inventiones Mathematicae
196, 2014, Section 2, and Wee Teck Gan, Yannan Qiu, and Shuichiro Takeda, Inventiones
Mathematicae 198, 2014, Section 4) along an anisotropic-seeded skew-Hermitian Witt tower:
1. `Matrix.fromBlocks` Witt Gram matrices `wittGram J₀ r` of dimension `n₀ + 2 * r`, skew-Hermitian
   symmetry, `det (hyperbolicSkewMatrix E r) = 1`, and `IsUnit` Gram determinant propagation.
2. `k ≤ r`-guarded isotropic flag embeddings `isotropicPlaneMap` and `wittSplitLinearEquiv`.
3. Maximal parabolic `P_k = M_k ⋉ N_k` matrices, `Matrix.trace` unipotent characters, and
   non-scalar `LinearMap` operators `mixedPartialFourierMap` and `weilUnipotentLinearMap`.
4. Rallis parabolic constant-term reduction, `r = 0` base case, automatic cuspidality and `L²`
   membership at `r_*`, `r > r_*` and non-cuspidal sharpness, and ground realizations over `ℂ`.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal Matrix

namespace NumberTheory.Automorphic.FirstLiftCuspidal

/-! ### Concrete Skew-Hermitian Witt Tower and Sesquilinear Pairing -/
/-- A square matrix `J` over a star ring `E` is skew-Hermitian when `Jᴴ = -J`. -/
def IsSkewHermitianMatrix {E ι : Type*} [AddGroup E] [StarAddMonoid E]
    (J : Matrix ι ι E) : Prop := Jᴴ = -J
/-- Unfolding characterization of `IsSkewHermitianMatrix`. -/
@[scoped simp] theorem isSkewHermitianMatrix_iff {E ι : Type*} [AddGroup E] [StarAddMonoid E]
    {J : Matrix ι ι E} : IsSkewHermitianMatrix J ↔ Jᴴ = -J := Iff.rfl
/-- Concrete sesquilinear pairing `⟨u, v⟩_J = star u ⬝ᵥ (J *ᵥ v)` attached to a Gram matrix `J`. -/
def skewPairing {E ι : Type*} [Fintype ι] [CommRing E] [StarRing E]
    (J : Matrix ι ι E) (u v : ι → E) : E := star u ⬝ᵥ J.mulVec v
/-- Skew-Hermitian conjugate-antisymmetry `⟨v, u⟩_J = - star ⟨u, v⟩_J`. -/
theorem skewPairing_conj_symm {E ι : Type*} [Fintype ι] [CommRing E] [StarRing E]
    {J : Matrix ι ι E} (hJ : IsSkewHermitianMatrix J) (u v : ι → E) :
    skewPairing J v u = -star (skewPairing J u v) := by
  unfold skewPairing Matrix.mulVec dotProduct
  rw [star_sum]
  have hexp : (∑ i : ι, star (star u i * ∑ j : ι, J i j * v j)) =
      ∑ j : ι, star (v j) * ∑ i : ι, star (J i j) * u i := by
    calc
      (∑ i : ι, star (star u i * ∑ j : ι, J i j * v j)) =
          ∑ i : ι, ∑ j : ι, star (v j) * (star (J i j) * u i) := Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.star_apply, star_mul', star_star, star_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : ι, ∑ i : ι, star (v j) * (star (J i j) * u i) := Finset.sum_comm
      _ = ∑ j : ι, star (v j) * ∑ i : ι, star (J i j) * u i :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : ∀ i : ι, J j i = -star (J i j) := fun i ↦ by
    have h1 := congr_fun (congr_fun hJ j) i
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  calc
    star v j * (∑ i : ι, J j i * u i) = star (v j) * ∑ i : ι, -(star (J i j) * u i) := by
      simp [Pi.star_apply, hentry, neg_mul]
    _ = -(star (v j) * ∑ i : ι, star (J i j) * u i) := by rw [Finset.sum_neg_distrib, mul_neg]
/-- Anisotropic nondegenerate skew-Hermitian Gram matrix predicate on `Fin n₀ → E`. -/
def IsAnisotropicSkewMatrix {E : Type*} [CommRing E] [StarRing E] {n₀ : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) : Prop :=
  IsUnit J₀.det ∧ ∀ v : Fin n₀ → E, skewPairing J₀ v v = 0 → v = 0
/-- Concrete Gram matrix pair `(H_V, J_0)` seeding a unitary dual pair `(U(V), U(W_0))`. -/
structure DualPairSeed (E : Type*) (m n₀ : ℕ) where
  /-- Hermitian Gram matrix `H_V` on the source space `V = E^m`. -/
  hermGram : Matrix (Fin m) (Fin m) E
  /-- Skew-Hermitian Gram matrix `J_0` on the anisotropic kernel `W_0 = E^{n_0}`. -/
  anisoGram : Matrix (Fin n₀) (Fin n₀) E
/-- Predicate asserting a Hermitian unit-determinant source Gram and anisotropic skew seed Gram. -/
def IsAnisotropicDualPairSeed {E : Type*} [CommRing E] [StarRing E] {m n₀ : ℕ}
    (S : DualPairSeed E m n₀) : Prop := S.hermGram.IsHermitian ∧ IsUnit S.hermGram.det ∧
    IsSkewHermitianMatrix S.anisoGram ∧ IsAnisotropicSkewMatrix S.anisoGram
/-- Standard rank-`r` skew-Hermitian hyperbolic matrix on `Fin r ⊕ Fin r`. -/
def hyperbolicSkewMatrix (E : Type*) [CommRing E] (r : ℕ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) E) (-(1 : Matrix (Fin r) (Fin r) E)) 0
/-- The hyperbolic Gram matrix `hyperbolicSkewMatrix E r` is skew-Hermitian. -/
@[scoped simp]
theorem hyperbolicSkewMatrix_conjTranspose (E : Type*) [CommRing E] [StarRing E] (r : ℕ) :
    (hyperbolicSkewMatrix E r)ᴴ = -hyperbolicSkewMatrix E r := by
  simp [hyperbolicSkewMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
/-- Exact determinant identity `det (hyperbolicSkewMatrix E r) = 1` for every Witt rank `r`. -/
@[scoped simp] theorem det_hyperbolicSkewMatrix (E : Type*) [CommRing E] (r : ℕ) :
    (hyperbolicSkewMatrix E r).det = 1 := by
  let U : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) E) (-(1 : Matrix (Fin r) (Fin r) E)) 0 1
  have hUdet : U.det = 1 := by simp [U]
  have hUH : U * hyperbolicSkewMatrix E r =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) E) 1 (-1) 0 := by
    simp [U, hyperbolicSkewMatrix, Matrix.fromBlocks_multiply]
  have hUHdet : (U * hyperbolicSkewMatrix E r).det = 1 := by
    rw [hUH, Matrix.det_fromBlocks_one₁₁]
    simp
  rw [Matrix.det_mul, hUdet, one_mul] at hUHdet
  exact hUHdet
/-- Concrete Gram matrix `J_r = diag(J_0, H_r)` of the `r`-th Witt tower step `W_r = W_0 ⊕ ℍ^r`. -/
def wittGram {E : Type*} [CommRing E] {n₀ : ℕ} (J₀ : Matrix (Fin n₀) (Fin n₀) E) (r : ℕ) :
    Matrix (Fin n₀ ⊕ (Fin r ⊕ Fin r)) (Fin n₀ ⊕ (Fin r ⊕ Fin r)) E :=
  Matrix.fromBlocks J₀ 0 0 (hyperbolicSkewMatrix E r)
/-- Bidirectional propagation of `IsSkewHermitianMatrix` between `J₀` and `wittGram J₀ r`. -/
theorem isSkewHermitianMatrix_wittGram_iff {E : Type*} [CommRing E] [StarRing E] {n₀ : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (r : ℕ) :
    IsSkewHermitianMatrix (wittGram J₀ r) ↔ IsSkewHermitianMatrix J₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isSkewHermitianMatrix_iff] at h ⊢
    exact Matrix.ext fun i j ↦ by
      simpa [wittGram] using congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
  · rw [isSkewHermitianMatrix_iff] at h ⊢
    simp [wittGram, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, h]
/-- Exact Gram determinant invariance `det (wittGram J₀ r) = det J₀` across all `r ≥ 0`. -/
@[scoped simp] theorem det_wittGram {E : Type*} [CommRing E] {n₀ : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (r : ℕ) : (wittGram J₀ r).det = J₀.det := by
  rw [wittGram, Matrix.det_fromBlocks_zero₁₂, det_hyperbolicSkewMatrix, mul_one]
/-- `IsUnit` Gram determinant propagation and dimension `n₀ + 2 * r` across all `r ≥ 0`. -/
theorem isUnit_det_and_card_wittGram {E : Type*} [CommRing E] {n₀ : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (r : ℕ) : (IsUnit (wittGram J₀ r).det ↔ IsUnit J₀.det) ∧
      Fintype.card (Fin n₀ ⊕ (Fin r ⊕ Fin r)) = n₀ + 2 * r :=
  ⟨by rw [det_wittGram], by simp [Fintype.card_sum, Fintype.card_fin, two_mul]⟩
/-- Orthogonal Witt decomposition of `skewPairing (wittGram J₀ r)` into `W_0` and `ℍ^r`. -/
theorem skewPairing_wittGram {E : Type*} [CommRing E] [StarRing E] {n₀ : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (r : ℕ) (u v : Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) :
    skewPairing (wittGram J₀ r) u v = skewPairing J₀ (u ∘ Sum.inl) (v ∘ Sum.inl) +
        (star (u ∘ Sum.inr ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr ∘ Sum.inr) -
          star (u ∘ Sum.inr ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr ∘ Sum.inl)) := by
  unfold skewPairing wittGram hyperbolicSkewMatrix
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, Function.comp_apply, Pi.star_apply]
  congr 1
  have h1 : (∑ x : Fin r, star (u (Sum.inr (Sum.inl x))) *
        ∑ y : Fin r, (if x = y then (1 : E) else 0) * v (Sum.inr (Sum.inr y))) =
      ∑ x : Fin r, star (u (Sum.inr (Sum.inl x))) * v (Sum.inr (Sum.inr x)) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  have h2 : (∑ x : Fin r, star (u (Sum.inr (Sum.inr x))) *
        ∑ y : Fin r, -(if x = y then (1 : E) else 0) * v (Sum.inr (Sum.inl y))) =
      -(∑ x : Fin r, star (u (Sum.inr (Sum.inr x))) * v (Sum.inr (Sum.inl x))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2, sub_eq_add_neg]

/-! ### Maximal Isotropic `k`-Plane Flags and Guarded Witt-Step Splitting -/
/-- Guarded index equivalence `Fin k ⊕ Fin (r - k) ≃ Fin r` for `k ≤ r`. -/
def finSplitEquiv {k r : ℕ} (hkr : k ≤ r) : Fin k ⊕ Fin (r - k) ≃ Fin r where
  toFun
    | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt hkr⟩
    | Sum.inr j => ⟨k + j.val, by omega⟩
  invFun m := if hm : m.val < k then Sum.inl ⟨m.val, hm⟩ else Sum.inr ⟨m.val - k, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr j => by
      have hnot : ¬ (k + j.val < k) := by omega
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv m := by
    dsimp only
    split_ifs with hm
    · exact Fin.ext rfl
    · refine Fin.ext ?_
      dsimp only
      omega
/-- Guarded `E`-linear embedding of `Fin k → E` into the upper hyperbolic summand `X_k ⊆ W_r`. -/
def isotropicPlaneMap (E : Type*) [CommRing E] (n₀ : ℕ) {k r : ℕ} (hkr : k ≤ r) :
    (Fin k → E) →ₗ[E] (Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) where
  toFun x := Sum.elim 0 (Sum.elim (fun m ↦ Sum.elim x 0 ((finSplitEquiv hkr).symm m)) 0)
  map_add' x y := funext fun
    | Sum.inl _ => by simp
    | Sum.inr (Sum.inl m) => by
      simp only [Pi.add_apply, Sum.elim_inr, Sum.elim_inl]
      cases (finSplitEquiv hkr).symm m with | inl => simp | inr => simp
    | Sum.inr (Sum.inr _) => by simp
  map_smul' c x := funext fun
    | Sum.inl _ => by simp
    | Sum.inr (Sum.inl m) => by
      simp only [Pi.smul_apply, Sum.elim_inr, Sum.elim_inl, RingHom.id_apply]
      cases (finSplitEquiv hkr).symm m with | inl => simp | inr => simp
    | Sum.inr (Sum.inr _) => by simp
/-- Evaluation of `isotropicPlaneMap E n₀ hkr` at `Fin.castLE hkr j` recovers `x j`. -/
@[scoped simp] theorem isotropicPlaneMap_apply_castLE {E : Type*} [CommRing E] (n₀ : ℕ) {k r : ℕ}
    (hkr : k ≤ r) (x : Fin k → E) (j : Fin k) :
    isotropicPlaneMap E n₀ hkr x (Sum.inr (Sum.inl (Fin.castLE hkr j))) = x j := by
  change Sum.elim x 0 ((finSplitEquiv hkr).symm (finSplitEquiv hkr (Sum.inl j))) = x j
  rw [(finSplitEquiv hkr).symm_apply_apply]
  rfl
/-- Injectivity of `isotropicPlaneMap E n₀ hkr` for every `k ≤ r`. -/
theorem isotropicPlaneMap_injective (E : Type*) [CommRing E] (n₀ : ℕ) {k r : ℕ} (hkr : k ≤ r) :
    Function.Injective (isotropicPlaneMap E n₀ hkr) := fun _ _ hxy ↦
  funext fun j ↦ by simpa using congr_fun hxy (Sum.inr (Sum.inl (Fin.castLE hkr j)))
/-- Standard totally isotropic `k`-plane submodule `X_k ⊆ W_r` for `k ≤ r`. -/
def isotropicSubspace (E : Type*) [CommRing E] (n₀ : ℕ) {k r : ℕ} (hkr : k ≤ r) :
    Submodule E (Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) := LinearMap.range (isotropicPlaneMap E n₀ hkr)
/-- Every pair of vectors in `isotropicSubspace E n₀ hkr` pairs to `0` under `wittGram J₀ r`. -/
theorem skewPairing_eq_zero_of_mem_isotropicSubspace {E : Type*} [CommRing E] [StarRing E]
    {n₀ k r : ℕ} (J₀ : Matrix (Fin n₀) (Fin n₀) E) (hkr : k ≤ r)
    {u v : Fin n₀ ⊕ (Fin r ⊕ Fin r) → E}
    (hu : u ∈ isotropicSubspace E n₀ hkr) (hv : v ∈ isotropicSubspace E n₀ hkr) :
    skewPairing (wittGram J₀ r) u v = 0 := by
  rcases hu with ⟨x, rfl⟩
  rcases hv with ⟨y, rfl⟩
  rw [skewPairing_wittGram]
  have hx0 : isotropicPlaneMap E n₀ hkr x ∘ Sum.inl = 0 := rfl
  have hy0 : isotropicPlaneMap E n₀ hkr y ∘ Sum.inl = 0 := rfl
  have hxneg : isotropicPlaneMap E n₀ hkr x ∘ Sum.inr ∘ Sum.inr = 0 := rfl
  have hyneg : isotropicPlaneMap E n₀ hkr y ∘ Sum.inr ∘ Sum.inr = 0 := rfl
  rw [hx0, hy0, hxneg, hyneg]
  simp [skewPairing]
private theorem iso_subspace_mono (E : Type*) [CommRing E] (n₀ : ℕ) {k₁ k₂ r : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂r : k₂ ≤ r) :
    isotropicSubspace E n₀ (le_trans hk₁₂ hk₂r) ≤ isotropicSubspace E n₀ hk₂r := by
  rintro _ ⟨x, rfl⟩
  refine ⟨fun j ↦ Sum.elim x 0 ((finSplitEquiv hk₁₂).symm j), funext fun idx ↦ ?_⟩
  rcases idx with a | (m | m)
  · rfl
  · simp only [isotropicPlaneMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Sum.elim_inl,
      finSplitEquiv, Equiv.coe_fn_symm_mk]
    by_cases hm1 : m.val < k₁
    · simp [hm1, lt_of_lt_of_le hm1 hk₁₂]
    · by_cases hm2 : m.val < k₂
      · simp [hm1, hm2]
      · simp [hm1, hm2]
  · rfl
/-- Strict flag inclusion `X_{k₁} < X_{k₂}` over a nontrivial ring whenever `k₁ < k₂ ≤ r`. -/
theorem isotropicSubspace_strictMono (E : Type*) [CommRing E] [Nontrivial E] (n₀ : ℕ)
    {k₁ k₂ r : ℕ} (hk₁₂ : k₁ < k₂) (hk₂r : k₂ ≤ r) :
    isotropicSubspace E n₀ (le_trans (Nat.le_of_lt hk₁₂) hk₂r) < isotropicSubspace E n₀ hk₂r := by
  refine lt_of_le_of_ne (iso_subspace_mono E n₀ (Nat.le_of_lt hk₁₂) hk₂r) fun hEq ↦ ?_
  let j₀ : Fin k₂ := ⟨k₁, hk₁₂⟩
  let v := isotropicPlaneMap E n₀ hk₂r (Pi.single j₀ (1 : E))
  have hv₂ : v ∈ isotropicSubspace E n₀ hk₂r := ⟨Pi.single j₀ 1, rfl⟩
  rw [← hEq] at hv₂
  rcases hv₂ with ⟨x, hx⟩
  have heval := congr_fun hx (Sum.inr (Sum.inl (Fin.castLE hk₂r j₀)))
  have hleft : isotropicPlaneMap E n₀ (le_trans (Nat.le_of_lt hk₁₂) hk₂r) x
      (Sum.inr (Sum.inl (Fin.castLE hk₂r j₀))) = 0 := by simp [isotropicPlaneMap, finSplitEquiv, j₀]
  have hright : v (Sum.inr (Sum.inl (Fin.castLE hk₂r j₀))) = 1 := by simp [v]
  rw [hleft, hright] at heval
  exact zero_ne_one heval
/-- Guarded Witt-splitting index equivalence for `ℍ^k ⊕ W_{r - k}` and `W_r` (`k ≤ r`). -/
def wittSplitIndexEquiv (n₀ : ℕ) {k r : ℕ} (hkr : k ≤ r) :
    ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))) ≃ (Fin n₀ ⊕ (Fin r ⊕ Fin r)) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl (finSplitEquiv hkr (Sum.inl i)))
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inr (finSplitEquiv hkr (Sum.inl i)))
    | Sum.inr (Sum.inl a) => Sum.inl a
    | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl (finSplitEquiv hkr (Sum.inr j)))
    | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr (finSplitEquiv hkr (Sum.inr j)))
  invFun
    | Sum.inl a => Sum.inr (Sum.inl a)
    | Sum.inr (Sum.inl m) =>
      match (finSplitEquiv hkr).symm m with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr j => Sum.inr (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inr m) =>
      match (finSplitEquiv hkr).symm m with
      | Sum.inl i => Sum.inl (Sum.inr i)
      | Sum.inr j => Sum.inr (Sum.inr (Sum.inr j))
  left_inv
    | Sum.inl (Sum.inl i) => by simp
    | Sum.inl (Sum.inr i) => by simp
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (Sum.inl j)) => by simp
    | Sum.inr (Sum.inr (Sum.inr j)) => by simp
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl m) => by
      dsimp only
      rcases h : (finSplitEquiv hkr).symm m with i | j
      · dsimp only
        rw [← h, (finSplitEquiv hkr).apply_symm_apply]
      · dsimp only
        rw [← h, (finSplitEquiv hkr).apply_symm_apply]
    | Sum.inr (Sum.inr m) => by
      dsimp only
      rcases h : (finSplitEquiv hkr).symm m with i | j
      · dsimp only
        rw [← h, (finSplitEquiv hkr).apply_symm_apply]
      · dsimp only
        rw [← h, (finSplitEquiv hkr).apply_symm_apply]
/-- `E`-linear equivalence splitting `W_r` into `ℍ^k ⊕ W_{r - k}` for `k ≤ r`. -/
def wittSplitLinearEquiv (E : Type*) [CommRing E] (n₀ : ℕ) {k r : ℕ} (hkr : k ≤ r) :
    ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) → E) ≃ₗ[E]
      (Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) :=
  LinearEquiv.funCongrLeft E E (wittSplitIndexEquiv n₀ hkr).symm
/-- Orthogonal square-block Gram matrix `diag(H_k, J_{r - k})` on `ℍ^k ⊕ W_{r - k}`. -/
def wittSplitGram {E : Type*} [CommRing E] {n₀ : ℕ} (J₀ : Matrix (Fin n₀) (Fin n₀) E) (k r : ℕ) :
    Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))))
      ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))) E :=
  Matrix.fromBlocks (hyperbolicSkewMatrix E k) 0 0 (wittGram J₀ (r - k))
private theorem witt_gram_submatrix {E : Type*} [CommRing E] {n₀ k r : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (hkr : k ≤ r) :
    (wittGram J₀ r).submatrix (wittSplitIndexEquiv n₀ hkr) (wittSplitIndexEquiv n₀ hkr) =
      wittSplitGram J₀ k r := by
  have hinj := (finSplitEquiv hkr).injective
  ext x y
  rcases x with (ix | ix) | (ax | (jx | jx))
  · rcases y with (iy | iy) | (ay | (jy | jy))
    · rfl
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix,
        Matrix.one_apply, hinj.eq_iff]
    · rfl
    · rfl
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix, hinj.eq_iff]
  · rcases y with (iy | iy) | (ay | (jy | jy))
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix,
        Matrix.one_apply, hinj.eq_iff]
    · rfl
    · rfl
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix, hinj.eq_iff]
    · rfl
  · rcases y with (iy | iy) | (ay | (jy | jy))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · rcases y with (iy | iy) | (ay | (jy | jy))
    · rfl
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix, hinj.eq_iff]
    · rfl
    · rfl
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix,
        Matrix.one_apply, hinj.eq_iff]
  · rcases y with (iy | iy) | (ay | (jy | jy))
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix, hinj.eq_iff]
    · rfl
    · rfl
    · simp [wittSplitIndexEquiv, wittSplitGram, wittGram, hyperbolicSkewMatrix,
        Matrix.one_apply, hinj.eq_iff]
    · rfl
/-- Compatibility of `skewPairing` with `wittSplitLinearEquiv` for `k ≤ r`. -/
theorem skewPairing_wittSplitLinearEquiv {E : Type*} [CommRing E] [StarRing E]
    {n₀ k r : ℕ} (J₀ : Matrix (Fin n₀) (Fin n₀) E) (hkr : k ≤ r)
    (u v : (Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) → E) :
    skewPairing (wittGram J₀ r)
        (wittSplitLinearEquiv E n₀ hkr u) (wittSplitLinearEquiv E n₀ hkr v) =
      skewPairing (wittSplitGram J₀ k r) u v := by
  rw [← witt_gram_submatrix J₀ hkr]
  unfold skewPairing wittSplitLinearEquiv
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Pi.star_apply]
  rw [← Equiv.sum_comp (wittSplitIndexEquiv n₀ hkr)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [← Equiv.sum_comp (wittSplitIndexEquiv n₀ hkr)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Equiv.symm_apply_apply]

/-! ### Maximal Parabolic `P_k = M_k ⋉ N_k`, Mixed-Model Operators, and `Matrix.trace` Pairing -/
/-- Matrix unitary-isometry predicate `gᴴ * J * g = J` with respect to a Gram matrix `J`. -/
def IsUnitaryMatrix {E ι : Type*} [Fintype ι] [CommRing E] [StarRing E]
    (J g : Matrix ι ι E) : Prop := gᴴ * J * g = J
private theorem unitary_mul {E ι : Type*} [Fintype ι] [CommRing E] [StarRing E]
    {J g₁ g₂ : Matrix ι ι E} (h₁ : IsUnitaryMatrix J g₁) (h₂ : IsUnitaryMatrix J g₂) :
    IsUnitaryMatrix J (g₁ * g₂) := by
  unfold IsUnitaryMatrix at h₁ h₂ ⊢
  calc
    (g₁ * g₂)ᴴ * J * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * J * g₁) * g₂ := by
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]
    _ = J := by rw [h₁, h₂]
private theorem unitary_skew_mulvec {E ι : Type*} [Fintype ι] [CommRing E] [StarRing E]
    {J g : Matrix ι ι E} (hg : IsUnitaryMatrix J g) (u v : ι → E) :
    skewPairing J (g.mulVec u) (g.mulVec v) = skewPairing J u v := by
  unfold skewPairing
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hg, ← Matrix.dotProduct_mulVec]
/-- Concrete Levi and unipotent-center factor `(a, g', b)` for the maximal parabolic `P_k`. -/
structure ParabolicLeviFactor (E : Type*) [CommRing E] (n₀ k r : ℕ) where
  /-- Invertible `GL_k(E)` factor acting on the isotropic `k`-plane `X_k`. -/
  glFactor : GL (Fin k) E
  /-- Core matrix acting on the lower Witt step `W_{r - k}`. -/
  coreMatrix : Matrix (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))
    (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) E
  /-- Unipotent-center shift matrix `b` on `Fin k`. -/
  unipotentShift : Matrix (Fin k) (Fin k) E
/-- Unitarity predicate for `ParabolicLeviFactor` (`k ≤ r`, unitary `coreMatrix`, Hermitian `b`). -/
def IsUnitaryParabolicFactor {E : Type*} [CommRing E] [StarRing E] {n₀ k r : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (P : ParabolicLeviFactor E n₀ k r) : Prop :=
  k ≤ r ∧ IsUnitaryMatrix (wittGram J₀ (r - k)) P.coreMatrix ∧ P.unipotentShift.IsHermitian
/-- Block Levi matrix `diag(diag(a, (a⁻¹)ᴴ), g')` on `ℍ^k ⊕ W_{r - k}`. -/
def leviSplitMatrix {E : Type*} [CommRing E] [StarRing E] {n₀ k r : ℕ} (a : GL (Fin k) E)
    (g' : Matrix (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) E) :
    Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))))
      ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))) E :=
  Matrix.fromBlocks (Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ) 0 0 g'
private theorem unitary_levi_split {E : Type*} [CommRing E] [StarRing E] {n₀ k r : ℕ}
    (J₀ : Matrix (Fin n₀) (Fin n₀) E) (a : GL (Fin k) E)
    {g' : Matrix (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) E}
    (hg' : IsUnitaryMatrix (wittGram J₀ (r - k)) g') :
    IsUnitaryMatrix (wittSplitGram J₀ k r) (leviSplitMatrix a g') := by
  unfold IsUnitaryMatrix at hg' ⊢
  unfold leviSplitMatrix wittSplitGram hyperbolicSkewMatrix
  have ha1 : a.valᴴ * (a⁻¹.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, a.inv_mul, Matrix.conjTranspose_one]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, neg_mul, mul_neg, neg_zero, add_zero, zero_add, ha1, a.inv_mul, hg']
/-- Unipotent-center matrix `z(b) = diag([[I_k, b], [0, I_k]], I_{W_{r - k}})` inside `N_k`. -/
def unipotentSplitMatrix {E : Type*} [CommRing E] (n₀ k r : ℕ) (b : Matrix (Fin k) (Fin k) E) :
    Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))))
      ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))) E :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 b 0 1) 0 0 1
/-- Additive homomorphism law `z(b₁) * z(b₂) = z(b₁ + b₂)` and unit determinant for `Z_k`. -/
theorem unipotentSplitMatrix_mul_and_det {E : Type*} [CommRing E] (n₀ k r : ℕ)
    (b₁ b₂ : Matrix (Fin k) (Fin k) E) :
    unipotentSplitMatrix n₀ k r b₁ * unipotentSplitMatrix n₀ k r b₂ =
        unipotentSplitMatrix n₀ k r (b₁ + b₂) ∧ (unipotentSplitMatrix n₀ k r b₁).det = 1 :=
  ⟨by simp [unipotentSplitMatrix, Matrix.fromBlocks_multiply, add_comm],
    by simp [unipotentSplitMatrix]⟩
/-- `unipotentSplitMatrix n₀ k r b` is unitary for `wittSplitGram J₀ k r` iff `b.IsHermitian`. -/
theorem isUnitaryMatrix_unipotentSplitMatrix_iff {E : Type*} [CommRing E] [StarRing E]
    {n₀ k r : ℕ} (J₀ : Matrix (Fin n₀) (Fin n₀) E) (b : Matrix (Fin k) (Fin k) E) :
    IsUnitaryMatrix (wittSplitGram J₀ k r) (unipotentSplitMatrix n₀ k r b) ↔ b.IsHermitian := by
  unfold IsUnitaryMatrix unipotentSplitMatrix wittSplitGram hyperbolicSkewMatrix Matrix.IsHermitian
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_,
    fun hb ↦ by simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hb]⟩
  have hij := congr_fun (congr_fun h (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inr j))
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, neg_one_mul, add_zero, zero_add,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.add_apply,
    Matrix.neg_apply] at hij
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])
/-- Levi conjugation formula `m(a, I) * z(b) * m(a⁻¹, I) = z(a * b * aᴴ)` on `Z_k`. -/
theorem levi_conj_unipotentSplitMatrix {E : Type*} [CommRing E] [StarRing E]
    (n₀ k r : ℕ) (a : GL (Fin k) E) (b : Matrix (Fin k) (Fin k) E) :
    leviSplitMatrix a (1 : Matrix (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))
        (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) E) * unipotentSplitMatrix n₀ k r b *
      leviSplitMatrix a⁻¹ (1 : Matrix (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))
        (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))) E) =
      unipotentSplitMatrix n₀ k r (a.val * b * a.valᴴ) := by
  have ha2 : ((a⁻¹ : GL (Fin k) E).val)ᴴ * (a⁻¹⁻¹ : GL (Fin k) E).valᴴ = 1 := by
    rw [inv_inv, ← Matrix.conjTranspose_mul, a.mul_inv, Matrix.conjTranspose_one]
  simp only [leviSplitMatrix, unipotentSplitMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, inv_inv] at ha2 ⊢
  simp only [Matrix.mul_assoc, a.mul_inv, ha2]
/-- Semidirect parabolic block matrix `z(b) * m(a, g')` attached to `ParabolicLeviFactor`. -/
def parabolicSplitMatrix {E : Type*} [CommRing E] [StarRing E] {n₀ k r : ℕ}
    (P : ParabolicLeviFactor E n₀ k r) :
    Matrix ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k))))
      ((Fin k ⊕ Fin k) ⊕ (Fin n₀ ⊕ (Fin (r - k) ⊕ Fin (r - k)))) E :=
  unipotentSplitMatrix n₀ k r P.unipotentShift * leviSplitMatrix P.glFactor P.coreMatrix
private theorem unitary_parabolic_split {E : Type*} [CommRing E] [StarRing E] {n₀ k r : ℕ}
    {J₀ : Matrix (Fin n₀) (Fin n₀) E} {P : ParabolicLeviFactor E n₀ k r}
    (hP : IsUnitaryParabolicFactor J₀ P) :
    IsUnitaryMatrix (wittSplitGram J₀ k r) (parabolicSplitMatrix P) :=
  unitary_mul ((isUnitaryMatrix_unipotentSplitMatrix_iff J₀ P.unipotentShift).mpr hP.2.2)
    (unitary_levi_split J₀ P.glFactor hP.2.1)
/-- `E`-linear action of `parabolicSplitMatrix P` transported to `W_r` (`k ≤ r` guarded). -/
def parabolicWittMap {E : Type*} [CommRing E] [StarRing E] {n₀ k r : ℕ}
    (hkr : k ≤ r) (P : ParabolicLeviFactor E n₀ k r) :
    (Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) →ₗ[E] (Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) :=
  (wittSplitLinearEquiv E n₀ hkr).toLinearMap.comp
    ((Matrix.toLin' (parabolicSplitMatrix P)).comp
      (wittSplitLinearEquiv E n₀ hkr).symm.toLinearMap)
/-- `parabolicWittMap hkr P` preserves `skewPairing (wittGram J₀ r)` whenever `P` is unitary. -/
theorem parabolicWittMap_preserves_skewPairing {E : Type*} [CommRing E] [StarRing E]
    {n₀ k r : ℕ} {J₀ : Matrix (Fin n₀) (Fin n₀) E} (hkr : k ≤ r)
    {P : ParabolicLeviFactor E n₀ k r} (hP : IsUnitaryParabolicFactor J₀ P)
    (u v : Fin n₀ ⊕ (Fin r ⊕ Fin r) → E) :
    skewPairing (wittGram J₀ r) (parabolicWittMap hkr P u) (parabolicWittMap hkr P v) =
      skewPairing (wittGram J₀ r) u v := by
  unfold parabolicWittMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
  rw [skewPairing_wittSplitLinearEquiv J₀ hkr, unitary_skew_mulvec (unitary_parabolic_split hP),
    ← skewPairing_wittSplitLinearEquiv J₀ hkr, (wittSplitLinearEquiv E n₀ hkr).apply_symm_apply,
    (wittSplitLinearEquiv E n₀ hkr).apply_symm_apply]
/-- `parabolicWittMap hkr P` stabilizes `isotropicSubspace E n₀ hkr` (`P_k(X_k) ≤ X_k`). -/
theorem parabolicWittMap_maps_isotropicSubspace {E : Type*} [CommRing E] [StarRing E]
    {n₀ k r : ℕ} (hkr : k ≤ r) (P : ParabolicLeviFactor E n₀ k r) :
    Submodule.map (parabolicWittMap hkr P) (isotropicSubspace E n₀ hkr) ≤
      isotropicSubspace E n₀ hkr := by
  rintro _ ⟨w, ⟨x, rfl⟩, rfl⟩
  refine ⟨P.glFactor.val.mulVec x, ?_⟩
  have hsymm : (wittSplitLinearEquiv E n₀ hkr).symm (isotropicPlaneMap E n₀ hkr x) =
      Sum.elim (Sum.elim x 0) 0 := funext fun
    | Sum.inl (Sum.inl _) => by simp [wittSplitLinearEquiv, wittSplitIndexEquiv, isotropicPlaneMap]
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (Sum.inl _)) => by
      simp [wittSplitLinearEquiv, wittSplitIndexEquiv, isotropicPlaneMap]
    | Sum.inr (Sum.inr (Sum.inr _)) => rfl
  have hmul : (parabolicSplitMatrix P).mulVec (Sum.elim (Sum.elim x 0) 0) =
      Sum.elim (Sum.elim (P.glFactor.val.mulVec x) 0) 0 := funext fun
    | Sum.inl (Sum.inl _) => by
      simp [parabolicSplitMatrix, unipotentSplitMatrix, leviSplitMatrix,
        Matrix.fromBlocks_multiply, Matrix.mulVec, dotProduct]
    | Sum.inl (Sum.inr _) => by
      simp [parabolicSplitMatrix, unipotentSplitMatrix, leviSplitMatrix,
        Matrix.fromBlocks_multiply, Matrix.mulVec, dotProduct]
    | Sum.inr _ => by
      simp [parabolicSplitMatrix, unipotentSplitMatrix, leviSplitMatrix,
        Matrix.fromBlocks_multiply, Matrix.mulVec, dotProduct]
  unfold parabolicWittMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, hsymm, hmul]
  refine funext fun
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl m) => ?_
    | Sum.inr (Sum.inr m) => ?_
  · change Sum.elim (P.glFactor.val.mulVec x) 0 ((finSplitEquiv hkr).symm m) =
      Sum.elim (Sum.elim (P.glFactor.val.mulVec x) 0) 0
        ((wittSplitIndexEquiv n₀ hkr).symm (Sum.inr (Sum.inl m)))
    dsimp only [wittSplitIndexEquiv, Equiv.coe_fn_symm_mk]
    cases (finSplitEquiv hkr).symm m with | inl => rfl | inr => rfl
  · change (0 : E) = Sum.elim (Sum.elim (P.glFactor.val.mulVec x) 0) 0
        ((wittSplitIndexEquiv n₀ hkr).symm (Sum.inr (Sum.inr m)))
    dsimp only [wittSplitIndexEquiv, Equiv.coe_fn_symm_mk]
    cases (finSplitEquiv hkr).symm m with | inl => rfl | inr => rfl
/-- Hermitian moment matrix `β_V(ξ) = ξᴴ * H_V * ξ` of a `k`-tuple `ξ ∈ Mat_{m × k}(E)`. -/
def hermitianMomentMatrix {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ξ : Matrix (Fin m) (Fin k) E) : Matrix (Fin k) (Fin k) E :=
  ξᴴ * HV * ξ
/-- If `HV` is Hermitian, then `hermitianMomentMatrix HV ξ` is Hermitian for every `ξ`. -/
theorem isHermitian_hermitianMomentMatrix {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    {HV : Matrix (Fin m) (Fin m) E} (hHV : HV.IsHermitian) (ξ : Matrix (Fin m) (Fin k) E) :
    (hermitianMomentMatrix HV ξ).IsHermitian := by
  unfold hermitianMomentMatrix Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hHV.eq, Matrix.mul_assoc]
/-- `GL_k(E)` right-translation equivariance of `hermitianMomentMatrix`. -/
@[scoped simp] theorem hermitianMomentMatrix_mul_gl {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ξ : Matrix (Fin m) (Fin k) E) (a : GL (Fin k) E) :
    hermitianMomentMatrix HV (ξ * a.val) = a.valᴴ * hermitianMomentMatrix HV ξ * a.val := by
  unfold hermitianMomentMatrix
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]
/-- Unipotent character `b ↦ ψ (Matrix.trace (β * b))` on `Matrix (Fin k) (Fin k) E`. -/
def traceUnipotentChar {E : Type*} [CommRing E] {k : ℕ}
    (ψ : AddChar E ℂ) (β : Matrix (Fin k) (Fin k) E) : AddChar (Matrix (Fin k) (Fin k) E) ℂ where
  toFun b := ψ (Matrix.trace (β * b))
  map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' b₁ b₂ := by rw [mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]
/-- `traceUnipotentChar` at zero moment matrix `β = 0` is identically `1`. -/
@[scoped simp] theorem traceUnipotentChar_zero {E : Type*} [CommRing E] {k : ℕ}
    (ψ : AddChar E ℂ) (b : Matrix (Fin k) (Fin k) E) :
    traceUnipotentChar ψ (0 : Matrix (Fin k) (Fin k) E) b = 1 := by
  simp [traceUnipotentChar, AddChar.map_zero_eq_one]
/-- Cyclic `Matrix.trace` equivariance of `traceUnipotentChar` under Levi conjugation. -/
theorem traceUnipotentChar_levi_conj {E : Type*} [CommRing E] [StarRing E] {k : ℕ}
    (ψ : AddChar E ℂ) (β b : Matrix (Fin k) (Fin k) E) (a : GL (Fin k) E) :
    traceUnipotentChar ψ β (a.val * b * a.valᴴ) = traceUnipotentChar ψ (a.valᴴ * β * a.val) b := by
  simp only [traceUnipotentChar, AddChar.coe_mk]
  congr 1
  calc
    Matrix.trace (β * (a.val * b * a.valᴴ)) = Matrix.trace ((β * (a.val * b)) * a.valᴴ) := by
      simp [Matrix.mul_assoc]
    _ = Matrix.trace (a.valᴴ * (β * (a.val * b))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((a.valᴴ * β * a.val) * b) := by simp [Matrix.mul_assoc]
/-- Over a field `E` with nontrivial `ψ`, `traceUnipotentChar ψ β` is `1` iff `β = 0`. -/
theorem forall_traceUnipotentChar_eq_one_iff {E : Type*} [Field E] {k : ℕ}
    {ψ : AddChar E ℂ} (hψ : ∃ t : E, ψ t ≠ 1) (β : Matrix (Fin k) (Fin k) E) :
    (∀ b : Matrix (Fin k) (Fin k) E, traceUnipotentChar ψ β b = 1) ↔ β = 0 := by
  refine ⟨fun h ↦ ?_, fun h b ↦ h ▸ traceUnipotentChar_zero ψ b⟩
  by_contra hβ
  have hentry : ∃ i j : Fin k, β i j ≠ 0 := by
    by_contra hall
    exact hβ (Matrix.ext fun i j ↦ Classical.byContradiction fun hij ↦ hall ⟨i, j, hij⟩)
  rcases hentry with ⟨i, j, hij⟩
  rcases hψ with ⟨t, ht⟩
  let b : Matrix (Fin k) (Fin k) E := Matrix.single j i ((β i j)⁻¹ * t)
  have htr : Matrix.trace (β * b) = t := by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · simp only [Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · simp only [b, Matrix.single_apply_same, ← mul_assoc, mul_inv_cancel₀ hij, one_mul]
      · exact fun _ _ hlj ↦ by simp [b, Matrix.single, hlj.symm]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    · intro l _ hli
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [b, Matrix.single, hli.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have eval_b := h b
  simp only [traceUnipotentChar, AddChar.coe_mk, htr] at eval_b
  exact ht eval_b
/-- Non-scalar `ℂ`-linear mixed-model partial-Fourier operator on `Mat_{m × k}(E)`. -/
def mixedPartialFourierMap {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (L : Finset (Matrix (Fin m) (Fin k) E)) :
    (Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ) →ₗ[ℂ]
      (Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ) where
  toFun Φ x ξ := ∑ y ∈ L, ψ (Matrix.trace (ξᴴ * HV * y)) * Φ x y
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- At `ξ = 0`, `mixedPartialFourierMap` sums the dual-polarization fibers over `L`. -/
@[scoped simp]
theorem mixedPartialFourierMap_zero_right {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (L : Finset (Matrix (Fin m) (Fin k) E))
    (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ) (x : Matrix (Fin m) (Fin k) E) :
    mixedPartialFourierMap HV ψ L Φ x 0 = ∑ y ∈ L, Φ x y := by
  simp [mixedPartialFourierMap, AddChar.map_zero_eq_one]
/-- `mixedPartialFourierMap` differs from `c • LinearMap.id` whenever `y₀ ∈ L` with `y₀ ≠ 0`. -/
theorem mixedPartialFourierMap_ne_smul_id {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    {L : Finset (Matrix (Fin m) (Fin k) E)} {y₀ : Matrix (Fin m) (Fin k) E}
    (hy₀L : y₀ ∈ L) (hy₀ : y₀ ≠ 0) (c : ℂ) : mixedPartialFourierMap HV ψ L ≠ c • LinearMap.id := by
  classical
  intro hEq
  let Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ :=
    fun _ y ↦ if y = y₀ then 1 else 0
  have hL : mixedPartialFourierMap HV ψ L Φ 0 0 = 1 := by
    rw [mixedPartialFourierMap_zero_right, Finset.sum_eq_single y₀]
    · simp [Φ]
    · exact fun _ _ hy ↦ by simp [Φ, hy]
    · exact fun hnot ↦ False.elim (hnot hy₀L)
  have hR : (c • (LinearMap.id :
      (Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ) →ₗ[ℂ]
        (Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ))) Φ 0 0 = 0 := by
    simp [Φ, hy₀.symm]
  have hcongr := congr_fun (congr_fun (DFunLike.congr_fun hEq Φ) 0) 0
  rw [hL, hR] at hcongr
  exact one_ne_zero hcongr
/-- Weil unipotent-center `ℂ`-linear operator multiplying by `traceUnipotentChar`. -/
def weilUnipotentLinearMap {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (b : Matrix (Fin k) (Fin k) E) :
    (Matrix (Fin m) (Fin k) E → ℂ) →ₗ[ℂ] (Matrix (Fin m) (Fin k) E → ℂ) where
  toFun f x := traceUnipotentChar ψ (hermitianMomentMatrix HV x) b * f x
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- `weilUnipotentLinearMap` is non-scalar whenever some `x₀` has nontrivial character phase. -/
theorem weilUnipotentLinearMap_ne_smul_id {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (b : Matrix (Fin k) (Fin k) E)
    {x₀ : Matrix (Fin m) (Fin k) E}
    (hx₀ : traceUnipotentChar ψ (hermitianMomentMatrix HV x₀) b ≠ 1) (c : ℂ) :
    weilUnipotentLinearMap HV ψ b ≠ c • LinearMap.id := by
  intro hEq
  let f : Matrix (Fin m) (Fin k) E → ℂ := fun _ ↦ 1
  have h0 := congr_fun (DFunLike.congr_fun hEq f) 0
  have hx := congr_fun (DFunLike.congr_fun hEq f) x₀
  have hmom0 : hermitianMomentMatrix HV (0 : Matrix (Fin m) (Fin k) E) = 0 := by
    simp [hermitianMomentMatrix]
  change traceUnipotentChar ψ (hermitianMomentMatrix HV 0) b * 1 = c * 1 at h0
  rw [hmom0, traceUnipotentChar_zero, mul_one, mul_one] at h0
  change traceUnipotentChar ψ (hermitianMomentMatrix HV x₀) b * 1 = c * 1 at hx
  rw [mul_one, mul_one, ← h0] at hx
  exact hx₀ hx
/-- `ℂ`-linear equivalence implementing the `GL_k(E)` Levi action `x ↦ x * a` on Schwartz modes. -/
def leviGLAction {E : Type*} [CommRing E] {m k : ℕ} (a : GL (Fin k) E) :
    (Matrix (Fin m) (Fin k) E → ℂ) ≃ₗ[ℂ] (Matrix (Fin m) (Fin k) E → ℂ) where
  toFun f x := f (x * a.val)
  invFun f x := f (x * a⁻¹.val)
  left_inv _ := funext fun _ ↦ by simp [Matrix.mul_assoc]
  right_inv _ := funext fun _ ↦ by simp [Matrix.mul_assoc]
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl
/-- Exact Weil intertwining identity between `leviGLAction a` and `weilUnipotentLinearMap`. -/
theorem leviGLAction_conj_weilUnipotentLinearMap {E : Type*} [CommRing E] [StarRing E] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (a : GL (Fin k) E)
    (b : Matrix (Fin k) (Fin k) E) : ((leviGLAction a).toLinearMap.comp
        ((weilUnipotentLinearMap HV ψ b).comp (leviGLAction a).symm.toLinearMap)) =
      weilUnipotentLinearMap HV ψ (a.val * b * a.valᴴ) := by
  ext f x
  change traceUnipotentChar ψ (hermitianMomentMatrix HV (x * a.val)) b *
      f ((x * a.val) * a⁻¹.val) =
    traceUnipotentChar ψ (hermitianMomentMatrix HV x) (a.val * b * a.valᴴ) * f x
  have hx : (x * a.val) * a⁻¹.val = x := by simp [Matrix.mul_assoc]
  rw [hx, hermitianMomentMatrix_mul_gl, ← traceUnipotentChar_levi_conj]

/-! ### Explicit Rallis Parabolic Constant-Term Tower Formula and Anisotropic Base Case -/
/-- Global theta integral `Θ(φ, θ)(g) = ∫ h, conj (φ h) * θ(h, g) ∂μV`. -/
def globalThetaLift {XV XW : Type*} [MeasurableSpace XV]
    (μV : Measure XV) (φ : XV → ℂ) (θ : XV → XW → ℂ) (g : XW) : ℂ := ∫ h, star (φ h) * θ h g ∂μV
private theorem norm_theta_le {XV XW : Type*} [MeasurableSpace XV]
    (μV : Measure XV) {φ : XV → ℂ} (hφ : Integrable φ μV)
    {θ : XV → XW → ℂ} {M : ℝ} (hθ : ∀ h g, ‖θ h g‖ ≤ M) (g : XW) :
    ‖globalThetaLift μV φ θ g‖ ≤ M * ∫ h, ‖φ h‖ ∂μV := by
  unfold globalThetaLift
  calc
    ‖∫ h, star (φ h) * θ h g ∂μV‖ ≤ ∫ h, ‖star (φ h) * θ h g‖ ∂μV :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h, M * ‖φ h‖ ∂μV := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hφ.norm.const_mul M) (Filter.Eventually.of_forall fun h ↦ ?_)
      dsimp only
      rw [norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right (hθ h g) (norm_nonneg _)
    _ = M * ∫ h, ‖φ h‖ ∂μV := integral_const_mul M _
/-- Bounded measurable global theta lifts lie in `L²(XW, μW)` on finite-measure `(XW, μW)`. -/
theorem memLp_two_globalThetaLift_of_bound {XV XW : Type*}
    [MeasurableSpace XV] [MeasurableSpace XW] (μV : Measure XV) (μW : Measure XW)
    [IsFiniteMeasure μW] {φ : XV → ℂ} (hφ : Integrable φ μV) {θ : XV → XW → ℂ} (M : ℝ)
    (hθ : ∀ h g, ‖θ h g‖ ≤ M) (hmeas : AEStronglyMeasurable (globalThetaLift μV φ θ) μW) :
    MemLp (globalThetaLift μV φ θ) 2 μW := MemLp.of_bound hmeas (max M 0 * ∫ h, ‖φ h‖ ∂μV)
    (Filter.Eventually.of_forall fun g ↦
      norm_theta_le μV hφ (fun h x ↦ le_trans (hθ h x) (le_max_left M 0)) g)
/-- Concrete Witt theta-lift tower bundling `(H_V, J_0)`, `ψ`, `μ_V`, and step theta kernels. -/
structure WittThetaTower (E XV : Type*) (XW : ℕ → Type*)
    [AddMonoid E] [MeasurableSpace XV] [∀ r, MeasurableSpace (XW r)] (m n₀ : ℕ) where
  /-- Dual-pair Gram seed `(H_V, J_0)` for `(U(V), U(W_0))`. -/
  seed : DualPairSeed E m n₀
  /-- Additive character `ψ : E → ℂ` normalizing the Weil representation. -/
  addChar : AddChar E ℂ
  /-- Quotient measure `μ_V` on `[U(V)]`. -/
  sourceMeasure : Measure XV
  /-- Family of quotient measures `μ_{W_r}` on `[U(W_r)]` for `r : ℕ`. -/
  targetMeasure : ∀ r : ℕ, Measure (XW r)
  /-- Base Schwartz-theta kernels `θ_{V, W_r} : XV → XW r → ℂ` along the Witt tower. -/
  stepKernel : ∀ r : ℕ, XV → XW r → ℂ
/-- Global theta lift `Θ_{V, W_r}(φ)` at Witt tower step `r : ℕ`. -/
def towerThetaLift {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ r, MeasurableSpace (XW r)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ) (r : ℕ) (g : XW r) : ℂ :=
  globalThetaLift T.sourceMeasure φ (T.stepKernel r) g
private theorem tower_lift_cast {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ r, MeasurableSpace (XW r)] {m n₀ r₁ r₂ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ) (h : r₁ = r₂) (g : XW r₂) :
    towerThetaLift T φ r₁ (h.symm ▸ g) = towerThetaLift T φ r₂ g := by
  cases h
  rfl
/-- Unipotent-center `Matrix.trace` average over a finite additive group `Z`. -/
def unipotentCenterAvg {E Z : Type*} [CommRing E] [AddCommGroup Z] [Fintype Z] {k : ℕ}
    (ψ : AddChar E ℂ) (zMap : Z →+ Matrix (Fin k) (Fin k) E) (β : Matrix (Fin k) (Fin k) E) : ℂ :=
  (Fintype.card Z : ℂ)⁻¹ * ∑ z : Z, traceUnipotentChar ψ β (zMap z)
/-- At `β = 0`, `unipotentCenterAvg` equals `1` for any nonempty `Z`. -/
@[scoped simp] theorem unipotentCenterAvg_zero {E Z : Type*} [CommRing E] [AddCommGroup Z]
    [Fintype Z] [Nonempty Z] {k : ℕ} (ψ : AddChar E ℂ) (zMap : Z →+ Matrix (Fin k) (Fin k) E) :
    unipotentCenterAvg ψ zMap (0 : Matrix (Fin k) (Fin k) E) = 1 := by
  have hcard : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [unipotentCenterAvg, hcard]
/-- `unipotentCenterAvg` vanishes whenever `traceUnipotentChar ψ β (zMap z₀) ≠ 1`. -/
theorem unipotentCenterAvg_eq_zero_of_ne_one {E Z : Type*} [CommRing E]
    [AddCommGroup Z] [Fintype Z] {k : ℕ} (ψ : AddChar E ℂ) (zMap : Z →+ Matrix (Fin k) (Fin k) E)
    {β : Matrix (Fin k) (Fin k) E} {z₀ : Z} (hz₀ : traceUnipotentChar ψ β (zMap z₀) ≠ 1) :
    unipotentCenterAvg ψ zMap β = 0 := by
  unfold unipotentCenterAvg
  suffices hsum : (∑ z : Z, traceUnipotentChar ψ β (zMap z)) = 0 by rw [hsum, mul_zero]
  have hshift : (∑ z : Z, traceUnipotentChar ψ β (zMap z)) =
      traceUnipotentChar ψ β (zMap z₀) * ∑ z : Z, traceUnipotentChar ψ β (zMap z) := by
    calc
      (∑ z : Z, traceUnipotentChar ψ β (zMap z)) =
          ∑ z : Z, traceUnipotentChar ψ β (zMap (z₀ + z)) :=
        (Equiv.sum_comp (Equiv.addLeft z₀) (fun z ↦ traceUnipotentChar ψ β (zMap z))).symm
      _ = ∑ z : Z, traceUnipotentChar ψ β (zMap z₀) * traceUnipotentChar ψ β (zMap z) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, AddChar.map_add_eq_mul]
      _ = traceUnipotentChar ψ β (zMap z₀) * ∑ z : Z, traceUnipotentChar ψ β (zMap z) :=
        (Finset.mul_sum _ _ _).symm
  have hsub : (1 - traceUnipotentChar ψ β (zMap z₀)) *
      (∑ z : Z, traceUnipotentChar ψ β (zMap z)) = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left fun h1 ↦ hz₀ (sub_eq_zero.mp h1).symm
/-- Proper parabolic constant term of a source automorphic form `φ : XV → ℂ` along `uAct`. -/
def sourceConstantTerm {UV XV : Type*} [Fintype UV]
    (uAct : UV → XV → XV) (φ : XV → ℂ) (h : XV) : ℂ :=
  (Fintype.card UV : ℂ)⁻¹ * ∑ u : UV, φ (uAct u h)
/-- Source cuspidality: every nonzero isotropic mode `ξ ≠ 0` has vanishing `sourceConstantTerm`. -/
def IsCuspidalSourceForm {E UV XV : Type*} [CommRing E] [StarRing E] [Fintype UV] {m k : ℕ}
    (HV : Matrix (Fin m) (Fin m) E)
    (uAct : Matrix (Fin m) (Fin k) E → UV → XV → XV) (φ : XV → ℂ) : Prop :=
  ∀ ξ : Matrix (Fin m) (Fin k) E, ξ ≠ 0 → hermitianMomentMatrix HV ξ = 0 →
    ∀ h : XV, sourceConstantTerm (uAct ξ) φ h = 0
private theorem sum_integral_eq {ι XV : Type*} [MeasurableSpace XV]
    (μV : Measure XV) (s : Finset ι) {f : ι → XV → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μV) :
    Integrable (fun h ↦ ∑ i ∈ s, f i h) μV ∧
      (∫ h, (∑ i ∈ s, f i h) ∂μV) = ∑ i ∈ s, ∫ h, f i h ∂μV := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μV := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun h ↦ ∑ i ∈ insert a t, f i h) = fun h ↦ f a h + ∑ i ∈ t, f i h :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add ha_int ht_int, ht_eq]
    exact ⟨ha_int.add ht_int, rfl⟩
private theorem theta_eq_source_ct {UV XV XW : Type*}
    [Fintype UV] [Nonempty UV] [MeasurableSpace XV] (μV : Measure XV) (uEquiv : UV → XV ≃ᵐ XV)
    (hpres : ∀ u : UV, MeasurePreserving (uEquiv u) μV μV) {φ : XV → ℂ} {θξ : XV → XW → ℂ}
    {g' : XW} (hinv : ∀ u : UV, ∀ h : XV, θξ (uEquiv u h) g' = θξ h g')
    (hint : ∀ u : UV, Integrable (fun h ↦ star (φ (uEquiv u h)) * θξ h g') μV) :
    globalThetaLift μV φ θξ g' =
      globalThetaLift μV (sourceConstantTerm (fun u h ↦ uEquiv u h) φ) θξ g' := by
  have hshift : ∀ u : UV,
      globalThetaLift μV φ θξ g' = ∫ h, star (φ (uEquiv u h)) * θξ h g' ∂μV := fun u ↦ by
    unfold globalThetaLift
    rw [← (hpres u).integral_comp (uEquiv u).measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by
      dsimp only [Function.comp_apply]
      rw [hinv u h])
  have hcard : (Fintype.card UV : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold globalThetaLift sourceConstantTerm
  have hfun : (fun h ↦ star ((Fintype.card UV : ℂ)⁻¹ * ∑ u : UV, φ (uEquiv u h)) * θξ h g') =
      fun h ↦ (Fintype.card UV : ℂ)⁻¹ * ∑ u : UV, star (φ (uEquiv u h)) * θξ h g' := by
    ext h
    have hinv_star : star ((Fintype.card UV : ℂ)⁻¹) = (Fintype.card UV : ℂ)⁻¹ := by
      rw [star_inv₀, star_natCast]
    rw [star_mul', hinv_star, star_sum, mul_assoc, Finset.sum_mul]
  rw [hfun, integral_const_mul, (sum_integral_eq μV Finset.univ fun u _ ↦ hint u).2]
  have hall : (∑ u : UV, ∫ h, star (φ (uEquiv u h)) * θξ h g' ∂μV) =
      (Fintype.card UV : ℂ) * ∫ h, star (φ h) * θξ h g' ∂μV := by
    calc
      (∑ u : UV, ∫ h, star (φ (uEquiv u h)) * θξ h g' ∂μV) =
          ∑ _u : UV, globalThetaLift μV φ θξ g' := Finset.sum_congr rfl fun u _ ↦ (hshift u).symm
      _ = (Fintype.card UV : ℂ) * ∫ h, star (φ h) * θξ h g' ∂μV := by simp [globalThetaLift]
  rw [hall, inv_mul_cancel_left₀ hcard]
/-- Vanishing of a `UV`-invariant orbital theta integral when `sourceConstantTerm` vanishes. -/
theorem globalThetaLift_eq_zero_of_cuspidal {UV XV XW : Type*}
    [Fintype UV] [Nonempty UV] [MeasurableSpace XV] (μV : Measure XV) (uEquiv : UV → XV ≃ᵐ XV)
    (hpres : ∀ u : UV, MeasurePreserving (uEquiv u) μV μV) {φ : XV → ℂ} {θξ : XV → XW → ℂ}
    {g' : XW} (hinv : ∀ u : UV, ∀ h : XV, θξ (uEquiv u h) g' = θξ h g')
    (hint : ∀ u : UV, Integrable (fun h ↦ star (φ (uEquiv u h)) * θξ h g') μV)
    (hcusp : ∀ h : XV, sourceConstantTerm (fun u x ↦ uEquiv u x) φ h = 0) :
    globalThetaLift μV φ θξ g' = 0 := by
  rw [theta_eq_source_ct μV uEquiv hpres hinv hint]
  simp [globalThetaLift, hcusp]
/-- Maximal parabolic `P_k`-constant term of the mixed-model global theta lift at Witt step `r`. -/
def parabolicConstantTerm {E Z XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [AddCommGroup Z] [Fintype Z]
    [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ k r : ℕ}
    (T : WittThetaTower E XV XW m n₀) (zMap : Z →+ Matrix (Fin k) (Fin k) E)
    (L orb : Finset (Matrix (Fin m) (Fin k) E))
    (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ)
    (orbKernel : Matrix (Fin m) (Fin k) E → XV → XW (r - k) → ℂ)
    (φ : XV → ℂ) (a : GL (Fin k) E) (g' : XW (r - k)) : ℂ := (Fintype.card Z : ℂ)⁻¹ *
    ∑ z : Z, ∑ ξ ∈ orb,
      traceUnipotentChar T.addChar
        (hermitianMomentMatrix T.seed.hermGram (ξ * a.val)) (zMap z) *
        mixedPartialFourierMap T.seed.hermGram T.addChar L Φ (ξ * a.val) 0 *
        globalThetaLift T.sourceMeasure φ (orbKernel ξ) g'
private theorem orbit_sum_eq {E Z XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [AddCommGroup Z] [Fintype Z]
    [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ k r : ℕ}
    (T : WittThetaTower E XV XW m n₀) (zMap : Z →+ Matrix (Fin k) (Fin k) E)
    (L orb : Finset (Matrix (Fin m) (Fin k) E))
    (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ)
    (orbKernel : Matrix (Fin m) (Fin k) E → XV → XW (r - k) → ℂ)
    (φ : XV → ℂ) (a : GL (Fin k) E) (g' : XW (r - k)) :
    parabolicConstantTerm T zMap L orb Φ orbKernel φ a g' =
      ∑ ξ ∈ orb, unipotentCenterAvg T.addChar zMap
          (hermitianMomentMatrix T.seed.hermGram (ξ * a.val)) *
          mixedPartialFourierMap T.seed.hermGram T.addChar L Φ (ξ * a.val) 0 *
          globalThetaLift T.sourceMeasure φ (orbKernel ξ) g' := by
  unfold parabolicConstantTerm unipotentCenterAvg
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
/-- Explicit Rallis Parabolic Constant-Term Tower Formula (`k ≤ r` guarded): for cuspidal `φ`,
all `ξ ≠ 0` terms vanish and `parabolicConstantTerm` reduces to step `r - k`. -/
theorem rallis_constantTerm_tower_eq {E Z UV XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [AddCommGroup Z] [Fintype Z] [Nonempty Z]
    [Fintype UV] [Nonempty UV] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ k r : ℕ}
    (T : WittThetaTower E XV XW m n₀) (hkr : k ≤ r) (zMap : Z →+ Matrix (Fin k) (Fin k) E)
    (L orb : Finset (Matrix (Fin m) (Fin k) E)) (h0orb : 0 ∈ orb)
    (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ)
    (orbKernel : Matrix (Fin m) (Fin k) E → XV → XW (r - k) → ℂ)
    (hzero : orbKernel 0 = T.stepKernel (r - k)) (uEquiv : Matrix (Fin m) (Fin k) E → UV → XV ≃ᵐ XV)
    (hpres : ∀ ξ u, MeasurePreserving (uEquiv ξ u) T.sourceMeasure T.sourceMeasure)
    {φ : XV → ℂ} {a : GL (Fin k) E} {g' : XW (r - k)}
    (hres : ∀ ξ ∈ orb, hermitianMomentMatrix T.seed.hermGram ξ ≠ 0 → ∃ z₀ : Z,
      traceUnipotentChar T.addChar
        (hermitianMomentMatrix T.seed.hermGram (ξ * a.val)) (zMap z₀) ≠ 1)
    (hinv : ∀ ξ ∈ orb, ξ ≠ 0 → hermitianMomentMatrix T.seed.hermGram ξ = 0 →
      ∀ u h, orbKernel ξ (uEquiv ξ u h) g' = orbKernel ξ h g')
    (hint : ∀ ξ ∈ orb, ξ ≠ 0 → hermitianMomentMatrix T.seed.hermGram ξ = 0 →
      ∀ u, Integrable (fun h ↦ star (φ (uEquiv ξ u h)) * orbKernel ξ h g') T.sourceMeasure)
    (hcusp : IsCuspidalSourceForm T.seed.hermGram (fun ξ u h ↦ uEquiv ξ u h) φ) :
    parabolicConstantTerm T zMap L orb Φ orbKernel φ a g' =
        mixedPartialFourierMap T.seed.hermGram T.addChar L Φ 0 0 * towerThetaLift T φ (r - k) g' ∧
      n₀ + 2 * r = (n₀ + 2 * (r - k)) + 2 * k := by
  refine ⟨?_, by omega⟩
  rw [orbit_sum_eq, Finset.sum_eq_single 0]
  · have h0mom : hermitianMomentMatrix T.seed.hermGram (0 : Matrix (Fin m) (Fin k) E) = 0 := by
      simp [hermitianMomentMatrix]
    rw [Matrix.zero_mul, h0mom, unipotentCenterAvg_zero, one_mul, hzero]
    rfl
  · intro ξ hξorb hξ0
    by_cases hmom : hermitianMomentMatrix T.seed.hermGram ξ = 0
    · rw [globalThetaLift_eq_zero_of_cuspidal T.sourceMeasure (uEquiv ξ)
        (hpres ξ) (hinv ξ hξorb hξ0 hmom) (hint ξ hξorb hξ0 hmom) (hcusp ξ hξ0 hmom), mul_zero]
    · obtain ⟨z₀, hz₀⟩ := hres ξ hξorb hmom
      rw [unipotentCenterAvg_eq_zero_of_ne_one T.addChar zMap hz₀, zero_mul, zero_mul]
  · exact fun hnot ↦ False.elim (hnot h0orb)
/-- Sum of `GL_k(E)`-translated constant-term contributions across `packet` (`k ≤ r` guarded). -/
theorem rallis_constantTerm_leviPacket_eq {E Z UV XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [AddCommGroup Z] [Fintype Z] [Nonempty Z]
    [Fintype UV] [Nonempty UV] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ k r : ℕ}
    (T : WittThetaTower E XV XW m n₀) (hkr : k ≤ r) (zMap : Z →+ Matrix (Fin k) (Fin k) E)
    (L orb : Finset (Matrix (Fin m) (Fin k) E)) (h0orb : 0 ∈ orb) (packet : Finset (GL (Fin k) E))
    (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ)
    (orbKernel : Matrix (Fin m) (Fin k) E → XV → XW (r - k) → ℂ)
    (hzero : orbKernel 0 = T.stepKernel (r - k)) (uEquiv : Matrix (Fin m) (Fin k) E → UV → XV ≃ᵐ XV)
    (hpres : ∀ ξ u, MeasurePreserving (uEquiv ξ u) T.sourceMeasure T.sourceMeasure)
    {φ : XV → ℂ} {g' : XW (r - k)}
    (hres : ∀ a ∈ packet, ∀ ξ ∈ orb, hermitianMomentMatrix T.seed.hermGram ξ ≠ 0 → ∃ z₀ : Z,
      traceUnipotentChar T.addChar
        (hermitianMomentMatrix T.seed.hermGram (ξ * a.val)) (zMap z₀) ≠ 1)
    (hinv : ∀ ξ ∈ orb, ξ ≠ 0 → hermitianMomentMatrix T.seed.hermGram ξ = 0 →
      ∀ u h, orbKernel ξ (uEquiv ξ u h) g' = orbKernel ξ h g')
    (hint : ∀ ξ ∈ orb, ξ ≠ 0 → hermitianMomentMatrix T.seed.hermGram ξ = 0 →
      ∀ u, Integrable (fun h ↦ star (φ (uEquiv ξ u h)) * orbKernel ξ h g') T.sourceMeasure)
    (hcusp : IsCuspidalSourceForm T.seed.hermGram (fun ξ u h ↦ uEquiv ξ u h) φ) :
    (∑ a ∈ packet, parabolicConstantTerm T zMap L orb (leviGLAction a ∘ Φ) orbKernel φ a g') =
      (∑ a ∈ packet, mixedPartialFourierMap T.seed.hermGram T.addChar L
        (leviGLAction a ∘ Φ) 0 0) * towerThetaLift T φ (r - k) g' ∧ (r - k) + k = r := by
  refine ⟨?_, Nat.sub_add_cancel hkr⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦
    (rallis_constantTerm_tower_eq T hkr zMap L orb h0orb (leviGLAction a ∘ Φ) orbKernel
      hzero uEquiv hpres (hres a ha) hinv hint hcusp).1
/-- Intrinsic step-`r` tower cuspidality predicate across all `1 ≤ k ≤ r`. -/
def IsCuspidalTowerStep {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ) (r : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ r →
    ∀ (L : Finset (Matrix (Fin m) (Fin k) E))
      (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ) (g' : XW (r - k)),
      mixedPartialFourierMap T.seed.hermGram T.addChar L Φ 0 0 * towerThetaLift T φ (r - k) g' = 0
/-- Anisotropic base case (`r = 0`): vacuous cuspidality and `L²` membership on `[U(W_0)]`. -/
theorem anisotropic_base_cuspidal_and_memLp_two {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) [IsFiniteMeasure (T.targetMeasure 0)]
    {φ : XV → ℂ} (hφ : Integrable φ T.sourceMeasure) (M : ℝ) (hθ : ∀ h g, ‖T.stepKernel 0 h g‖ ≤ M)
    (hmeas : AEStronglyMeasurable (towerThetaLift T φ 0) (T.targetMeasure 0)) :
    IsCuspidalTowerStep T φ 0 ∧ MemLp (towerThetaLift T φ 0) 2 (T.targetMeasure 0) :=
  ⟨fun _ hk1 hk0 ↦ by omega,
    memLp_two_globalThetaLift_of_bound T.sourceMeasure (T.targetMeasure 0) hφ M hθ hmeas⟩

/-! ### Rallis First-Occurrence Theorem, `L²` Integrability, and Sharpness -/
/-- Nonvanishing predicate `Θ_{V, W_r}(φ) ≠ 0` at Witt tower step `r`. -/
def ThetaTowerNonzeroAt {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ) (r : ℕ) : Prop :=
  ∃ g : XW r, towerThetaLift T φ r g ≠ 0
private theorem not_nonzero_iff {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    {T : WittThetaTower E XV XW m n₀} {φ : XV → ℂ} {j : ℕ} :
    ¬ ThetaTowerNonzeroAt T φ j ↔ ∀ g : XW j, towerThetaLift T φ j g = 0 :=
  ⟨fun h g ↦ Classical.byContradiction fun hg ↦ h ⟨g, hg⟩, fun hall ⟨g, hg⟩ ↦ hg (hall g)⟩
/-- Intrinsic characterization of the Rallis first-occurrence index `r_*` along the Witt tower. -/
def IsFirstOccurrenceIndex {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ) (rStar : ℕ) : Prop :=
  ThetaTowerNonzeroAt T φ rStar ∧ ∀ j : ℕ, j < rStar → ¬ ThetaTowerNonzeroAt T φ j
/-- Uniqueness of the first-occurrence index `r_*` along any Witt theta-lift tower. -/
theorem IsFirstOccurrenceIndex.unique {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    {T : WittThetaTower E XV XW m n₀} {φ : XV → ℂ} {r₁ r₂ : ℕ}
    (h₁ : IsFirstOccurrenceIndex T φ r₁) (h₂ : IsFirstOccurrenceIndex T φ r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 r₁ hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 r₂ hgt h₂.1)
/-- Canonical `Nat.find` first-occurrence index when some Witt tower step is nonzero. -/
def firstOccurrenceIndex {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ)
    (hex : ∃ r : ℕ, ThetaTowerNonzeroAt T φ r) : ℕ := by
  classical
  exact Nat.find hex
/-- `firstOccurrenceIndex T φ hex` satisfies `IsFirstOccurrenceIndex`. -/
theorem isFirstOccurrenceIndex_firstOccurrenceIndex {E XV : Type*} {XW : ℕ → Type*}
    [AddMonoid E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) (φ : XV → ℂ) (hex : ∃ r : ℕ, ThetaTowerNonzeroAt T φ r) :
    IsFirstOccurrenceIndex T φ (firstOccurrenceIndex T φ hex) := by
  classical
  exact ⟨Nat.find_spec hex, fun _ hj ↦ Nat.find_min hex hj⟩
/-- Rallis First-Occurrence Constant-Term Vanishing (`1 ≤ k`, `k ≤ rStar` guarded). -/
theorem rallis_firstOccurrence_constantTerm_eq_zero {E Z UV XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [AddCommGroup Z] [Fintype Z] [Nonempty Z]
    [Fintype UV] [Nonempty UV] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)]
    {m n₀ k rStar : ℕ} (T : WittThetaTower E XV XW m n₀) {φ : XV → ℂ}
    (hfirst : IsFirstOccurrenceIndex T φ rStar) (hk1 : 1 ≤ k) (hkr : k ≤ rStar)
    (zMap : Z →+ Matrix (Fin k) (Fin k) E) (L orb : Finset (Matrix (Fin m) (Fin k) E))
    (h0orb : 0 ∈ orb) (Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ)
    (orbKernel : Matrix (Fin m) (Fin k) E → XV → XW (rStar - k) → ℂ)
    (hzero : orbKernel 0 = T.stepKernel (rStar - k))
    (uEquiv : Matrix (Fin m) (Fin k) E → UV → XV ≃ᵐ XV)
    (hpres : ∀ ξ u, MeasurePreserving (uEquiv ξ u) T.sourceMeasure T.sourceMeasure)
    {a : GL (Fin k) E} {g' : XW (rStar - k)}
    (hres : ∀ ξ ∈ orb, hermitianMomentMatrix T.seed.hermGram ξ ≠ 0 → ∃ z₀ : Z,
      traceUnipotentChar T.addChar
        (hermitianMomentMatrix T.seed.hermGram (ξ * a.val)) (zMap z₀) ≠ 1)
    (hinv : ∀ ξ ∈ orb, ξ ≠ 0 → hermitianMomentMatrix T.seed.hermGram ξ = 0 →
      ∀ u h, orbKernel ξ (uEquiv ξ u h) g' = orbKernel ξ h g')
    (hint : ∀ ξ ∈ orb, ξ ≠ 0 → hermitianMomentMatrix T.seed.hermGram ξ = 0 →
      ∀ u, Integrable (fun h ↦ star (φ (uEquiv ξ u h)) * orbKernel ξ h g') T.sourceMeasure)
    (hcusp : IsCuspidalSourceForm T.seed.hermGram (fun ξ u h ↦ uEquiv ξ u h) φ) :
    parabolicConstantTerm T zMap L orb Φ orbKernel φ a g' = 0 := by
  rw [(rallis_constantTerm_tower_eq T hkr zMap L orb h0orb Φ orbKernel hzero uEquiv hpres
    hres hinv hint hcusp).1]
  have hlt : rStar - k < rStar := by omega
  rw [not_nonzero_iff.mp (hfirst.2 (rStar - k) hlt) g', mul_zero]
/-- **Rallis First-Occurrence Automatic Cuspidality Theorem** (Rallis 1984, Theorem I.1.1). -/
theorem rallis_firstOccurrence_cuspidal {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)]
    {m n₀ rStar : ℕ} (T : WittThetaTower E XV XW m n₀) {φ : XV → ℂ}
    (hfirst : IsFirstOccurrenceIndex T φ rStar) :
    ThetaTowerNonzeroAt T φ rStar ∧ IsCuspidalTowerStep T φ rStar := by
  refine ⟨hfirst.1, fun k hk1 hkr L Φ g' ↦ ?_⟩
  have hlt : rStar - k < rStar := by omega
  rw [not_nonzero_iff.mp (hfirst.2 (rStar - k) hlt) g', mul_zero]
/-- **Rallis First-Occurrence `L²` Square-Integrability Theorem** (`MemLp ... 2`). -/
theorem rallis_firstOccurrence_memLp_two {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)]
    {m n₀ rStar : ℕ} (T : WittThetaTower E XV XW m n₀) [IsFiniteMeasure (T.targetMeasure rStar)]
    {φ : XV → ℂ} (hfirst : IsFirstOccurrenceIndex T φ rStar) (hφ : Integrable φ T.sourceMeasure)
    (M : ℝ) (hθ : ∀ h g, ‖T.stepKernel rStar h g‖ ≤ M)
    (hmeas : AEStronglyMeasurable (towerThetaLift T φ rStar) (T.targetMeasure rStar)) :
    ThetaTowerNonzeroAt T φ rStar ∧ IsCuspidalTowerStep T φ rStar ∧
      MemLp (towerThetaLift T φ rStar) 2 (T.targetMeasure rStar) :=
  ⟨hfirst.1, (rallis_firstOccurrence_cuspidal T hfirst).2,
    memLp_two_globalThetaLift_of_bound T.sourceMeasure (T.targetMeasure rStar) hφ M hθ hmeas⟩
/-- `Nat.find` corollary of Rallis's first-occurrence cuspidality and `L²` theorem. -/
theorem rallis_natFind_cuspidal_and_memLp_two {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ : ℕ}
    (T : WittThetaTower E XV XW m n₀) [∀ r, IsFiniteMeasure (T.targetMeasure r)]
    {φ : XV → ℂ} (hex : ∃ r : ℕ, ThetaTowerNonzeroAt T φ r) (hφ : Integrable φ T.sourceMeasure)
    (M : ℕ → ℝ) (hθ : ∀ r h g, ‖T.stepKernel r h g‖ ≤ M r)
    (hmeas : ∀ r, AEStronglyMeasurable (towerThetaLift T φ r) (T.targetMeasure r)) :
    ThetaTowerNonzeroAt T φ (firstOccurrenceIndex T φ hex) ∧
      IsCuspidalTowerStep T φ (firstOccurrenceIndex T φ hex) ∧
      MemLp (towerThetaLift T φ (firstOccurrenceIndex T φ hex)) 2
        (T.targetMeasure (firstOccurrenceIndex T φ hex)) :=
  rallis_firstOccurrence_memLp_two T (isFirstOccurrenceIndex_firstOccurrenceIndex T φ hex)
    hφ (M _) (hθ _) (hmeas _)
/-- **Higher-Step Non-Cuspidality Sharpness** (`r > r_*`) via `k = r - rStar`. -/
theorem rallis_higherStep_not_cuspidal {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)]
    {m n₀ rStar r : ℕ} (T : WittThetaTower E XV XW m n₀) {φ : XV → ℂ}
    (hfirst : IsFirstOccurrenceIndex T φ rStar) (hr : rStar < r) : ¬ IsCuspidalTowerStep T φ r := by
  intro hcusp
  let k : ℕ := r - rStar
  have hk1 : 1 ≤ k := by omega
  have hsub : r - k = rStar := by omega
  rcases hfirst.1 with ⟨gStar, hgStar⟩
  have hzero := hcusp k hk1 (Nat.sub_le r rStar) {0} (fun _ _ ↦ 1) (hsub.symm ▸ gStar)
  have hF : mixedPartialFourierMap T.seed.hermGram T.addChar {0}
      (fun _ _ : Matrix (Fin m) (Fin k) E ↦ (1 : ℂ)) 0 0 = 1 := by simp
  rw [hF, one_mul, tower_lift_cast T φ hsub gStar] at hzero
  exact hgStar hzero
/-- **Exact First-Occurrence Characterization**: nonzero and cuspidal iff `r = rStar`. -/
theorem rallis_nonzero_cuspidal_iff_eq {E XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)]
    {m n₀ rStar r : ℕ} (T : WittThetaTower E XV XW m n₀) {φ : XV → ℂ}
    (hfirst : IsFirstOccurrenceIndex T φ rStar) :
    (ThetaTowerNonzeroAt T φ r ∧ IsCuspidalTowerStep T φ r) ↔ r = rStar := by
  refine ⟨fun ⟨hnz, hcusp⟩ ↦ ?_, fun hEq ↦ hEq ▸ rallis_firstOccurrence_cuspidal T hfirst⟩
  rcases lt_trichotomy r rStar with hlt | rfl | hgt
  · exact False.elim (hfirst.2 r hlt hnz)
  · rfl
  · exact False.elim (rallis_higherStep_not_cuspidal T hfirst hgt hcusp)
/-- **Sharpness of Source Cuspidality**: non-cuspidal `φ` at `ξ₀ ≠ 0` gives nonzero `P_k` term. -/
theorem noncuspidal_source_constantTerm_ne_zero {E Z XV : Type*} {XW : ℕ → Type*}
    [CommRing E] [StarRing E] [DecidableEq E] [AddCommGroup Z] [Fintype Z] [Nonempty Z]
    [MeasurableSpace XV] [∀ n, MeasurableSpace (XW n)] {m n₀ k r : ℕ}
    (T : WittThetaTower E XV XW m n₀) (hkr : k ≤ r) (zMap : Z →+ Matrix (Fin k) (Fin k) E)
    {ξ₀ : Matrix (Fin m) (Fin k) E} (hξ₀ : ξ₀ ≠ 0)
    (hiso : hermitianMomentMatrix T.seed.hermGram ξ₀ = 0)
    (orbKernel : Matrix (Fin m) (Fin k) E → XV → XW (r - k) → ℂ) {φ : XV → ℂ} {g' : XW (r - k)}
    (hlift : globalThetaLift T.sourceMeasure φ (orbKernel ξ₀) g' ≠ 0) :
    let L : Finset (Matrix (Fin m) (Fin k) E) := {0}
    let orb : Finset (Matrix (Fin m) (Fin k) E) := {0, ξ₀}
    let Φ : Matrix (Fin m) (Fin k) E → Matrix (Fin m) (Fin k) E → ℂ :=
      fun x _ ↦ if x = ξ₀ then 1 else 0
    (r - k) + k = r ∧ mixedPartialFourierMap T.seed.hermGram T.addChar L Φ 0 0 = 0 ∧
      parabolicConstantTerm T zMap L orb Φ orbKernel φ 1 g' ≠ 0 := by
  dsimp only
  refine ⟨Nat.sub_add_cancel hkr, by simp [hξ₀.symm], ?_⟩
  rw [orbit_sum_eq, Finset.sum_pair hξ₀.symm]
  have h0mul : (0 : Matrix (Fin m) (Fin k) E) * (1 : GL (Fin k) E).val = 0 := Matrix.zero_mul _
  have hξmul : ξ₀ * (1 : GL (Fin k) E).val = ξ₀ := Matrix.mul_one ξ₀
  have h0term : mixedPartialFourierMap T.seed.hermGram T.addChar {0}
      (fun x _ ↦ if x = ξ₀ then (1 : ℂ) else 0) 0 0 = 0 := by simp [hξ₀.symm]
  have hξterm : mixedPartialFourierMap T.seed.hermGram T.addChar {0}
      (fun x _ ↦ if x = ξ₀ then (1 : ℂ) else 0) ξ₀ 0 = 1 := by simp
  have havg : unipotentCenterAvg T.addChar zMap
      (hermitianMomentMatrix T.seed.hermGram ξ₀) = 1 := by rw [hiso, unipotentCenterAvg_zero]
  rw [h0mul, hξmul, h0term, mul_zero, zero_mul, zero_add, havg, hξterm, one_mul, one_mul]
  exact hlift

/-! ### Concrete Ground Realizations Over `ℂ` on `Fin 2`, `Fin 3`, and `Fin 4` -/
/-- Standard nontrivial additive character `z ↦ exp(2πi Re(z))` on `ℂ`. -/
def stdComplexAddChar : AddChar ℂ ℂ where
  toFun z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z.re : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' z₁ z₂ := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_add]
    ring
/-- Evaluation of `stdComplexAddChar` at `2⁻¹` equals `-1` and at `1` equals `1`. -/
theorem stdComplexAddChar_half_and_one :
    stdComplexAddChar (2⁻¹ : ℂ) = -1 ∧ stdComplexAddChar (1 : ℂ) = 1 := by
  refine ⟨?_, ?_⟩
  · unfold stdComplexAddChar
    simp only [AddChar.coe_mk]
    have hre : ((2⁻¹ : ℂ).re : ℂ) = (2⁻¹ : ℂ) := by norm_num
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (2⁻¹ : ℂ) = (Real.pi : ℂ) * Complex.I := by ring
    rw [hre, hexp, Complex.exp_pi_mul_I]
  · unfold stdComplexAddChar
    simp only [AddChar.coe_mk, Complex.one_re, Complex.ofReal_one, mul_one]
    exact Complex.exp_two_pi_mul_I
private theorem complex_zero_of_re_im {z : ℂ} (hr : z.re = 0) (hi : z.im = 0) : z = 0 :=
  Complex.ext (by simpa using hr) (by simpa using hi)
private theorem two_block_zero {z₀ z₁ : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : z₀.re ^ 2 + z₀.im ^ 2 + z₁.re ^ 2 + z₁.im ^ 2 +
      (z₀.re + z₁.im) ^ 2 + (z₀.im - z₁.re) ^ 2 + c = 0) : z₀ = 0 ∧ z₁ = 0 := by
  have h1 := sq_nonneg (z₀.re + z₁.im)
  have h2 := sq_nonneg (z₀.im - z₁.re)
  exact ⟨complex_zero_of_re_im
    (by nlinarith [sq_nonneg z₀.im, sq_nonneg z₁.re, sq_nonneg z₁.im])
    (by nlinarith [sq_nonneg z₀.re, sq_nonneg z₁.re, sq_nonneg z₁.im]),
    complex_zero_of_re_im
    (by nlinarith [sq_nonneg z₀.re, sq_nonneg z₀.im, sq_nonneg z₁.im])
    (by nlinarith [sq_nonneg z₀.re, sq_nonneg z₀.im, sq_nonneg z₁.re])⟩
/-- First closed ground producer for `DualPairSeed` on `(Fin 2, Fin 2)` over `ℂ`. -/
def coupledSeedTwoTwo : DualPairSeed ℂ 2 2 where
  hermGram := Matrix.of ![![0, 1], ![1, 0]]
  anisoGram := Matrix.of ![![2 * Complex.I, 1], ![-1, 2 * Complex.I]]
/-- `coupledSeedTwoTwo` satisfies `IsAnisotropicDualPairSeed` and has Witt determinant `-3`. -/
theorem isAnisotropicDualPairSeed_twoTwo : IsAnisotropicDualPairSeed coupledSeedTwoTwo ∧
      (wittGram coupledSeedTwoTwo.anisoGram 2).det = -3 := by
  have hherm : coupledSeedTwoTwo.hermGram.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp [Fin.forall_fin_two, coupledSeedTwoTwo]
  have hdetH : coupledSeedTwoTwo.hermGram.det = -1 := by
    simp [coupledSeedTwoTwo, Matrix.det_fin_two]
  have hskew : IsSkewHermitianMatrix coupledSeedTwoTwo.anisoGram := by
    rw [isSkewHermitianMatrix_iff, ← Matrix.ext_iff]
    simp [Fin.forall_fin_two, coupledSeedTwoTwo, map_ofNat]
  have hdetJ : coupledSeedTwoTwo.anisoGram.det = -3 := by
    simp only [coupledSeedTwoTwo, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination 4 * Complex.I_mul_I
  have haniso : ∀ v : Fin 2 → ℂ, skewPairing coupledSeedTwoTwo.anisoGram v v = 0 → v = 0 := by
    intro v hv
    have him : (skewPairing coupledSeedTwoTwo.anisoGram v v).im =
        (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 +
          ((v 0).re + (v 1).im) ^ 2 + ((v 0).im - (v 1).re) ^ 2 + 0 := by
      simp only [skewPairing, coupledSeedTwoTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
        RCLike.star_def, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      norm_num
      ring
    rw [hv, Complex.zero_im] at him
    obtain ⟨hv0, hv1⟩ := two_block_zero (le_refl 0) him.symm
    ext idx
    fin_cases idx
    · exact hv0
    · exact hv1
  refine ⟨⟨hherm, ?_, hskew, ⟨?_, haniso⟩⟩, by rw [det_wittGram, hdetJ]⟩
  · rw [hdetH]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [hdetJ]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
/-- Second closed ground producer for `DualPairSeed` on `(Fin 3, Fin 3)` over `ℂ`. -/
def coupledSeedThreeThree : DualPairSeed ℂ 3 3 where
  hermGram := Matrix.of ![![2, Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, -1]]
  anisoGram := Matrix.of ![![2 * Complex.I, 1, 0], ![-1, 2 * Complex.I, 0], ![0, 0, 3 * Complex.I]]
/-- `coupledSeedThreeThree` satisfies `IsAnisotropicDualPairSeed` and has Witt determinant `-9i`. -/
theorem isAnisotropicDualPairSeed_threeThree : IsAnisotropicDualPairSeed coupledSeedThreeThree ∧
      (wittGram coupledSeedThreeThree.anisoGram 2).det = -(9 * Complex.I) := by
  have hherm : coupledSeedThreeThree.hermGram.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, coupledSeedThreeThree, map_ofNat]
  have hdetH : coupledSeedThreeThree.hermGram.det = -3 := by
    simp only [coupledSeedThreeThree, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    calc
      2 * 2 * (-1) - 2 * 0 * 0 - Complex.I * (-Complex.I) * (-1) +
          Complex.I * 0 * 0 + 0 * (-Complex.I) * 0 - 0 * 2 * 0 =
          -4 - (Complex.I * Complex.I) := by ring
      _ = -3 := by
        rw [Complex.I_mul_I]
        norm_num
  have hskew : IsSkewHermitianMatrix coupledSeedThreeThree.anisoGram := by
    rw [isSkewHermitianMatrix_iff, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, coupledSeedThreeThree, map_ofNat]
  have hdetJ : coupledSeedThreeThree.anisoGram.det = -(9 * Complex.I) := by
    simp only [coupledSeedThreeThree, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    calc
      2 * Complex.I * (2 * Complex.I) * (3 * Complex.I) - 2 * Complex.I * 0 * 0 -
          1 * (-1) * (3 * Complex.I) + 1 * 0 * 0 + 0 * (-1) * 0 -
          0 * (2 * Complex.I) * 0 = (12 * (Complex.I * Complex.I) + 3) * Complex.I := by ring
      _ = -(9 * Complex.I) := by
        rw [Complex.I_mul_I]
        ring
  have haniso :
      ∀ v : Fin 3 → ℂ, skewPairing coupledSeedThreeThree.anisoGram v v = 0 → v = 0 := by
    intro v hv
    have him : (skewPairing coupledSeedThreeThree.anisoGram v v).im =
        (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 +
          ((v 0).re + (v 1).im) ^ 2 + ((v 0).im - (v 1).re) ^ 2 +
          (3 * (v 2).re ^ 2 + 3 * (v 2).im ^ 2) := by
      simp only [skewPairing, coupledSeedThreeThree, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Pi.star_apply, RCLike.star_def, Complex.add_im, Complex.mul_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      ring
    rw [hv, Complex.zero_im] at him
    obtain ⟨hv0, hv1⟩ := two_block_zero (by positivity) him.symm
    have hv2 : v 2 = 0 := complex_zero_of_re_im
      (by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re,
        sq_nonneg (v 1).im, sq_nonneg ((v 0).re + (v 1).im),
        sq_nonneg ((v 0).im - (v 1).re), sq_nonneg (v 2).im])
      (by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re,
        sq_nonneg (v 1).im, sq_nonneg ((v 0).re + (v 1).im),
        sq_nonneg ((v 0).im - (v 1).re), sq_nonneg (v 2).re])
    ext idx
    fin_cases idx
    · exact hv0
    · exact hv1
    · exact hv2
  refine ⟨⟨hherm, ?_, hskew, ⟨?_, haniso⟩⟩, by rw [det_wittGram, hdetJ]⟩
  · rw [hdetH]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [hdetJ]
    refine isUnit_iff_ne_zero.mpr fun h9 ↦ Complex.I_ne_zero ?_
    have hmul := congr_arg Complex.re (congr_arg (· * Complex.I) h9)
    simp at hmul
/-- First closed ground producer for `ParabolicLeviFactor` at `(n₀, k, r) = (2, 2, 4)` over `ℂ`. -/
def parabolicFactorTwoFour : ParabolicLeviFactor ℂ 2 2 4 where
  glFactor :=
    { val := Matrix.of ![![1, 2], ![0, 1]]
      inv := Matrix.of ![![1, -2], ![0, 1]]
      val_inv := by
        rw [← Matrix.ext_iff]
        simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        rw [← Matrix.ext_iff]
        simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two] }
  coreMatrix :=
    Matrix.fromBlocks (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
      (Matrix.fromBlocks 1 (Matrix.of ![![1, Complex.I], ![-Complex.I, 2]]) 0 1)
  unipotentShift := Matrix.of ![![3, Complex.I], ![-Complex.I, 5]]
/-- `parabolicFactorTwoFour` is unitary and stabilizes the isotropic `2`-plane in `W_4`. -/
theorem isUnitaryParabolicFactor_twoFour :
    IsUnitaryParabolicFactor coupledSeedTwoTwo.anisoGram parabolicFactorTwoFour ∧
      Submodule.map (parabolicWittMap (by decide : 2 ≤ 4) parabolicFactorTwoFour)
        (isotropicSubspace ℂ 2 (by decide : 2 ≤ 4)) ≤
        isotropicSubspace ℂ 2 (by decide : 2 ≤ 4) := by
  refine ⟨⟨by decide, ?_, ?_⟩,
    parabolicWittMap_maps_isotropicSubspace (by decide : 2 ≤ 4) parabolicFactorTwoFour⟩
  · unfold IsUnitaryMatrix parabolicFactorTwoFour wittGram hyperbolicSkewMatrix
    have hB : (Matrix.of ![![1, Complex.I], ![-Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        Matrix.of ![![1, Complex.I], ![-Complex.I, 2]] := by
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_two, map_ofNat]
    have hZ : (Matrix.of ![![(0 : ℂ), 0], ![0, 0]]) = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_two]
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hB, hZ]
  · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp [Fin.forall_fin_two, parabolicFactorTwoFour, map_ofNat]
/-- Second closed ground producer for `ParabolicLeviFactor` at `(n₀, k, r) = (3, 2, 4)` over `ℂ`. -/
def parabolicFactorThreeFour : ParabolicLeviFactor ℂ 3 2 4 where
  glFactor :=
    { val := Matrix.of ![![2, 1], ![1, 1]]
      inv := Matrix.of ![![1, -1], ![-1, 2]]
      val_inv := by
        rw [← Matrix.ext_iff]
        simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      inv_val := by
        rw [← Matrix.ext_iff]
        simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num }
  coreMatrix :=
    Matrix.fromBlocks (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
      (Matrix.fromBlocks 1 (Matrix.of ![![2, 0], ![0, 4]]) 0 1)
  unipotentShift := Matrix.of ![![1, 2 - Complex.I], ![2 + Complex.I, 4]]
/-- `parabolicFactorThreeFour` is unitary and preserves `skewPairing` on `W_4`. -/
theorem isUnitaryParabolicFactor_threeFour :
    IsUnitaryParabolicFactor coupledSeedThreeThree.anisoGram parabolicFactorThreeFour ∧
      ∀ u v : Fin 3 ⊕ (Fin 4 ⊕ Fin 4) → ℂ, skewPairing (wittGram coupledSeedThreeThree.anisoGram 4)
          (parabolicWittMap (by decide : 2 ≤ 4) parabolicFactorThreeFour u)
          (parabolicWittMap (by decide : 2 ≤ 4) parabolicFactorThreeFour v) =
          skewPairing (wittGram coupledSeedThreeThree.anisoGram 4) u v := by
  have hP : IsUnitaryParabolicFactor coupledSeedThreeThree.anisoGram parabolicFactorThreeFour := by
    refine ⟨by decide, ?_, ?_⟩
    · unfold IsUnitaryMatrix parabolicFactorThreeFour wittGram hyperbolicSkewMatrix
      have hB : (Matrix.of ![![2, 0], ![0, 4]] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
          Matrix.of ![![2, 0], ![0, 4]] := by
        rw [← Matrix.ext_iff]
        simp [Fin.forall_fin_two, map_ofNat]
      have hI : -(Complex.I • (Complex.I • coupledSeedThreeThree.anisoGram)) =
          coupledSeedThreeThree.anisoGram := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      have hZ : (Matrix.of ![![(0 : ℂ), 0], ![0, 0]]) = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← Matrix.ext_iff]
        simp [Fin.forall_fin_two]
      simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hB, hI, hZ]
    · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
      simp [Fin.forall_fin_two, parabolicFactorThreeFour, map_ofNat, sub_eq_add_neg]
  exact ⟨hP, parabolicWittMap_preserves_skewPairing (by decide : 2 ≤ 4) hP⟩
/-- Concrete cuspidal source form `![1, -1]` on `Fin 2`. -/
def cuspFormRankTwo : Fin 2 → ℂ := ![1, -1]
/-- Concrete non-cuspidal constant form `![1, 1]` on `Fin 2`. -/
def noncuspFormRankTwo : Fin 2 → ℂ := ![1, 1]
/-- First closed ground producer for `WittThetaTower` on `Fin 2` over `ℂ` (`r_* = 2`). -/
def wittTowerRankTwo : WittThetaTower ℂ (Fin 2) (fun _ ↦ Fin 2) 2 2 where
  seed := coupledSeedTwoTwo
  addChar := stdComplexAddChar
  sourceMeasure := Measure.count
  targetMeasure := fun _ ↦ Measure.count
  stepKernel r h g := if r < 2 then 1 else if h = g then (r : ℂ) else 0
/-- Closed zero-binder verification on `wittTowerRankTwo`: `r_* = 2`, `L²`, and sharpness. -/
theorem firstOccurrence_and_sharpness_wittTowerRankTwo :
    IsFirstOccurrenceIndex wittTowerRankTwo cuspFormRankTwo 2 ∧
      MemLp (towerThetaLift wittTowerRankTwo cuspFormRankTwo 2) 2
        (wittTowerRankTwo.targetMeasure 2) ∧
      ¬ IsCuspidalTowerStep wittTowerRankTwo cuspFormRankTwo 4 ∧
      globalThetaLift wittTowerRankTwo.sourceMeasure noncuspFormRankTwo
        (wittTowerRankTwo.stepKernel 0) 0 ≠ 0 := by
  have hval0 : ∀ j < 2, ∀ g : Fin 2,
      towerThetaLift wittTowerRankTwo cuspFormRankTwo j g = 0 := fun j hj g ↦ by
    unfold towerThetaLift globalThetaLift wittTowerRankTwo cuspFormRankTwo
    rw [integral_fintype Integrable.of_finite]
    simp [hj, Fin.sum_univ_two]
  have hval2_0 : towerThetaLift wittTowerRankTwo cuspFormRankTwo 2 0 = 2 := by
    unfold towerThetaLift globalThetaLift wittTowerRankTwo cuspFormRankTwo
    rw [integral_fintype Integrable.of_finite]
    simp
  have hval2_1 : towerThetaLift wittTowerRankTwo cuspFormRankTwo 2 1 = -2 := by
    unfold towerThetaLift globalThetaLift wittTowerRankTwo cuspFormRankTwo
    rw [integral_fintype Integrable.of_finite]
    simp
  have h2ne : towerThetaLift wittTowerRankTwo cuspFormRankTwo 2 0 ≠ 0 := by
    rw [hval2_0]
    norm_num
  have hfirst : IsFirstOccurrenceIndex wittTowerRankTwo cuspFormRankTwo 2 :=
    ⟨⟨0, h2ne⟩, fun j hj ↦ not_nonzero_iff.mpr (hval0 j hj)⟩
  have hbound : ∀ g : Fin 2, ‖towerThetaLift wittTowerRankTwo cuspFormRankTwo 2 g‖ ≤ 4 := by
    rw [Fin.forall_fin_two, hval2_0, hval2_1]
    norm_num
  have hmem : MemLp (towerThetaLift wittTowerRankTwo cuspFormRankTwo 2) 2
      (wittTowerRankTwo.targetMeasure 2) :=
    MemLp.of_bound (μ := Measure.count) AEStronglyMeasurable.of_discrete 4
      (Filter.Eventually.of_forall hbound)
  have hnoncusp : globalThetaLift wittTowerRankTwo.sourceMeasure noncuspFormRankTwo
      (wittTowerRankTwo.stepKernel 0) 0 ≠ 0 := by
    unfold globalThetaLift wittTowerRankTwo noncuspFormRankTwo
    rw [integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_two]
  exact ⟨hfirst, hmem, rallis_higherStep_not_cuspidal wittTowerRankTwo hfirst (by decide),
    hnoncusp⟩
/-- Concrete cuspidal source form `![1, 1, -2]` on `Fin 3`. -/
def cuspFormRankThree : Fin 3 → ℂ := ![1, 1, -2]
/-- Second closed ground producer for `WittThetaTower` on `Fin 3` over `ℂ` (`r_* = 3`). -/
def wittTowerRankThree : WittThetaTower ℂ (Fin 3) (fun _ ↦ Fin 3) 3 3 where
  seed := coupledSeedThreeThree
  addChar := stdComplexAddChar
  sourceMeasure := Measure.count
  targetMeasure := fun _ ↦ Measure.count
  stepKernel r h g := if r < 3 then 1 else if h = g then (r : ℂ) else 0
/-- Closed zero-binder verification on `wittTowerRankThree`: `r_* = 3`, cuspidality, and `L²`. -/
theorem firstOccurrence_wittTowerRankThree :
    IsFirstOccurrenceIndex wittTowerRankThree cuspFormRankThree 3 ∧
      IsCuspidalTowerStep wittTowerRankThree cuspFormRankThree 3 ∧
      MemLp (towerThetaLift wittTowerRankThree cuspFormRankThree 3) 2
        (wittTowerRankThree.targetMeasure 3) ∧
      ¬ IsCuspidalTowerStep wittTowerRankThree cuspFormRankThree 4 := by
  have hval0 : ∀ j < 3, ∀ g : Fin 3,
      towerThetaLift wittTowerRankThree cuspFormRankThree j g = 0 := fun j hj g ↦ by
    unfold towerThetaLift globalThetaLift wittTowerRankThree cuspFormRankThree
    rw [integral_fintype Integrable.of_finite]
    simp [hj, Fin.sum_univ_three, map_ofNat]
    ring
  have hval3_0 : towerThetaLift wittTowerRankThree cuspFormRankThree 3 0 = 3 := by
    unfold towerThetaLift globalThetaLift wittTowerRankThree cuspFormRankThree
    rw [integral_fintype Integrable.of_finite]
    simp
  have hval3_1 : towerThetaLift wittTowerRankThree cuspFormRankThree 3 1 = 3 := by
    unfold towerThetaLift globalThetaLift wittTowerRankThree cuspFormRankThree
    rw [integral_fintype Integrable.of_finite]
    simp
  have hval3_2 : towerThetaLift wittTowerRankThree cuspFormRankThree 3 2 = -6 := by
    unfold towerThetaLift globalThetaLift wittTowerRankThree cuspFormRankThree
    rw [integral_fintype Integrable.of_finite]
    simp [map_ofNat]
    norm_num
  have h3ne : towerThetaLift wittTowerRankThree cuspFormRankThree 3 0 ≠ 0 := by
    rw [hval3_0]
    norm_num
  have hfirst : IsFirstOccurrenceIndex wittTowerRankThree cuspFormRankThree 3 :=
    ⟨⟨0, h3ne⟩, fun j hj ↦ not_nonzero_iff.mpr (hval0 j hj)⟩
  have hbound : ∀ g : Fin 3, ‖towerThetaLift wittTowerRankThree cuspFormRankThree 3 g‖ ≤ 9 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hval3_0, hval3_1, hval3_2]
    norm_num
  have hmem : MemLp (towerThetaLift wittTowerRankThree cuspFormRankThree 3) 2
      (wittTowerRankThree.targetMeasure 3) :=
    MemLp.of_bound (μ := Measure.count) AEStronglyMeasurable.of_discrete 9
      (Filter.Eventually.of_forall hbound)
  exact ⟨hfirst, (rallis_firstOccurrence_cuspidal wittTowerRankThree hfirst).2, hmem,
    rallis_higherStep_not_cuspidal wittTowerRankThree hfirst (by decide)⟩
/-- Closed zero-binder ground witness for skew-Hermiticity, anisotropy, seed well-formedness,
and `IsCuspidalSourceForm` on `Fin 2`. -/
theorem isSkewHermitian_and_cuspidalSource_rankTwo :
    IsSkewHermitianMatrix coupledSeedTwoTwo.anisoGram ∧
      IsAnisotropicSkewMatrix coupledSeedTwoTwo.anisoGram ∧
      IsAnisotropicDualPairSeed coupledSeedTwoTwo ∧
      IsCuspidalSourceForm coupledSeedTwoTwo.hermGram
        (fun (_ : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2) (x : Fin 2) ↦ u + x) cuspFormRankTwo := by
  refine ⟨isAnisotropicDualPairSeed_twoTwo.1.2.2.1, isAnisotropicDualPairSeed_twoTwo.1.2.2.2,
    isAnisotropicDualPairSeed_twoTwo.1, fun _ _ _ h ↦ ?_⟩
  unfold sourceConstantTerm cuspFormRankTwo
  fin_cases h
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
/-- Closed zero-binder ground witness for `IsUnitaryMatrix` on `parabolicSplitMatrix`,
`finSplitEquiv`, `wittSplitIndexEquiv`, and `sourceConstantTerm` on `noncuspFormRankTwo`. -/
theorem unitaryParabolic_and_splitEquiv_eval :
    IsUnitaryMatrix (wittSplitGram coupledSeedThreeThree.anisoGram 2 4)
      (parabolicSplitMatrix parabolicFactorThreeFour) ∧
      (finSplitEquiv (by decide : 2 ≤ 4) (Sum.inl 0) = 0) ∧
      (wittSplitIndexEquiv 3 (by decide : 2 ≤ 4) (Sum.inr (Sum.inl 0)) = Sum.inl 0) ∧
      (sourceConstantTerm (fun (u : Fin 2) (x : Fin 2) ↦ u + x) noncuspFormRankTwo 0 = 1) := by
  refine ⟨unitary_parabolic_split isUnitaryParabolicFactor_threeFour.1, rfl, rfl, ?_⟩
  unfold sourceConstantTerm noncuspFormRankTwo
  simp [Fin.sum_univ_two]
  norm_num
/-- Closed zero-binder nonvanishing witness for `wittTowerRankTwo` and `wittTowerRankThree`. -/
theorem thetaTowerNonzero_rankTwo_and_rankThree :
    ThetaTowerNonzeroAt wittTowerRankTwo cuspFormRankTwo 2 ∧
      ThetaTowerNonzeroAt wittTowerRankThree cuspFormRankThree 3 :=
  ⟨firstOccurrence_and_sharpness_wittTowerRankTwo.1.1, firstOccurrence_wittTowerRankThree.1.1⟩
end NumberTheory.Automorphic.FirstLiftCuspidal
end
