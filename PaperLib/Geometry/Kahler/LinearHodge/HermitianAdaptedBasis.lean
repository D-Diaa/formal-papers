module

public import PaperLib.Geometry.Kahler.LinearHodge.HardLefschetz
public import PaperLib.Geometry.Kahler.LinearHodge.WirtingerCalibration

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# Adapted Hermitian Exterior Basis on Kähler Vector Spaces

Constructs the `(1, 0)`- and `(0, 1)`-adapted unitary frame and the induced orthonormal basis of
`ExteriorComplexSpace V k` associated with a `J`-adapted orthonormal basis `b` of a Kähler
vector space `(V, g, ω, J)`:

1. **Unitary frame and exterior basis (`adaptedComplexVec`, `adaptedExteriorVec`)**:
   defines `f_{2a} = (b_{2a} - i b_{2a+1}) / √2` (of type `(1, 0)`) and
   `f_{2a+1} = (b_{2a} + i b_{2a+1}) / √2` (of type `(0, 1)`), and proves that their wedge
   products `adaptedExteriorVec K b s hs` form an orthonormal basis of `ExteriorComplexSpace V k`
   adapted to `bidegreeSubspace K k p q`.
2. **Wedge pairing and bidegree vanishing (`kahlerWedgePairing_adaptedExteriorVec`,
   `kahlerWedgePairing_eq_zero_of_bidegree`)**:
   computes `kahlerWedgePairing` on `adaptedExteriorVec` via the inversion count `adaptedFinsetInv`
   and proves that the wedge pairing vanishes unless total bidegree
   `(p + p', q + q') = (dim_ℂ V, dim_ℂ V)`.

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.kahlerWedgePairing_exteriorComplexCast_right`,
  `kahlerWedgePairing_exteriorComplexCast_left`, `exteriorComplexCast_mem_bidegreeSubspace_iff`,
  `exteriorComplexCast_mem_primitiveSubspace_iff`, `baseChange_exteriorComplexSpace_injective`:
  degree-cast invariance and base-change injectivity.
- `Geometry.Kahler.LinearHodge.adaptedSwapParity`, `adaptedBothSet`, `adaptedEvenOnly`,
  `adaptedOddOnly`, `adaptedNoneSet`: parity-swapping involution and adapted index partitions.
- `Geometry.Kahler.LinearHodge.adaptedComplexVec`, `adaptedExteriorAlg`, `adaptedExteriorVec`,
  `adaptedExteriorVec_congr`, `inner_adaptedExteriorVec_eq_ite`, `span_adaptedExteriorVec_eq_top`,
  `adaptedExteriorVec_mem_bidegreeSubspace`, `expansion_adaptedExteriorVec`:
  orthonormal adapted `(p, q)`-basis construction and Fourier expansion.
- `Geometry.Kahler.LinearHodge.adaptedFinsetInv`, `kahlerWedgePairing_adaptedExteriorVec`,
  `kahlerWedgePairing_eq_zero_of_bidegree`:
  wedge pairing on the adapted basis and `(p + p', q + q') ≠ (n, n)` vanishing.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace RealInnerProductSpace
  TensorProduct WithLp

namespace Geometry.Kahler.LinearHodge

section CastAndAlgebraHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Right degree-cast invariance of `kahlerWedgePairing`. -/
@[simp]
theorem kahlerWedgePairing_exteriorComplexCast_right (K : KahlerVectorSpace V)
    {k l₁ l₂ : ℕ} (hl : l₁ = l₂) (h1 : k + l₁ = 2 * K.complexDim)
    (h2 : k + l₂ = 2 * K.complexDim) (α : ExteriorComplexSpace V k)
    (β : ExteriorComplexSpace V l₁) :
    kahlerWedgePairing K h2 α (exteriorComplexCast V hl β) = kahlerWedgePairing K h1 α β := by
  subst hl; rw [exteriorComplexCast_rfl]

/-- Left degree-cast invariance of `kahlerWedgePairing`. -/
@[simp]
theorem kahlerWedgePairing_exteriorComplexCast_left (K : KahlerVectorSpace V)
    {k₁ k₂ l : ℕ} (hk : k₁ = k₂) (h1 : k₁ + l = 2 * K.complexDim)
    (h2 : k₂ + l = 2 * K.complexDim) (α : ExteriorComplexSpace V k₁)
    (β : ExteriorComplexSpace V l) :
    kahlerWedgePairing K h2 (exteriorComplexCast V hk α) β = kahlerWedgePairing K h1 α β := by
  subst hk; rw [exteriorComplexCast_rfl]

/-- Degree-cast invariance of `(p, q)`-bidegree membership. -/
theorem exteriorComplexCast_mem_bidegreeSubspace_iff (K : KahlerVectorSpace V)
    {a b p q : ℕ} (h : a = b) (α : ExteriorComplexSpace V a) :
    exteriorComplexCast V h α ∈ bidegreeSubspace K b p q ↔ α ∈ bidegreeSubspace K a p q := by
  subst h; rw [exteriorComplexCast_rfl]

/-- Degree-cast invariance of primitive-subspace membership. -/
@[simp]
theorem exteriorComplexCast_mem_primitiveSubspace_iff (K : KahlerVectorSpace V)
    {a b : ℕ} (h : a = b) (α : ExteriorComplexSpace V a) :
    exteriorComplexCast V h α ∈ primitiveSubspace K b ↔ α ∈ primitiveSubspace K a := by
  subst h; rw [exteriorComplexCast_rfl]

private lemma complexifyL2_equivTensor {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ[ℝ] F) (x : ℂ ⊗[ℝ] E) :
    T.toContinuousLinearMap.complexifyL2 (WithLp.complexificationEquivTensorLeft x) =
      WithLp.complexificationEquivTensorLeft (T.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [WithLp.complexificationEquivTensorLeft_tmul_ofRealLI, map_smul,
      WithLp.complexificationOfRealLI_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal,
      LinearMap.baseChange_tmul, WithLp.complexificationEquivTensorLeft_tmul_ofRealLI,
      WithLp.complexificationOfRealLI_apply]; rfl
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]

private noncomputable def extAlgEquiv (k : ℕ) :
    ExteriorComplexSpace V k ≃ₗ[ℂ] ⋀[ℂ]^k (ℂ ⊗[ℝ] V) :=
  WithLp.complexificationEquivTensorLeft.symm.trans (TauCeti.exteriorPower.equivBaseChange ℂ k).symm

omit [FiniteDimensional ℝ V] in
private lemma coe_ofEq_ext {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (h : a = b) (x : ⋀[R]^a M) :
    ((LinearEquiv.ofEq (⋀[R]^a M) (⋀[R]^b M) (congrArg (fun n ↦ ⋀[R]^n M) h) x : ⋀[R]^b M) :
      _root_.ExteriorAlgebra R M) = (x : _root_.ExteriorAlgebra R M) := by
  subst h; rfl

omit [FiniteDimensional ℝ V] in
private lemma tmulConj_mul_tensor (x y : ℂ ⊗[ℝ] _root_.ExteriorAlgebra ℝ V) :
    TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V) (x * y) =
      TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V) x *
        TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V) y := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | tmul d b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.tmulConj_tmul, map_mul]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

omit [FiniteDimensional ℝ V] in
private lemma baseChangeEquiv_symm_extAlgEquiv (k : ℕ) (α : ExteriorComplexSpace V k) :
    (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm
        ((extAlgEquiv k α : ⋀[ℂ]^k (ℂ ⊗[ℝ] V)) : _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) =
      (⋀[ℝ]^k V).subtype.baseChange ℂ (WithLp.complexificationEquivTensorLeft.symm α) := by
  rw [← TauCeti.exteriorPower.subtype_baseChange_equivBaseChange, extAlgEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
private lemma tmulConj_baseChangeEquiv_extAlgEquiv (k : ℕ) (α : ExteriorComplexSpace V k) :
    (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm
        ((extAlgEquiv k (kahlerConj V k α) : ⋀[ℂ]^k (ℂ ⊗[ℝ] V)) :
          _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) =
      TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V)
        ((_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm
          ((extAlgEquiv k α : ⋀[ℂ]^k (ℂ ⊗[ℝ] V)) : _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V))) := by
  rw [baseChangeEquiv_symm_extAlgEquiv, baseChangeEquiv_symm_extAlgEquiv, kahlerConj_apply,
    LinearEquiv.symm_apply_apply, TauCeti.tmulConj_baseChange]

end CastAndAlgebraHelpers

/-! ### 1. Adapted Unitary Frame and Exterior Basis -/

section AdaptedComplexFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Parity-swapping involution on `Fin (2 * n)` exchanging `2a` and `2a + 1`. -/
def adaptedSwapParity {n : ℕ} (r : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if Even r.val then r.val + 1 else r.val - 1, by
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨a, ha⟩))]; omega
    · have hn : ¬ Even r.val := by rintro ⟨m, hm⟩; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h))]; omega⟩

/-- Explicit coordinate formula for `adaptedSwapParity`. -/
theorem adaptedSwapParity_val {n : ℕ} (r : Fin (2 * n)) :
    (adaptedSwapParity r).val = if Even r.val then r.val + 1 else r.val - 1 := by
  rfl

/-- `adaptedSwapParity` is an involution. -/
@[simp]
theorem adaptedSwapParity_swapParity {n : ℕ} (r : Fin (2 * n)) :
    adaptedSwapParity (adaptedSwapParity r) = r := by
  ext; dsimp [adaptedSwapParity]
  rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
  · have h1 : Even r.val := ⟨a, ha⟩
    have h2 : ¬ Even (r.val + 1) := by rintro ⟨m, hm⟩; omega
    simp only [h1, ↓reduceIte, h2]; omega
  · have h1 : ¬ Even r.val := by rintro ⟨m, hm⟩; omega
    have h2 : Even (r.val - 1) := ⟨a, by omega⟩
    simp only [h1, ↓reduceIte, h2]; omega

/-- `adaptedSwapParity` maps an even adapted index `2a` to `2a + 1`. -/
theorem adaptedSwapParity_even {n : ℕ} (a : Fin n) :
    adaptedSwapParity ⟨2 * a.val, by omega⟩ = (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n)) := by
  ext; dsimp [adaptedSwapParity]
  simp only [show Even (2 * a.val) from ⟨a.val, by omega⟩, ↓reduceIte]

/-- `adaptedSwapParity` maps an odd adapted index `2a + 1` to `2a`. -/
theorem adaptedSwapParity_odd {n : ℕ} (a : Fin n) :
    adaptedSwapParity ⟨2 * a.val + 1, by omega⟩ = (⟨2 * a.val, by omega⟩ : Fin (2 * n)) := by
  ext; dsimp [adaptedSwapParity]
  have h : ¬ Even (2 * a.val + 1) := by rintro ⟨m, hm⟩; omega
  simp only [h, ↓reduceIte]

/-- `adaptedSwapParity` is injective. -/
theorem adaptedSwapParity_injective {n : ℕ} :
    Function.Injective (adaptedSwapParity (n := n)) :=
  fun r s h ↦ by rw [← adaptedSwapParity_swapParity r, h, adaptedSwapParity_swapParity s]

/-- The `(1, 0)/(0, 1)` unitary basis vectors associated with an adapted orthonormal basis `b`:
`f_{2a} = (b_{2a} - i b_{2a+1}) / √2` and `f_{2a+1} = (b_{2a} + i b_{2a+1}) / √2`. -/
def adaptedComplexVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (r : Fin (2 * K.complexDim)) :
    ℂ ⊗[ℝ] V :=
  let a : Fin K.complexDim := ⟨r.val / 2, by omega⟩
  ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
    (if Even r.val then -Complex.I else Complex.I) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)

/-- Definitional expansion of `adaptedComplexVec`. -/
theorem adaptedComplexVec_def (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (r : Fin (2 * K.complexDim)) :
    adaptedComplexVec K b r =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * (r.val / 2), by omega⟩ +
        (if Even r.val then -Complex.I else Complex.I) ⊗ₜ[ℝ]
          b ⟨2 * (r.val / 2) + 1, by omega⟩) := by
  rfl

/-- Explicit formula for the `(1, 0)`-basis vector `f_{2a} = (b_{2a} - i b_{2a+1}) / √2`. -/
@[simp]
theorem adaptedComplexVec_even (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    adaptedComplexVec K b ⟨2 * a.val, by omega⟩ =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
        (-Complex.I) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) := by
  rw [adaptedComplexVec_def]
  simp only [show (2 * a.val) / 2 = a.val by omega,
    show Even (2 * a.val) from ⟨a.val, by omega⟩, ↓reduceIte]

/-- Explicit formula for the `(0, 1)`-basis vector `f_{2a+1} = (b_{2a} + i b_{2a+1}) / √2`. -/
@[simp]
theorem adaptedComplexVec_odd (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    adaptedComplexVec K b ⟨2 * a.val + 1, by omega⟩ =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
        Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) := by
  have hnot : ¬ Even (2 * a.val + 1) := by rintro ⟨m, hm⟩; omega
  rw [adaptedComplexVec_def]
  simp only [show (2 * a.val + 1) / 2 = a.val by omega, hnot, ↓reduceIte]

/-- Coefficient conjugation acts on `adaptedComplexVec` via `adaptedSwapParity`. -/
theorem tmulConj_adaptedComplexVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (r : Fin (2 * K.complexDim)) :
    TauCeti.tmulConj V (adaptedComplexVec K b r) =
      adaptedComplexVec K b (adaptedSwapParity r) := by
  dsimp only [adaptedComplexVec, adaptedSwapParity]
  have hdiv : (if Even r.val then r.val + 1 else r.val - 1) / 2 = r.val / 2 := by
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · simp only [show Even r.val from ⟨a, ha⟩, ↓reduceIte]; omega
    · have h : ¬ Even r.val := by rintro ⟨m, hm⟩; omega
      simp only [h, ↓reduceIte]; omega
  have hev : Even (if Even r.val then r.val + 1 else r.val - 1) ↔ ¬ Even r.val := by
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · have h1 : Even r.val := ⟨a, ha⟩
      have h2 : ¬ Even (r.val + 1) := by rintro ⟨m, hm⟩; omega
      simp [h1, h2]
    · have h1 : ¬ Even r.val := by rintro ⟨m, hm⟩; omega
      have h2 : Even (r.val - 1) := ⟨a, by omega⟩
      simp [h1, h2]
  simp only [map_smulₛₗ, map_add, TauCeti.tmulConj_tmul, map_one, map_inv₀, Complex.conj_ofReal,
    hdiv, apply_ite (starRingEnd ℂ), map_neg, Complex.conj_I, neg_neg, hev]
  by_cases hr : Even r.val <;> simp [hr]

private lemma J_baseChange_adaptedComplexVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩))
    (r : Fin (2 * K.complexDim)) :
    K.J.toLinearMap.baseChange ℂ (adaptedComplexVec K b r) =
      (if Even r.val then Complex.I else -Complex.I) • adaptedComplexVec K b r := by
  let a : Fin K.complexDim := ⟨r.val / 2, by omega⟩
  have hJ0 : K.J.toLinearMap (b ⟨2 * a.val, by omega⟩) = b ⟨2 * a.val + 1, by omega⟩ :=
    (hb a).symm
  have hJ1 : K.J.toLinearMap (b ⟨2 * a.val + 1, by omega⟩) = -b ⟨2 * a.val, by omega⟩ := by
    change K.J (b ⟨2 * a.val + 1, by omega⟩) = -b ⟨2 * a.val, by omega⟩
    rw [hb a, K.J.apply_apply]
  dsimp only [adaptedComplexVec]
  rw [map_smul, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hJ0, hJ1,
    TensorProduct.tmul_neg, smul_comm]
  refine congrArg (((Real.sqrt 2)⁻¹ : ℂ) • ·) ?_
  by_cases hr : Even r.val
  · simp only [hr, ↓reduceIte, smul_add, ← TensorProduct.neg_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, mul_neg, Complex.I_mul_I, neg_neg, a, add_comm]
  · simp only [hr, ↓reduceIte, smul_add, ← TensorProduct.neg_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, neg_mul, Complex.I_mul_I, neg_neg, a, add_comm]

private noncomputable def etaAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩) *
    _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)

private lemma etaAlg_mem_center (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    etaAlg K b a ∈ Subalgebra.center ℂ (_root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) :=
  TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even
    (by rw [_root_.ExteriorAlgebra.exteriorPower, pow_two]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))
    (by decide)

private noncomputable def etaProd (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (M : Finset (Fin K.complexDim)) :
    _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  M.noncommProd (etaAlg K b)
    (fun _ _ _ _ _ ↦ (Subalgebra.mem_center_iff.mp (etaAlg_mem_center K b _)) _)

private lemma ι_adaptedComplexVec_even_mul_odd (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨2 * a.val, by omega⟩) *
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨2 * a.val + 1, by omega⟩) =
      Complex.I • etaAlg K b a := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [sq, ← mul_inv, h2]
  set x₀ := _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩)
  set x₁ := _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)
  have hswap : x₁ * x₀ = -(x₀ * x₁) :=
    eq_neg_of_add_eq_zero_right (_root_.ExteriorAlgebra.ι_add_mul_swap _ _)
  have h0 : adaptedComplexVec K b ⟨2 * a.val, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℂ) •
      ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ + (-Complex.I) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) :=
    adaptedComplexVec_even K b a
  have h1 : adaptedComplexVec K b ⟨2 * a.val + 1, by omega⟩ = ((Real.sqrt 2)⁻¹ : ℂ) •
      ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ + Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) :=
    adaptedComplexVec_odd K b a
  rw [h0, h1, map_smul, map_smul, map_add, map_add,
    show (-Complex.I) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩ =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    show Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩ =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul, smul_mul_smul_comm, ← sq, hsq]
  change (2⁻¹ : ℂ) • ((x₀ + (-Complex.I) • x₁) * (x₀ + Complex.I • x₁)) = Complex.I • (x₀ * x₁)
  rw [add_mul, mul_add, mul_add, _root_.ExteriorAlgebra.ι_sq_zero,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    _root_.ExteriorAlgebra.ι_sq_zero, hswap, smul_neg, neg_smul, neg_neg, smul_zero, zero_add,
    smul_zero, add_zero, ← two_smul ℂ, smul_smul]; norm_num

private lemma prod_list_ι_mem_exteriorPower {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (l : List M) : (l.map (_root_.ExteriorAlgebra.ι R)).prod ∈ ⋀[R]^l.length M := by
  induction l with
  | nil => simp [_root_.ExteriorAlgebra.exteriorPower]
  | cons a t ih =>
    simpa only [List.map_cons, List.prod_cons, List.length_cons] using
      TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower a ih

/-- Exterior-algebra product `∏_{r ∈ s} ι(f_r)` in `ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)`. -/
def adaptedExteriorAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (s : Finset (Fin (2 * K.complexDim))) :
    _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  ((s.sort (· ≤ ·)).map (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r))).prod

/-- Unfolding identity for `adaptedExteriorAlg`. -/
theorem adaptedExteriorAlg_def (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (s : Finset (Fin (2 * K.complexDim))) :
    adaptedExteriorAlg K b s =
      ((s.sort (· ≤ ·)).map
        (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r))).prod := by
  rfl

private abbrev eAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (s : Finset (Fin (2 * K.complexDim))) :
    _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  adaptedExteriorAlg K b s

private lemma eAlg_mem_exteriorPower (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (s : Finset (Fin (2 * K.complexDim))) :
    eAlg K b s ∈ ⋀[ℂ]^s.card (ℂ ⊗[ℝ] V) := by
  have hlen : ((s.sort (· ≤ ·)).map (adaptedComplexVec K b)).length = s.card := by simp
  dsimp only [eAlg]
  rw [adaptedExteriorAlg_def,
    show (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r)) =
      _root_.ExteriorAlgebra.ι ℂ ∘ adaptedComplexVec K b from rfl, ← List.map_map, ← hlen]
  exact prod_list_ι_mem_exteriorPower _

/-- The adapted exterior basis element `⋀_{r ∈ s} f_r ∈ ExteriorComplexSpace V k` in ascending
order of indices. -/
def adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (s : Finset (Fin (2 * K.complexDim)))
    {k : ℕ} (hs : s.card = k) : ExteriorComplexSpace V k :=
  (extAlgEquiv k).symm ⟨eAlg K b s, by rw [← hs]; exact eAlg_mem_exteriorPower K b s⟩

/-- Congruence of `adaptedExteriorVec` with respect to equal index sets and cardinality proofs. -/
theorem adaptedExteriorVec_congr (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) {k : ℕ}
    {s t : Finset (Fin (2 * K.complexDim))} (hs : s.card = k) (ht : t.card = k) (hst : s = t) :
    adaptedExteriorVec K b s hs = adaptedExteriorVec K b t ht := by
  subst hst; rfl

private lemma eAlg_eq_ιMulti (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (s : Finset (Fin (2 * K.complexDim)))
    {k : ℕ} (hs : s.card = k) :
    (⟨eAlg K b s, by rw [← hs]; exact eAlg_mem_exteriorPower K b s⟩ : ⋀[ℂ]^k (ℂ ⊗[ℝ] V)) =
      exteriorPower.ιMulti ℂ k
        (fun i ↦ adaptedComplexVec K b ((s.sort (· ≤ ·))[i.val]'(by simp [hs]))) := by
  apply Subtype.ext
  rw [exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply]
  dsimp only [eAlg]
  rw [adaptedExteriorAlg_def]
  have hlen : (s.sort (· ≤ ·)).length = k := by simp [hs]
  refine congrArg List.prod (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_)
  simp

private lemma baseChange_equivBaseChange_inner (k : ℕ) (u w : Fin k → ℂ ⊗[ℝ] V) :
    LinearMap.BilinForm.baseChange ℂ (innerₗ (⋀[ℝ]^k V))
        (TauCeti.exteriorPower.equivBaseChange ℂ k (exteriorPower.ιMulti ℂ k u))
        (TauCeti.exteriorPower.equivBaseChange ℂ k (exteriorPower.ιMulti ℂ k w)) =
      (Matrix.of fun i j ↦ LinearMap.BilinForm.baseChange ℂ (innerₗ V) (u j) (w i)).det := by
  let B₁ : LinearMap.BilinForm ℂ (⋀[ℂ]^k (ℂ ⊗[ℝ] V)) :=
    (LinearMap.BilinForm.baseChange ℂ (innerₗ (⋀[ℝ]^k V))).compl₁₂
      (TauCeti.exteriorPower.equivBaseChange ℂ k).toLinearMap
      (TauCeti.exteriorPower.equivBaseChange ℂ k).toLinearMap
  let B₂ : LinearMap.BilinForm ℂ (⋀[ℂ]^k (ℂ ⊗[ℝ] V)) :=
    (LinearMap.BilinForm.baseChange ℂ (innerₗ V)).exteriorPower k
  suffices hB : B₁ = B₂ by
    simpa [B₁, B₂, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti] using
      LinearMap.congr_fun₂ hB (exteriorPower.ιMulti ℂ k u) (exteriorPower.ιMulti ℂ k w)
  have hspan : ∀ z : ⋀[ℂ]^k (ℂ ⊗[ℝ] V),
      z ∈ Submodule.span ℂ (Set.range fun v : Fin k → V ↦
        (TauCeti.exteriorPower.equivBaseChange ℂ k).symm (1 ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k v)) := by
    intro z
    have h1 : TauCeti.exteriorPower.equivBaseChange ℂ k z ∈
        Submodule.span ℂ (Set.range fun v : Fin k → V ↦
          (1 : ℂ) ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k v) := by
      induction TauCeti.exteriorPower.equivBaseChange ℂ k z using TensorProduct.inductionOn with
      | tmul c a =>
        have ha : a ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
          rw [exteriorPower.ιMulti_span]; trivial
        induction ha using Submodule.span_induction with
        | mem _ hv =>
          obtain ⟨v, rfl⟩ := hv
          rw [show c ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k v =
              c • ((1 : ℂ) ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k v) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h1 h2
        | smul r _ _ h1 =>
          rw [← TensorProduct.smul_tmul, ← Complex.coe_smul]; exact Submodule.smul_mem _ _ h1
      | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    have hmap := Submodule.mem_map_of_mem
      (f := (TauCeti.exteriorPower.equivBaseChange ℂ k).symm.toLinearMap) h1
    have hz_eq : ((TauCeti.exteriorPower.equivBaseChange ℂ k).symm.toLinearMap)
        (TauCeti.exteriorPower.equivBaseChange ℂ k z) = z :=
      (TauCeti.exteriorPower.equivBaseChange ℂ k).symm_apply_apply z
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hz_eq ▸ hmap
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction hspan x, hspan y using Submodule.span_induction₂ with
  | mem_mem _ _ hxv hyv =>
    obtain ⟨v, rfl⟩ := hxv; obtain ⟨w', rfl⟩ := hyv
    simp only [B₁, B₂, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.BilinForm.baseChange_tmul]
    rw [← TauCeti.exteriorPower_innerₗ, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti,
      TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti,
      TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul, one_smul,
      LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, mul_one, Algebra.smul_def, mul_one,
      RingHom.map_det]
    congr 1; ext i j
    simp [LinearMap.BilinForm.baseChange_tmul]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h1 h2 => simp [map_add, h1, h2]
  | add_right _ _ _ _ _ _ h1 h2 => simp [map_add, h1, h2]
  | smul_left _ _ _ _ _ h1 => simp [map_smul, h1]
  | smul_right _ _ _ _ _ h1 => simp [map_smul, h1]

omit [FiniteDimensional ℝ V] in
private lemma tmulConj_equivBaseChange_ιMulti (k : ℕ) (u : Fin k → ℂ ⊗[ℝ] V) :
    TauCeti.tmulConj (⋀[ℝ]^k V)
        (TauCeti.exteriorPower.equivBaseChange ℂ k (exteriorPower.ιMulti ℂ k u)) =
      TauCeti.exteriorPower.equivBaseChange ℂ k
        (exteriorPower.ιMulti ℂ k (fun i ↦ TauCeti.tmulConj V (u i))) := by
  refine TauCeti.exteriorPower.baseChange_subtype_injective ℂ k ?_
  rw [← TauCeti.tmulConj_baseChange, TauCeti.exteriorPower.subtype_baseChange_equivBaseChange,
    TauCeti.exteriorPower.subtype_baseChange_equivBaseChange,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply, _root_.ExteriorAlgebra.ιMulti_apply]
  suffices hlist : ∀ l : List (ℂ ⊗[ℝ] V),
      TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V)
          ((_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm
            (l.map (_root_.ExteriorAlgebra.ι ℂ)).prod) =
        (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm
          ((l.map (fun v ↦ _root_.ExteriorAlgebra.ι ℂ (TauCeti.tmulConj V v))).prod) by
    simpa [List.map_ofFn, Function.comp_def] using hlist (List.ofFn u)
  intro l; induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def,
      TauCeti.tmulConj_tmul, map_one]
  | cons v t ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, tmulConj_mul_tensor, ih]
    congr 1; rw [_root_.ExteriorAlgebra.baseChangeEquiv_symm_ι,
      _root_.ExteriorAlgebra.baseChangeEquiv_symm_ι, TauCeti.tmulConj_baseChange]

private lemma sesq_adaptedComplexVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (r s : Fin (2 * K.complexDim)) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V)
        (adaptedComplexVec K b r) (adaptedComplexVec K b s) =
      if r = s then 1 else 0 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [sq, ← mul_inv, h2]
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have h12 : (⟨2 * (r.val / 2), by omega⟩ : Fin (2 * K.complexDim)) ≠
      ⟨2 * (s.val / 2) + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h21 : (⟨2 * (r.val / 2) + 1, by omega⟩ : Fin (2 * K.complexDim)) ≠
      ⟨2 * (s.val / 2), by omega⟩ := by simp [Fin.ext_iff]; omega
  dsimp only [adaptedComplexVec]
  simp only [map_smulₛₗ, LinearMap.smul_apply, map_add, LinearMap.add_apply,
    LinearMap.BilinForm.sesqComplexification_tmul_tmul, map_one, smul_eq_mul, innerₗ_apply_apply,
    hb, h12, h21, ↓reduceIte, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
    RingHom.id_apply, map_inv₀, Complex.conj_ofReal]
  rcases eq_or_ne (r.val / 2) (s.val / 2) with hdiv | hdiv
  · have h11 : (⟨2 * (r.val / 2), by omega⟩ : Fin (2 * K.complexDim)) =
        ⟨2 * (s.val / 2), by omega⟩ := Fin.ext (by simp [hdiv])
    have h22 : (⟨2 * (r.val / 2) + 1, by omega⟩ : Fin (2 * K.complexDim)) =
        ⟨2 * (s.val / 2) + 1, by omega⟩ := Fin.ext (by simp [hdiv])
    simp only [h11, h22, ↓reduceIte, Complex.ofReal_one, mul_one]
    by_cases hr : Even r.val <;> by_cases hs : Even s.val
    · have hrs : r = s := Fin.ext (by rcases hr with ⟨a, ha⟩; rcases hs with ⟨c, hc⟩; omega)
      simp only [hrs, ↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs)), map_neg, Complex.conj_I, neg_neg]
      ring_nf; simp [hsq]; norm_num
    · have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
      simp only [hrs, ↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)), map_neg, Complex.conj_I, neg_neg]
      ring_nf; simp [hsq, Complex.I_sq]
    · have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
      simp only [hrs, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs)), Complex.conj_I]
      ring_nf; simp [hsq, Complex.I_sq]
    · have hrs : r = s := Fin.ext (by
        rcases Nat.even_or_odd r.val with hr' | ⟨a, ha⟩
        · exact False.elim (hr hr')
        rcases Nat.even_or_odd s.val with hs' | ⟨c, hc⟩
        · exact False.elim (hs hs')
        omega)
      simp only [hrs, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)), Complex.conj_I]
      ring_nf; simp [hsq]; norm_num
  · have h11 : (⟨2 * (r.val / 2), by omega⟩ : Fin (2 * K.complexDim)) ≠
        ⟨2 * (s.val / 2), by omega⟩ := by simp [Fin.ext_iff]; omega
    have h22 : (⟨2 * (r.val / 2) + 1, by omega⟩ : Fin (2 * K.complexDim)) ≠
        ⟨2 * (s.val / 2) + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hrs : r ≠ s := fun h ↦ hdiv (by rw [h])
    simp [h11, h22, hrs]

/-- Orthonormality of the adapted exterior basis vectors `adaptedExteriorVec`. -/
theorem inner_adaptedExteriorVec_eq_ite (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) {k : ℕ}
    (s t : Finset (Fin (2 * K.complexDim))) (hs : s.card = k) (ht : t.card = k) :
    ⟪adaptedExteriorVec K b s hs, adaptedExteriorVec K b t ht⟫_ℂ = if s = t then 1 else 0 := by
  dsimp only [adaptedExteriorVec, extAlgEquiv]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    inner_complexificationEquivTensorLeft, LinearMap.BilinForm.sesqComplexification_apply]
  rw [eAlg_eq_ιMulti K b s hs, eAlg_eq_ιMulti K b t ht, tmulConj_equivBaseChange_ιMulti,
    baseChange_equivBaseChange_inner]
  have hrow (i j : Fin k) : LinearMap.BilinForm.baseChange ℂ (innerₗ V)
      (TauCeti.tmulConj V (adaptedComplexVec K b ((s.sort (· ≤ ·))[j.val]'(by simp [hs]))))
      (adaptedComplexVec K b ((t.sort (· ≤ ·))[i.val]'(by simp [ht]))) =
      if (s.sort (· ≤ ·))[j.val]'(by simp [hs]) = (t.sort (· ≤ ·))[i.val]'(by simp [ht])
      then 1 else 0 := by
    rw [← LinearMap.BilinForm.sesqComplexification_apply, sesq_adaptedComplexVec]
  have hmat : (Matrix.of fun i j : Fin k ↦ LinearMap.BilinForm.baseChange ℂ (innerₗ V)
      (TauCeti.tmulConj V (adaptedComplexVec K b ((s.sort (· ≤ ·))[j.val]'(by simp [hs]))))
      (adaptedComplexVec K b ((t.sort (· ≤ ·))[i.val]'(by simp [ht])))) =
      Matrix.of fun i j : Fin k ↦
        if (s.sort (· ≤ ·))[j.val]'(by simp [hs]) = (t.sort (· ≤ ·))[i.val]'(by simp [ht])
        then (1 : ℂ) else 0 := Matrix.ext fun i j ↦ hrow i j
  rw [hmat]
  by_cases hst : s = t
  · subst hst; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hnodup := s.sort_nodup (· ≤ ·)
    have hid : (Matrix.of fun i j : Fin k ↦
        if (s.sort (· ≤ ·))[j.val]'(by simp [hs]) =
            (s.sort (· ≤ ·))[i.val]'(by simp [hs]) then (1 : ℂ) else 0) = 1 := by
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
      have hiff : (s.sort (· ≤ ·))[j.val]'(by simp [hs]) =
          (s.sort (· ≤ ·))[i.val]'(by simp [hs]) ↔ i = j := by
        rw [List.Nodup.getElem_inj_iff hnodup]
        exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp [hiff]
    rw [hid, Matrix.det_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hst h))]
    have hnot : ¬ s ⊆ t := fun hsub ↦ hst (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨r, hrs, hrt⟩ := Finset.not_subset.mp hnot
    obtain ⟨j, hjlen, rfl⟩ := List.mem_iff_getElem.mp ((s.mem_sort (· ≤ ·)).mpr hrs)
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨j, by simpa [hs] using hjlen⟩ fun i ↦ ?_
    have hmem : (t.sort (· ≤ ·))[i.val]'(by simp [ht]) ∈ t :=
      (t.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hne : (s.sort (· ≤ ·))[j] ≠ (t.sort (· ≤ ·))[i.val]'(by simp [ht]) :=
      fun heq ↦ hrt (heq ▸ hmem)
    simp [hne]

private noncomputable def fBasis (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) :
    Module.Basis (Fin (2 * K.complexDim)) ℂ (ℂ ⊗[ℝ] V) := by
  have hli : LinearIndependent ℂ (adaptedComplexVec K b) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (LinearMap.BilinForm.sesqComplexification (innerₗ V)
      (adaptedComplexVec K b i)) hc
    simp only [map_zero, map_sum, map_smul, sesq_adaptedComplexVec, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  refine Module.Basis.mk hli (fun x _ ↦ ?_)
  have hbr : ∀ r : Fin (2 * K.complexDim),
      (1 : ℂ) ⊗ₜ[ℝ] b r ∈ Submodule.span ℂ (Set.range (adaptedComplexVec K b)) := by
    intro r; have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
    have hfe (a : Fin K.complexDim) : adaptedComplexVec K b ⟨2 * a.val, by omega⟩ =
        ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
          (-Complex.I) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) :=
      adaptedComplexVec_even K b a
    have hfo (a : Fin K.complexDim) : adaptedComplexVec K b ⟨2 * a.val + 1, by omega⟩ =
        ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
          Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) :=
      adaptedComplexVec_odd K b a
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [show r = ⟨2 * a, by omega⟩ from Fin.ext (by dsimp; omega)]
      have heq : (1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ = ((Real.sqrt 2 / 2 : ℂ)) •
          (adaptedComplexVec K b ⟨2 * a, by omega⟩ +
            adaptedComplexVec K b ⟨2 * a + 1, by omega⟩) := by
        rw [hfe ⟨a, by omega⟩, hfo ⟨a, by omega⟩, ← smul_add, smul_smul,
          show ((Real.sqrt 2 / 2 : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ by field_simp,
          TensorProduct.neg_tmul]
        have hsum : ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
            -(Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩)) + ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
            Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) =
            (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩) := by rw [two_smul]; abel
        rw [hsum, smul_smul]; norm_num
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
    · rw [show r = ⟨2 * a + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      have heq : (1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩ = ((-Complex.I * Real.sqrt 2 / 2 : ℂ)) •
          (adaptedComplexVec K b ⟨2 * a + 1, by omega⟩ -
            adaptedComplexVec K b ⟨2 * a, by omega⟩) := by
        rw [hfe ⟨a, by omega⟩, hfo ⟨a, by omega⟩, ← smul_sub, smul_smul,
          show ((-Complex.I * Real.sqrt 2 / 2 : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ) =
            -(2⁻¹ : ℂ) * Complex.I by field_simp, TensorProduct.neg_tmul]
        have hdiff : ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
            Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) - ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
            -(Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩)) =
            (2 : ℂ) • (Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) := by rw [two_smul]; abel
        rw [hdiff, smul_smul, show (-(2⁻¹ : ℂ) * Complex.I) * 2 = -Complex.I by ring,
          TensorProduct.smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [(b.sum_repr v).symm, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [show c ⊗ₜ[ℝ] ((b.repr v).ofLp r • b r) =
        (c * ((b.repr v).ofLp r : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] b r) by
      rw [← TensorProduct.smul_tmul]; simp [TensorProduct.smul_tmul', mul_comm]]
    exact Submodule.smul_mem _ _ (hbr r)
  | add _ _ h1 h2 => exact Submodule.add_mem _ (h1 trivial) (h2 trivial)

/-- The adapted exterior basis vectors of cardinality `k` span `ExteriorComplexSpace V k`. -/
theorem span_adaptedExteriorVec_eq_top (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (k : ℕ) :
    Submodule.span ℂ (Set.range fun s : Finset.powersetCard k (Finset.univ :
        Finset (Fin (2 * K.complexDim))) ↦
      adaptedExteriorVec K b s.1 (Finset.mem_powersetCard.mp s.2).2) = ⊤ := by
  let B := ((fBasis K b).exteriorPower k).map (extAlgEquiv k).symm
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  let s' : Finset.powersetCard k (Finset.univ : Finset (Fin (2 * K.complexDim))) :=
    ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
  have heq : B s = adaptedExteriorVec K b s'.1 (Finset.mem_powersetCard.mp s'.2).2 := by
    dsimp only [B, adaptedExteriorVec]; rw [Module.Basis.map_apply]; congr 1
    rw [exteriorPower.basis_apply, eAlg_eq_ιMulti K b s'.1 (Finset.mem_powersetCard.mp s'.2).2]
    refine congrArg (exteriorPower.ιMulti ℂ k) (funext fun i ↦ ?_)
    have hcoe : ⇑(fBasis K b) = adaptedComplexVec K b := by simp [fBasis]
    have hlen : (s.1.sort (· ≤ ·)).length = k := by rw [Finset.length_sort]; exact s.2
    have hfun : (fun j : Fin k ↦ (s.1.sort (· ≤ ·))[j.val]'(by omega)) =
        ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      refine Finset.orderEmbOfFin_unique s.2
        (fun j ↦ (s.1.mem_sort (· ≤ ·)).mp (List.getElem_mem _)) fun a c hac ↦ ?_
      exact lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp (s.1.pairwise_sort (· ≤ ·))
          a.val c.val (by omega) (by omega) hac)
        fun heq ↦ hac.ne (Fin.ext ((List.Nodup.getElem_inj_iff (s.1.sort_nodup (· ≤ ·))).mp heq))
    change fBasis K b ((Set.powersetCard.ofFinEmbEquiv.symm s) i) =
      adaptedComplexVec K b ((s.1.sort (· ≤ ·))[i.val]'(by omega))
    rw [hcoe, congrFun hfun.symm i]
  rw [heq]; exact Submodule.subset_span ⟨s', rfl⟩

/-- Each adapted basis vector `adaptedExteriorVec K b s hs` lies in the `(p, q)`-bidegree
subspace with `p` even elements and `q` odd elements in `s`. -/
theorem adaptedExteriorVec_mem_bidegreeSubspace (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩))
    (s : Finset (Fin (2 * K.complexDim))) {k : ℕ} (hs : s.card = k) :
    adaptedExteriorVec K b s hs ∈ bidegreeSubspace K k
      (s.filter fun r ↦ Even r.val).card (s.filter fun r ↦ ¬ Even r.val).card := by
  classical
  set p := (s.filter fun r ↦ Even r.val).card
  set q := (s.filter fun r ↦ ¬ Even r.val).card
  have hpq : p + q = k := by rw [← hs]; exact s.card_filter_add_card_filter_not (fun r ↦ Even r.val)
  rw [mem_bidegreeSubspace_iff, mem_bidegreeSubmodule_iff K hpq]
  have hbc : ∀ x : ⋀[ℂ]^k (ℂ ⊗[ℝ] V),
      TauCeti.exteriorPower.equivBaseChange ℂ k
          (exteriorPower.lieMap k (K.J.toLinearMap.baseChange ℂ) x) =
        (exteriorPower.lieMap k K.J.toLinearMap).baseChange ℂ
          (TauCeti.exteriorPower.equivBaseChange ℂ k x) := by
    intro x
    suffices hy : ∀ y : ℂ ⊗[ℝ] ⋀[ℝ]^k V,
        exteriorPower.lieMap k (K.J.toLinearMap.baseChange ℂ)
            ((TauCeti.exteriorPower.equivBaseChange ℂ k).symm y) =
          (TauCeti.exteriorPower.equivBaseChange ℂ k).symm
            ((exteriorPower.lieMap k K.J.toLinearMap).baseChange ℂ y) by
      simpa using congrArg (TauCeti.exteriorPower.equivBaseChange ℂ k)
        (hy (TauCeti.exteriorPower.equivBaseChange ℂ k x))
    intro y; induction y using TensorProduct.inductionOn with
    | tmul c w =>
      have hw : w ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hw using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, rfl⟩ := hm
        rw [show c ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k m =
            c • ((1 : ℂ) ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ k m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        simp only [map_smul, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
          exteriorPower.lieMap_apply_ιMulti, LinearMap.baseChange_tmul, TensorProduct.tmul_sum,
          map_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hupd : Function.update (fun j ↦ (1 : ℂ) ⊗ₜ[ℝ] m j) i
            ((1 : ℂ) ⊗ₜ[ℝ] K.J.toLinearMap (m i)) =
            fun j ↦ (1 : ℂ) ⊗ₜ[ℝ] Function.update m i (K.J.toLinearMap (m i)) j := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hupd, ← one_smul ℂ (exteriorPower.ιMulti ℂ k _),
          ← TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [TensorProduct.tmul_add, map_add, h1, h2]
      | smul r _ _ h1 =>
        rw [← TensorProduct.smul_tmul, ← Complex.coe_smul, ← TensorProduct.smul_tmul']
        simp only [map_smul, h1]
    | add _ _ h1 h2 => simp [map_add, h1, h2]
  dsimp only [adaptedExteriorVec, extAlgEquiv]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply,
    ← hbc, ← map_smul]
  congr 1
  rw [eAlg_eq_ιMulti K b s hs, exteriorPower.lieMap_apply_ιMulti]
  set idx : Fin k → Fin (2 * K.complexDim) := fun i ↦ (s.sort (· ≤ ·))[i.val]'(by simp [hs])
  have hterm (i : Fin k) :
      exteriorPower.ιMulti ℂ k (Function.update (adaptedComplexVec K b ∘ idx) i
          ((K.J.toLinearMap.baseChange ℂ) ((adaptedComplexVec K b ∘ idx) i))) =
        (if Even (idx i).val then Complex.I else -Complex.I) •
          exteriorPower.ιMulti ℂ k (adaptedComplexVec K b ∘ idx) := by
    change exteriorPower.ιMulti ℂ k (Function.update (adaptedComplexVec K b ∘ idx) i
      (K.J.toLinearMap.baseChange ℂ (adaptedComplexVec K b (idx i)))) = _
    rw [J_baseChange_adaptedComplexVec K b hb (idx i), AlternatingMap.map_update_smul]
    have hup : Function.update (adaptedComplexVec K b ∘ idx) i (adaptedComplexVec K b (idx i)) =
        adaptedComplexVec K b ∘ idx :=
      Function.update_eq_self i (adaptedComplexVec K b ∘ idx)
    rw [hup]
  have hsum_upd : ∑ i : Fin k, exteriorPower.ιMulti ℂ k (Function.update
      (adaptedComplexVec K b ∘ idx) i
      ((K.J.toLinearMap.baseChange ℂ) (adaptedComplexVec K b (idx i)))) =
      ∑ i : Fin k, (if Even (idx i).val then Complex.I else -Complex.I) •
        exteriorPower.ιMulti ℂ k (adaptedComplexVec K b ∘ idx) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  change (∑ i : Fin k, exteriorPower.ιMulti ℂ k (Function.update
      (adaptedComplexVec K b ∘ idx) i
      ((K.J.toLinearMap.baseChange ℂ) (adaptedComplexVec K b (idx i))))) = _
  rw [hsum_upd, ← Finset.sum_smul]
  congr 1
  have hinj : Function.Injective idx := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff (s.sort_nodup (· ≤ ·))).mp hij)
  have himg : Finset.univ.image idx = s := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, idx]
    rw [← s.mem_sort (· ≤ ·), List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, by simp [hs], hi⟩,
      fun ⟨i, hil, hi⟩ ↦ ⟨⟨i, by simpa [hs] using hil⟩, hi⟩⟩
  rw [← Finset.sum_image (f := fun r ↦ if Even r.val then Complex.I else -Complex.I)
      (fun x _ y _ hxy ↦ hinj hxy), himg,
    ← Finset.sum_filter_add_sum_filter_not s (fun r ↦ Even r.val)]
  have hs1 : ∑ r ∈ s.filter (fun r ↦ Even r.val),
      (if Even r.val then Complex.I else -Complex.I) = (p : ℂ) * Complex.I := by
    rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr
      (fun h ↦ False.elim (h (Finset.mem_filter.mp hr).2))]
    simp [p]
  have hs2 : ∑ r ∈ s.filter (fun r ↦ ¬ Even r.val),
      (if Even r.val then Complex.I else -Complex.I) = -((q : ℂ) * Complex.I) := by
    have hcongr : ∑ r ∈ s.filter (fun r ↦ ¬ Even r.val),
        (if Even r.val then Complex.I else -Complex.I) =
        ∑ _r ∈ s.filter (fun r ↦ ¬ Even r.val), -Complex.I :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [ite_eq_right_iff]; intro h; exact False.elim ((Finset.mem_filter.mp hr).2 h)
    rw [hcongr]; simp [q]
  rw [hs1, hs2]; ring

/-- Extensionality by inner products against all adapted exterior basis vectors. -/
theorem eq_of_inner_adaptedExteriorVec_eq (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) {k : ℕ}
    {α β : ExteriorComplexSpace V k}
    (h : ∀ s : Finset (Fin (2 * K.complexDim)), ∀ hs : s.card = k,
      ⟪adaptedExteriorVec K b s hs, α⟫_ℂ = ⟪adaptedExteriorVec K b s hs, β⟫_ℂ) : α = β := by
  rw [← sub_eq_zero]
  refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
  have hmem : α - β ∈ (⊤ : Submodule ℂ (ExteriorComplexSpace V k)) := trivial
  rw [← span_adaptedExteriorVec_eq_top K b k] at hmem
  have hall : ∀ x ∈ Submodule.span ℂ (Set.range fun s : Finset.powersetCard k (Finset.univ :
      Finset (Fin (2 * K.complexDim))) ↦
      adaptedExteriorVec K b s.1 (Finset.mem_powersetCard.mp s.2).2),
      ⟪x, α - β⟫_ℂ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hs => obtain ⟨s, rfl⟩ := hs; rw [inner_sub_right, h s.1 _, sub_self]
    | zero => exact inner_zero_left _
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  exact hall (α - β) hmem

/-- Orthonormal basis Fourier expansion in the adapted exterior basis. -/
theorem expansion_adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) {k : ℕ}
    (α : ExteriorComplexSpace V k) :
    α = ∑ s : (Finset.univ : Finset (Fin (2 * K.complexDim))).powersetCard k,
      ⟪adaptedExteriorVec K b s.1 (Finset.mem_powersetCard.mp s.2).2, α⟫_ℂ •
        adaptedExteriorVec K b s.1 (Finset.mem_powersetCard.mp s.2).2 := by
  refine eq_of_inner_adaptedExteriorVec_eq K b fun t ht ↦ ?_
  let t' : (Finset.univ : Finset (Fin (2 * K.complexDim))).powersetCard k :=
    ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩⟩
  rw [inner_sum, Finset.sum_eq_single t']
  · rw [inner_smul_right, inner_adaptedExteriorVec_eq_ite K b t' t ht ht,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mul_one]
  · intro s _ hst
    rw [inner_smul_right, inner_adaptedExteriorVec_eq_ite K b t s.1 ht _,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hst (Subtype.ext h.symm))), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end AdaptedComplexFrame

/-! ### 2. Adapted Wedge Pairing and Bidegree Orthogonality -/

section AdaptedWedgeAndConj

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def insSort {n : ℕ} (r : Fin n) : List (Fin n) → List (Fin n)
  | [] => [r]
  | x :: xs => if r ≤ x then r :: x :: xs else x :: insSort r xs

private lemma mem_insSort {n : ℕ} (r y : Fin n) (l : List (Fin n)) :
    y ∈ insSort r l ↔ y = r ∨ y ∈ l := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih =>
    dsimp only [insSort]
    by_cases hle : r ≤ x
    · simp only [hle, ↓reduceIte, List.mem_cons]
    · simp only [hle, ↓reduceIte, List.mem_cons, ih]; tauto

private lemma insSort_perm {n : ℕ} (r : Fin n) (l : List (Fin n)) :
    (insSort r l).Perm (r :: l) := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih =>
    dsimp only [insSort]
    by_cases hle : r ≤ x
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      exact (ih.cons x).trans (List.Perm.swap r x xs)

private lemma insSort_pairwise {n : ℕ} (r : Fin n) (l : List (Fin n)) (hl : l.Pairwise (· ≤ ·)) :
    (insSort r l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih =>
    dsimp only [insSort]
    by_cases hle : r ≤ x
    · simp only [hle, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, hl⟩
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hle
      · exact hle.trans ((List.pairwise_cons.mp hl).1 y hys)
    · simp only [hle, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
      rw [mem_insSort] at hy
      rcases hy with rfl | hys
      · exact le_of_not_ge hle
      · exact (List.pairwise_cons.mp hl).1 y hys

private lemma insSort_sort_eq {n : ℕ} (r : Fin n) (s : Finset (Fin n)) (hr : r ∉ s) :
    insSort r (s.sort (· ≤ ·)) = (insert r s).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (insSort_pairwise r (s.sort (· ≤ ·)) (s.pairwise_sort (· ≤ ·)))
    ((insert r s).pairwise_sort (· ≤ ·)) ?_
  refine (insSort_perm r (s.sort (· ≤ ·))).trans ?_
  have hn1 : (r :: s.sort (· ≤ ·)).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ hr ((s.mem_sort (· ≤ ·)).mp h), s.sort_nodup (· ≤ ·)⟩
  have hn2 : ((insert r s).sort (· ≤ ·)).Nodup := (insert r s).sort_nodup (· ≤ ·)
  rw [List.perm_ext_iff_of_nodup hn1 hn2]
  intro y
  simp only [List.mem_cons, Finset.mem_sort, Finset.mem_insert]

private lemma countP_lt_sort {n : ℕ} (r : Fin n) (s : Finset (Fin n)) :
    (s.sort (· ≤ ·)).countP (fun x ↦ decide (x < r)) = (s.filter (· < r)).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((s.sort (· ≤ ·)).filter (fun x ↦ decide (x < r))).Nodup :=
    (s.sort_nodup (· ≤ ·)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext y
  simp [Finset.mem_filter]

private lemma ι_adaptedComplexVec_mul_list_mem (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (r : Fin (2 * K.complexDim)) (l : List (Fin (2 * K.complexDim))) (hr : r ∈ l) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r) *
      (l.map (fun x ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b x))).prod = 0 := by
  induction l with
  | nil => simp at hr
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hr with rfl | hxs
    · rw [← mul_assoc, _root_.ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hswap := eq_neg_of_add_eq_zero_left (_root_.ExteriorAlgebra.ι_add_mul_swap
        (R := ℂ) (adaptedComplexVec K b r) (adaptedComplexVec K b x))
      rw [← mul_assoc, hswap, neg_mul, mul_assoc, ih hxs, mul_zero, neg_zero]

private lemma ι_adaptedComplexVec_mul_list_notMem (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (r : Fin (2 * K.complexDim)) (l : List (Fin (2 * K.complexDim)))
    (hl : l.Pairwise (· ≤ ·)) (hr : r ∉ l) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r) *
        (l.map (fun x ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b x))).prod =
      (-1 : ℂ) ^ (l.countP (fun x ↦ decide (x < r))) •
        ((insSort r l).map
          (fun x ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b x))).prod := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih =>
    have hlxs := List.pairwise_cons.mp hl
    have hrxs : r ∉ xs := fun h ↦ hr (List.mem_cons_of_mem x h)
    dsimp only [insSort]
    by_cases hle : r ≤ x
    · have hnlt : ¬ x < r := not_lt_of_ge hle
      have hxs0 : xs.countP (fun y ↦ decide (y < r)) = 0 := by
        rw [List.countP_eq_zero]; intro y hy
        simp only [decide_eq_true_eq, not_lt]; exact hle.trans (hlxs.1 y hy)
      simp only [hle, ↓reduceIte, List.map_cons, List.prod_cons, List.countP_cons,
        decide_eq_true_eq, hnlt, hxs0, Nat.add_zero, pow_zero, one_smul]
    · have hxlt : x < r := lt_of_not_ge hle
      simp only [hle, ↓reduceIte, List.map_cons, List.prod_cons, List.countP_cons,
        decide_eq_true_eq, hxlt, ↓reduceIte]
      have hswap := eq_neg_of_add_eq_zero_left (_root_.ExteriorAlgebra.ι_add_mul_swap
        (R := ℂ) (adaptedComplexVec K b r) (adaptedComplexVec K b x))
      rw [← mul_assoc, hswap, neg_mul, mul_assoc, ih hlxs.2 hrxs, mul_smul_comm, ← neg_smul,
        pow_succ', neg_one_mul]

private lemma ι_adaptedComplexVec_mul_eAlg_mem (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (r : Fin (2 * K.complexDim)) (s : Finset (Fin (2 * K.complexDim))) (hr : r ∈ s) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r) * eAlg K b s = 0 :=
  ι_adaptedComplexVec_mul_list_mem K b r (s.sort (· ≤ ·)) ((s.mem_sort (· ≤ ·)).mpr hr)

private lemma ι_adaptedComplexVec_mul_eAlg_notMem (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (r : Fin (2 * K.complexDim)) (s : Finset (Fin (2 * K.complexDim))) (hr : r ∉ s) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r) * eAlg K b s =
      (-1 : ℂ) ^ (s.filter (· < r)).card • eAlg K b (insert r s) := by
  dsimp only [eAlg]
  rw [adaptedExteriorAlg_def, adaptedExteriorAlg_def,
    ι_adaptedComplexVec_mul_list_notMem K b r (s.sort (· ≤ ·)) (s.pairwise_sort (· ≤ ·))
      (fun h ↦ hr ((s.mem_sort (· ≤ ·)).mp h)),
    countP_lt_sort, insSort_sort_eq r s hr]

/-- Number of inversion pairs `(x ∈ s, y ∈ t)` with `y < x`. -/
def adaptedFinsetInv {n : ℕ} (s t : Finset (Fin n)) : ℕ :=
  ∑ r ∈ s, (t.filter (· < r)).card

/-- Unfolding identity for `adaptedFinsetInv`. -/
theorem adaptedFinsetInv_def {n : ℕ} (s t : Finset (Fin n)) :
    adaptedFinsetInv s t = ∑ r ∈ s, (t.filter (· < r)).card := by rfl

private lemma list_mul_eAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (l : List (Fin (2 * K.complexDim))) (hl : l.Pairwise (· < ·))
    (t : Finset (Fin (2 * K.complexDim))) :
    (l.map (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r))).prod * eAlg K b t =
      if Disjoint l.toFinset t then
        (-1 : ℂ) ^ adaptedFinsetInv l.toFinset t • eAlg K b (l.toFinset ∪ t)
      else 0 := by
  induction l with
  | nil => simp [adaptedFinsetInv, eAlg, adaptedExteriorAlg_def]
  | cons x xs ih =>
    have hlxs := List.pairwise_cons.mp hl
    have hxnot : x ∉ xs.toFinset := by
      rw [List.mem_toFinset]; intro h; exact (hlxs.1 x h).false
    have hxt : insert x xs.toFinset ∪ t = insert x (xs.toFinset ∪ t) :=
      Finset.insert_union x xs.toFinset t
    rw [List.map_cons, List.prod_cons, mul_assoc, ih hlxs.2]
    by_cases hd : Disjoint xs.toFinset t
    · simp only [hd, ↓reduceIte, List.toFinset_cons]
      by_cases hxt_mem : x ∈ t
      · have hnotd : ¬ Disjoint (insert x xs.toFinset) t := fun h ↦
          (Finset.disjoint_insert_left.mp h).1 hxt_mem
        simp only [hnotd, ↓reduceIte, mul_smul_comm]
        rw [ι_adaptedComplexVec_mul_eAlg_mem K b x (xs.toFinset ∪ t)
            (Finset.mem_union_right _ hxt_mem), smul_zero]
      · have hd' : Disjoint (insert x xs.toFinset) t :=
          Finset.disjoint_insert_left.mpr ⟨hxt_mem, hd⟩
        have hxun : x ∉ xs.toFinset ∪ t := fun h ↦
          (Finset.mem_union.mp h).elim hxnot hxt_mem
        have hfilt : (xs.toFinset ∪ t).filter (· < x) = t.filter (· < x) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hy, hyx⟩ ↦ ⟨hy.elim (fun hyxs ↦
            False.elim (lt_asymm (hlxs.1 y (List.mem_toFinset.mp hyxs)) hyx)) id, hyx⟩,
            fun ⟨hyt, hyx⟩ ↦ ⟨Or.inr hyt, hyx⟩⟩
        have hinv : adaptedFinsetInv (insert x xs.toFinset) t =
            (t.filter (· < x)).card + adaptedFinsetInv xs.toFinset t :=
          Finset.sum_insert hxnot
        simp only [hd', ↓reduceIte, mul_smul_comm, ι_adaptedComplexVec_mul_eAlg_notMem K b x _ hxun,
          hfilt, hxt, smul_smul, ← pow_add, add_comm (adaptedFinsetInv xs.toFinset t), hinv]
    · have hnotd : ¬ Disjoint (insert x xs.toFinset) t := fun h ↦
        hd (Finset.disjoint_insert_left.mp h).2
      simp only [hd, ↓reduceIte, List.toFinset_cons, hnotd, mul_zero]

private lemma eAlg_mul_eAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (s t : Finset (Fin (2 * K.complexDim))) :
    eAlg K b s * eAlg K b t =
      if Disjoint s t then (-1 : ℂ) ^ adaptedFinsetInv s t • eAlg K b (s ∪ t) else 0 := by
  have hlt : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≤ ·)) i j hi hj hij
    have hne : (s.sort (· ≤ ·))[i] ≠ (s.sort (· ≤ ·))[j] := fun heq ↦
      hij.ne ((List.Nodup.getElem_inj_iff (s.sort_nodup (· ≤ ·))).mp heq)
    exact lt_of_le_of_ne hle hne
  have hto : (s.sort (· ≤ ·)).toFinset = s := by ext x; simp
  dsimp only [eAlg]
  rw [show adaptedExteriorAlg K b s =
      ((s.sort (· ≤ ·)).map (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r))).prod
      from adaptedExteriorAlg_def K b s, list_mul_eAlg K b (s.sort (· ≤ ·)) hlt t, hto]

private lemma list_ofFn_add_two_prod {M : Type*} [Monoid M] {n : ℕ} (g : Fin (n + 2) → M) :
    (List.ofFn g).prod =
      (List.ofFn fun i : Fin n ↦ g ⟨i.val, by omega⟩).prod *
        (g ⟨n, by omega⟩ * g ⟨n + 1, by omega⟩) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, mul_assoc]
  rfl

private lemma prod_ofFn_adaptedComplexVec_even (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (m : ℕ) (hm : m ≤ K.complexDim) :
    (List.ofFn fun i : Fin (2 * m) ↦
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨i.val, by omega⟩)).prod =
      Complex.I ^ m •
        (List.ofFn fun i : Fin (2 * m) ↦
          _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨i.val, by omega⟩)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := list_ofFn_add_two_prod (fun i : Fin (2 * (m + 1)) ↦
      _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨i.val, by omega⟩))
    have h2 := list_ofFn_add_two_prod (fun i : Fin (2 * (m + 1)) ↦
      _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨i.val, by omega⟩))
    rw [h1, h2]
    have hm' : m ≤ K.complexDim := by omega
    have hι := ι_adaptedComplexVec_even_mul_odd K b ⟨m, by omega⟩
    dsimp only [etaAlg] at hι
    change (List.ofFn fun i : Fin (2 * m) ↦
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨i.val, by omega⟩)).prod *
      (_root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨2 * m, by omega⟩) *
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨2 * m + 1, by omega⟩)) = _
    rw [ih hm', hι, smul_mul_smul_comm, ← pow_succ]
    rfl

private lemma coe_adapted_topVector (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) :
    (b.toBasis.topVector : _root_.ExteriorAlgebra ℝ V) =
      (List.ofFn fun i : Fin (2 * K.complexDim) ↦ _root_.ExteriorAlgebra.ι ℝ (b i)).prod := by
  rw [Module.Basis.topVector_eq_ιMulti K.finrank_eq b.toBasis, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply]
  congr 1
  refine List.ext_getElem (by simp [K.finrank_eq]) fun i hi₁ hi₂ ↦ by simp

private lemma eAlg_univ (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) :
    eAlg K b Finset.univ =
      Complex.I ^ K.complexDim •
        (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
          ((1 : ℂ) ⊗ₜ[ℝ] (b.toBasis.topVector : _root_.ExteriorAlgebra ℝ V)) := by
  have hsort : (Finset.univ : Finset (Fin (2 * K.complexDim))).sort (· ≤ ·) =
      List.finRange (2 * K.complexDim) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp only [List.getElem_finRange]; exact Fin.mk_le_mk.mpr hij.le
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange _)]
      intro a; simp
  have hlist : ((Finset.univ : Finset (Fin (2 * K.complexDim))).sort (· ≤ ·)).map
        (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r)) =
      List.ofFn (fun i : Fin (2 * K.complexDim) ↦
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨i.val, by omega⟩)) := by
    rw [hsort]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  dsimp only [eAlg]
  rw [adaptedExteriorAlg_def, hlist, prod_ofFn_adaptedComplexVec_even K b K.complexDim le_rfl,
    coe_adapted_topVector]
  congr 1
  have hmap : (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
      ((1 : ℂ) ⊗ₜ[ℝ]
        (List.ofFn fun i : Fin (2 * K.complexDim) ↦ _root_.ExteriorAlgebra.ι ℝ (b i)).prod) =
      ((List.ofFn fun i : Fin (2 * K.complexDim) ↦
        _root_.ExteriorAlgebra.ι ℝ (b i)).map
          (fun x ↦ (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ) ((1 : ℂ) ⊗ₜ[ℝ] x))).prod := by
    induction (List.ofFn fun i : Fin (2 * K.complexDim) ↦ _root_.ExteriorAlgebra.ι ℝ (b i)) with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons x xs ih =>
      simp only [List.prod_cons, List.map_cons, ← ih]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hmap]; congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_map]
  apply (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm.injective
  rw [_root_.ExteriorAlgebra.baseChangeEquiv_symm_ι, LinearMap.baseChange_tmul,
    AlgEquiv.symm_apply_apply]

private lemma coe_zeroEquiv_symm_one (W : Type*) [AddCommGroup W] [Module ℝ W] :
    ((exteriorPower.zeroEquiv ℝ W).symm (1 : ℝ) : _root_.ExteriorAlgebra ℝ W) = 1 := by
  have h1 : (exteriorPower.zeroEquiv ℝ W).symm (1 : ℝ) = exteriorPower.ιMulti ℝ 0 Fin.elim0 := by
    apply (exteriorPower.zeroEquiv ℝ W).injective; simp [exteriorPower.zeroEquiv_ιMulti]
  rw [h1, exteriorPower.ιMulti_apply_coe]; simp [_root_.ExteriorAlgebra.ιMulti_apply]

private noncomputable def topPair (K : KahlerVectorSpace V) :
    ExteriorComplexSpace V (2 * K.complexDim) →ₗ[ℂ] ℂ :=
  (kahlerWedgePairing K (by omega : 0 + 2 * K.complexDim = 2 * K.complexDim))
    (WithLp.complexificationEquivTensorLeft
      ((1 : ℂ) ⊗ₜ[ℝ] (exteriorPower.zeroEquiv ℝ V).symm 1))

private noncomputable def mulExt (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim)
    (α : ExteriorComplexSpace V k) (β : ExteriorComplexSpace V l) :
    ExteriorComplexSpace V (2 * K.complexDim) :=
  (extAlgEquiv (2 * K.complexDim)).symm
    (LinearEquiv.ofEq (⋀[ℂ]^(k + l) (ℂ ⊗[ℝ] V)) (⋀[ℂ]^(2 * K.complexDim) (ℂ ⊗[ℝ] V))
      (congrArg (fun d ↦ ⋀[ℂ]^d (ℂ ⊗[ℝ] V)) hkl)
      (exteriorPower.wedge ℂ (ℂ ⊗[ℝ] V) k l (extAlgEquiv k α) (extAlgEquiv l β)))

private lemma coe_extAlgEquiv_mulExt (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim)
    (α : ExteriorComplexSpace V k) (β : ExteriorComplexSpace V l) :
    ((extAlgEquiv (2 * K.complexDim) (mulExt K hkl α β) :
        ⋀[ℂ]^(2 * K.complexDim) (ℂ ⊗[ℝ] V)) : _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) =
      ((extAlgEquiv k α : ⋀[ℂ]^k (ℂ ⊗[ℝ] V)) : _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) *
        ((extAlgEquiv l β : ⋀[ℂ]^l (ℂ ⊗[ℝ] V)) : _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) := by
  dsimp only [mulExt]; rw [LinearEquiv.apply_symm_apply, coe_ofEq_ext hkl, exteriorPower.coe_wedge]

private lemma topPair_mulExt (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim)
    (α : ExteriorComplexSpace V k) (β : ExteriorComplexSpace V l) :
    topPair K (mulExt K hkl α β) = kahlerWedgePairing K hkl α β := by
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  have hmul_add_right : ∀ a : ExteriorComplexSpace V k, ∀ b₁ b₂ : ExteriorComplexSpace V l,
      mulExt K hkl a (b₁ + b₂) = mulExt K hkl a b₁ + mulExt K hkl a b₂ := fun a b₁ b₂ ↦ by
    apply (extAlgEquiv (2 * K.complexDim)).injective
    apply Subtype.ext
    rw [map_add, Submodule.coe_add, coe_extAlgEquiv_mulExt, coe_extAlgEquiv_mulExt,
      coe_extAlgEquiv_mulExt, map_add, Submodule.coe_add, mul_add]
  have hmul_add_left : ∀ a₁ a₂ : ExteriorComplexSpace V k, ∀ b : ExteriorComplexSpace V l,
      mulExt K hkl (a₁ + a₂) b = mulExt K hkl a₁ b + mulExt K hkl a₂ b := fun a₁ a₂ b ↦ by
    apply (extAlgEquiv (2 * K.complexDim)).injective
    apply Subtype.ext
    rw [map_add, Submodule.coe_add, coe_extAlgEquiv_mulExt, coe_extAlgEquiv_mulExt,
      coe_extAlgEquiv_mulExt, map_add, Submodule.coe_add, add_mul]
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
  obtain ⟨y, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective β
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | tmul d w =>
      let z : ⋀[ℝ]^(2 * K.complexDim) V :=
        LinearEquiv.ofEq (⋀[ℝ]^(k + l) V) (⋀[ℝ]^(2 * K.complexDim) V)
          (congrArg (fun n ↦ ⋀[ℝ]^n V) hkl) (exteriorPower.wedge ℝ V k l u w)
      have hz_coe : (z : _root_.ExteriorAlgebra ℝ V) =
          (u : _root_.ExteriorAlgebra ℝ V) * (w : _root_.ExteriorAlgebra ℝ V) := by
        dsimp only [z]; rw [coe_ofEq_ext hkl, exteriorPower.coe_wedge]
      have hmul : mulExt K hkl (WithLp.complexificationEquivTensorLeft (c ⊗ₜ[ℝ] u))
            (WithLp.complexificationEquivTensorLeft (d ⊗ₜ[ℝ] w)) =
          WithLp.complexificationEquivTensorLeft ((c * d) ⊗ₜ[ℝ] z) := by
        apply (extAlgEquiv (2 * K.complexDim)).injective
        apply Subtype.ext
        apply (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm.injective
        rw [coe_extAlgEquiv_mulExt, map_mul, baseChangeEquiv_symm_extAlgEquiv,
          baseChangeEquiv_symm_extAlgEquiv, baseChangeEquiv_symm_extAlgEquiv]
        simp only [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
          Submodule.coe_subtype, Algebra.TensorProduct.tmul_mul_tmul, hz_coe]
      rw [hmul, topPair, kahlerWedgePairing_apply, kahlerWedgePairing_apply]
      simp only [LinearEquiv.symm_apply_apply]
      rw [Orientation.complexWedgePairing_tmul_tmul, Orientation.complexWedgePairing_tmul_tmul,
        one_mul]
      let z₀ : ⋀[ℝ]^(Module.finrank ℝ V) V :=
        LinearEquiv.ofEq (⋀[ℝ]^(2 * K.complexDim) V) (⋀[ℝ]^(Module.finrank ℝ V) V)
          (congrArg (fun n ↦ ⋀[ℝ]^n V) K.finrank_eq.symm) z
      have hz₀_coe : (z₀ : _root_.ExteriorAlgebra ℝ V) = (z : _root_.ExteriorAlgebra ℝ V) :=
        coe_ofEq_ext K.finrank_eq.symm z
      rw [exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ z₀
          (by rw [coe_zeroEquiv_symm_one, one_mul, hz₀_coe]),
        exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ z₀ (hz₀_coe.trans hz_coe)]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, hmul_add_right, map_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, hmul_add_left, map_add, map_add, LinearMap.add_apply, hx₁, hx₂]

private lemma topPair_adaptedExteriorVec_univ (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩)) :
    topPair K (adaptedExteriorVec K b Finset.univ (by simp)) = Complex.I ^ K.complexDim := by
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  let topV : ⋀[ℝ]^(2 * K.complexDim) V :=
    LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ V) V) (⋀[ℝ]^(2 * K.complexDim) V)
      (congrArg (fun n ↦ ⋀[ℝ]^n V) K.finrank_eq) b.toBasis.topVector
  have htopV_coe : (topV : _root_.ExteriorAlgebra ℝ V) =
      (b.toBasis.topVector : _root_.ExteriorAlgebra ℝ V) :=
    coe_ofEq_ext K.finrank_eq b.toBasis.topVector
  have heq : adaptedExteriorVec K b Finset.univ (by simp) =
      WithLp.complexificationEquivTensorLeft ((Complex.I ^ K.complexDim) ⊗ₜ[ℝ] topV) := by
    apply (extAlgEquiv (2 * K.complexDim)).injective
    apply Subtype.ext
    apply (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm.injective
    dsimp only [adaptedExteriorVec]; rw [LinearEquiv.apply_symm_apply]
    change (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm (eAlg K b Finset.univ) =
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm _
    rw [baseChangeEquiv_symm_extAlgEquiv, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
      Submodule.coe_subtype, htopV_coe, eAlg_univ K b, map_smul,
      AlgEquiv.symm_apply_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [heq, topPair, kahlerWedgePairing_apply]
  simp only [LinearEquiv.symm_apply_apply]
  rw [Orientation.complexWedgePairing_tmul_tmul, one_mul,
    exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ b.toBasis.topVector
      (by rw [coe_zeroEquiv_symm_one, one_mul, htopV_coe]),
    (kahlerOrientation K).volumeEquiv_topVector b
      (adaptedBasis_orientation_eq_kahlerOrientation K b hb),
    Complex.ofReal_one, mul_one]

/-- Explicit Kähler wedge pairing on adapted exterior basis vectors `adaptedExteriorVec`. -/
theorem kahlerWedgePairing_adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩))
    {k l : ℕ} (hkl : k + l = 2 * K.complexDim)
    (s t : Finset (Fin (2 * K.complexDim))) (hs : s.card = k) (ht : t.card = l) :
    kahlerWedgePairing K hkl (adaptedExteriorVec K b s hs) (adaptedExteriorVec K b t ht) =
      if Disjoint s t then (-1 : ℂ) ^ adaptedFinsetInv s t * Complex.I ^ K.complexDim else 0 := by
  rw [← topPair_mulExt K hkl]
  by_cases hd : Disjoint s t
  · have huniv : s ∪ t = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_union_of_disjoint hd, hs, ht, hkl, Fintype.card_fin])
    have hmul : mulExt K hkl (adaptedExteriorVec K b s hs) (adaptedExteriorVec K b t ht) =
        (-1 : ℂ) ^ adaptedFinsetInv s t • adaptedExteriorVec K b Finset.univ (by simp) := by
      apply (extAlgEquiv (2 * K.complexDim)).injective
      apply Subtype.ext
      rw [coe_extAlgEquiv_mulExt, map_smul, Submodule.coe_smul]
      dsimp only [adaptedExteriorVec]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      simpa only [hd, ↓reduceIte, huniv] using eAlg_mul_eAlg K b s t
    rw [hmul, map_smul, topPair_adaptedExteriorVec_univ K b hb, smul_eq_mul]
    simp [hd]
  · have hmul : mulExt K hkl (adaptedExteriorVec K b s hs) (adaptedExteriorVec K b t ht) = 0 := by
      apply (extAlgEquiv (2 * K.complexDim)).injective
      apply Subtype.ext
      rw [coe_extAlgEquiv_mulExt, map_zero, ZeroMemClass.coe_zero]
      dsimp only [adaptedExteriorVec]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      simpa only [hd, ↓reduceIte] using eAlg_mul_eAlg K b s t
    simp [hmul, hd]

/-- Vanishing of `kahlerWedgePairing` on bidegree forms unless
`(p + p', q + q') = (dim_ℂ V, dim_ℂ V)`. -/
theorem kahlerWedgePairing_eq_zero_of_bidegree (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) {p q p' q' : ℕ}
    {α : ExteriorComplexSpace V k} {β : ExteriorComplexSpace V l}
    (hα : α ∈ bidegreeSubspace K k p q) (hβ : β ∈ bidegreeSubspace K l p' q')
    (hne : (p + p', q + q') ≠ (K.complexDim, K.complexDim)) :
    kahlerWedgePairing K hkl α β = 0 := by
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  rw [expansion_adaptedExteriorVec K b α, expansion_adaptedExteriorVec K b β, map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hs : (s.1.filter fun r ↦ Even r.val).card = p ∧
      (s.1.filter fun r ↦ ¬ Even r.val).card = q
  · by_cases ht : (t.1.filter fun r ↦ Even r.val).card = p' ∧
        (t.1.filter fun r ↦ ¬ Even r.val).card = q'
    · have hst : ¬ Disjoint s.1 t.1 := by
        intro hd
        have huniv : s.1 ∪ t.1 = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [Finset.card_union_of_disjoint hd, (Finset.mem_powersetCard.mp s.2).2,
            (Finset.mem_powersetCard.mp t.2).2, hkl, Fintype.card_fin])
        have heven : (Finset.univ.filter fun r : Fin (2 * K.complexDim) ↦ Even r.val).card =
            K.complexDim := by
          have hinj : Function.Injective (fun a : Fin K.complexDim ↦
              (⟨2 * a.val, by omega⟩ : Fin (2 * K.complexDim))) := fun a c h ↦
            Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          have himg : (Finset.univ.image fun a : Fin K.complexDim ↦
              (⟨2 * a.val, by omega⟩ : Fin (2 * K.complexDim))) =
              Finset.univ.filter fun r : Fin (2 * K.complexDim) ↦ Even r.val := by
            ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨a, rfl⟩; exact ⟨a.val, by dsimp; omega⟩
            · rintro ⟨a, ha⟩
              have hrlt : r.val < 2 * K.complexDim := r.isLt
              have hreq : r.val = a + a := ha
              exact ⟨⟨a, by omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hodd : (Finset.univ.filter fun r : Fin (2 * K.complexDim) ↦ ¬ Even r.val).card =
            K.complexDim := by
          have := (Finset.univ : Finset (Fin (2 * K.complexDim))).card_filter_add_card_filter_not
            (fun r ↦ Even r.val)
          rw [Finset.card_fin, heven] at this; omega
        have hpeq : p + p' = K.complexDim := by
          rw [← hs.1, ← ht.1, ← Finset.card_union_of_disjoint
              (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            ← Finset.filter_union, huniv, heven]
        have hqeq : q + q' = K.complexDim := by
          rw [← hs.2, ← ht.2, ← Finset.card_union_of_disjoint
              (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            ← Finset.filter_union, huniv, hodd]
        exact hne (Prod.ext hpeq hqeq)
      rw [kahlerWedgePairing_adaptedExteriorVec K b hb hkl,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hst h)), mul_zero, mul_zero]
    · have ht0 : ⟪adaptedExteriorVec K b t.1 (Finset.mem_powersetCard.mp t.2).2, β⟫_ℂ = 0 := by
        refine (bidegreeSubspace_orthogonal K l ?_).inner_eq
          (adaptedExteriorVec_mem_bidegreeSubspace K b hb t.1 _) hβ
        intro h; exact ht ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rw [ht0, zero_mul]
  · have hs0 : ⟪adaptedExteriorVec K b s.1 (Finset.mem_powersetCard.mp s.2).2, α⟫_ℂ = 0 := by
      refine (bidegreeSubspace_orthogonal K k ?_).inner_eq
        (adaptedExteriorVec_mem_bidegreeSubspace K b hb s.1 _) hα
      intro h; exact hs ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [hs0, zero_mul, mul_zero]

/-- Indices `a` for which both `2a` and `2a + 1` belong to `s`. -/
def adaptedBothSet {n : ℕ} (s : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun a ↦ ⟨2 * a.val, by omega⟩ ∈ s ∧ ⟨2 * a.val + 1, by omega⟩ ∈ s

/-- Indices `a` for which `2a ∈ s` and `2a + 1 ∉ s`. -/
def adaptedEvenOnly {n : ℕ} (s : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun a ↦ ⟨2 * a.val, by omega⟩ ∈ s ∧ ⟨2 * a.val + 1, by omega⟩ ∉ s

/-- Indices `a` for which `2a ∉ s` and `2a + 1 ∈ s`. -/
def adaptedOddOnly {n : ℕ} (s : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun a ↦ ⟨2 * a.val, by omega⟩ ∉ s ∧ ⟨2 * a.val + 1, by omega⟩ ∈ s

/-- Indices `a` for which neither `2a` nor `2a + 1` belongs to `s`. -/
def adaptedNoneSet {n : ℕ} (s : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun a ↦ ⟨2 * a.val, by omega⟩ ∉ s ∧ ⟨2 * a.val + 1, by omega⟩ ∉ s

/-- Membership characterization for `adaptedBothSet s`. -/
@[simp]
theorem mem_adaptedBothSet {n : ℕ} (s : Finset (Fin (2 * n))) (a : Fin n) :
    a ∈ adaptedBothSet s ↔ ⟨2 * a.val, by omega⟩ ∈ s ∧ ⟨2 * a.val + 1, by omega⟩ ∈ s := by
  simp [adaptedBothSet]

/-- Membership characterization for `adaptedEvenOnly s`. -/
@[simp]
theorem mem_adaptedEvenOnly {n : ℕ} (s : Finset (Fin (2 * n))) (a : Fin n) :
    a ∈ adaptedEvenOnly s ↔ ⟨2 * a.val, by omega⟩ ∈ s ∧ ⟨2 * a.val + 1, by omega⟩ ∉ s := by
  simp [adaptedEvenOnly]

/-- Membership characterization for `adaptedOddOnly s`. -/
@[simp]
theorem mem_adaptedOddOnly {n : ℕ} (s : Finset (Fin (2 * n))) (a : Fin n) :
    a ∈ adaptedOddOnly s ↔ ⟨2 * a.val, by omega⟩ ∉ s ∧ ⟨2 * a.val + 1, by omega⟩ ∈ s := by
  simp [adaptedOddOnly]

/-- Membership characterization for `adaptedNoneSet s`. -/
@[simp]
theorem mem_adaptedNoneSet {n : ℕ} (s : Finset (Fin (2 * n))) (a : Fin n) :
    a ∈ adaptedNoneSet s ↔ ⟨2 * a.val, by omega⟩ ∉ s ∧ ⟨2 * a.val + 1, by omega⟩ ∉ s := by
  simp [adaptedNoneSet]

/-- Applying `adaptedSwapParity` preserves cardinality of finite index sets. -/
theorem card_image_adaptedSwapParity {n : ℕ} (s : Finset (Fin (2 * n))) :
    (s.image adaptedSwapParity).card = s.card :=
  Finset.card_image_of_injective s adaptedSwapParity_injective

/-- Left multiplication by `ι(f_r)` annihilates `adaptedExteriorAlg K b s` when `r ∈ s`. -/
theorem ι_adaptedComplexVec_mul_adaptedExteriorAlg_mem (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (r : Fin (2 * K.complexDim)) (s : Finset (Fin (2 * K.complexDim))) (hr : r ∈ s) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r) * adaptedExteriorAlg K b s = 0 :=
  ι_adaptedComplexVec_mul_eAlg_mem K b r s hr

/-- Left multiplication by `ι(f_r)` inserts `r` into `adaptedExteriorAlg K b s` with the
inversion sign `(-1)^{|{y ∈ s | y < r}|}` when `r ∉ s`. -/
theorem ι_adaptedComplexVec_mul_adaptedExteriorAlg_notMem (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (r : Fin (2 * K.complexDim)) (s : Finset (Fin (2 * K.complexDim))) (hr : r ∉ s) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r) * adaptedExteriorAlg K b s =
      (-1 : ℂ) ^ (s.filter (· < r)).card • adaptedExteriorAlg K b (insert r s) :=
  ι_adaptedComplexVec_mul_eAlg_notMem K b r s hr

/-- Product identity `ι(f_{2a}) * ι(f_{2a+1}) = i • ι(1 ⊗ b_{2a}) * ι(1 ⊗ b_{2a+1})`. -/
theorem ι_adaptedComplexVec_even_mul_odd_eq (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨2 * a.val, by omega⟩) *
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b ⟨2 * a.val + 1, by omega⟩) =
      Complex.I •
        (_root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩) *
          _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)) :=
  ι_adaptedComplexVec_even_mul_odd K b a

/-- Image of `adaptedExteriorVec K b s hs` under exterior-algebra base change equals
`adaptedExteriorAlg K b s`. -/
theorem baseChange_adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (s : Finset (Fin (2 * K.complexDim))) {k : ℕ} (hs : s.card = k) :
    (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        ((⋀[ℝ]^k V).subtype.baseChange ℂ
          (WithLp.complexificationEquivTensorLeft.symm (adaptedExteriorVec K b s hs))) =
      adaptedExteriorAlg K b s := by
  rw [← baseChangeEquiv_symm_extAlgEquiv, AlgEquiv.apply_symm_apply]
  dsimp only [adaptedExteriorVec]; rw [LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
/-- Injectivity of the base-change map `ExteriorComplexSpace V k → ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)`. -/
theorem baseChange_exteriorComplexSpace_injective (k : ℕ) :
    Function.Injective (fun α : ExteriorComplexSpace V k ↦
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        ((⋀[ℝ]^k V).subtype.baseChange ℂ (WithLp.complexificationEquivTensorLeft.symm α))) := by
  intro α β h
  exact WithLp.complexificationEquivTensorLeft.symm.injective
    (TauCeti.exteriorPower.baseChange_subtype_injective ℂ k
      ((_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).injective h))

end AdaptedWedgeAndConj

end Geometry.Kahler.LinearHodge
