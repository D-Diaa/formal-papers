module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import PaperLib.Analysis.Convolution.FiniteGroupYoung
public import PaperLib.Analysis.Interpolation.MultilinearRieszThorinExt
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

import TauCeti.Analysis.Normed.Module.TensorProduct.Map

/-!
# Three-Fold `PiLp` Projective Tensor Products and Operator Norm Bounds

Built on the canonical projective tensor product `TauCeti.ProjectiveTensor`, this module constructs
three-fold finite `PiLp` projective tensor products `PaperLib.PiLpProjectiveTriple` and proves
sharp tensor-duality lower and Rademacher-averaging upper bounds for the canonical identification
from `EuclideanSpace ℝ (ι × ι × ι)`:

1. **Three-fold `PiLp` projective tensor product (`PaperLib.PiLpProjectiveTriple`,
   `PaperLib.piLpProjectiveTripleBasisEquiv`, `PaperLib.piLpProjectiveTripleIdCLM`,
   `PaperLib.trilinearOfArray`)**: constructs the nested projective tensor space
   `(ℓ^p(ι₁) ⊗̂_π ℓ^q(ι₂)) ⊗̂_π ℓ^r(ι₃)` over `TauCeti.ProjectiveTensor`, its coordinate basis
   equivalence from `EuclideanSpace ℝ (ι₁ × ι₂ × ι₃)`, the continuous linear identification map on
   `ι × ι × ι`, and the trilinear form associated with a three-index real array.
2. **Duality lower bound**:
   `PaperLib.norm_div_finiteMultilinearNorm_le_opNorm_piLpProjectiveTripleId` proves
   `‖a‖₂ / ‖T_a‖_{p, q, r} ≤ ‖id_{p, q, r}‖` by tensor duality on `TauCeti.ProjectiveTensor`.
3. **Rademacher upper bound (`PaperLib.opNorm_piLpProjectiveTripleId_le`)**: proves
   `‖id_{p, q, r}‖ ≤ |ι| ^ min (q⁻¹ + r⁻¹) 1` for `1 ≤ p`, `1 ≤ q ≤ 2`, `2 ≤ r ≤ ∞` via
   Rademacher sign averaging over `ι → Bool` and Hilbert--Schmidt estimates.
4. **Index-bijection invariance (`PaperLib.opNorm_piLpProjectiveTripleIdCLM_equiv`)**: proves that
   `‖piLpProjectiveTripleIdCLM p q r ι₁‖ = ‖piLpProjectiveTripleIdCLM p q r ι₂‖` for any
   bijection `e : ι₁ ≃ ι₂`.

## Main declarations

- `PaperLib.PiLpProjectiveTriple`, `PaperLib.piLpTripleBasis`,
  `PaperLib.piLpProjectiveTripleBasisEquiv`, `PaperLib.piLpProjectiveTripleIdCLM`,
  `PaperLib.trilinearOfArray`: three-fold finite `PiLp` projective tensor space, coordinate basis
  equivalence, continuous linear identification operator, and associated trilinear form.
- `PaperLib.norm_div_finiteMultilinearNorm_le_opNorm_piLpProjectiveTripleId`: duality lower bound
  on the operator norm of `piLpProjectiveTripleIdCLM`.
- `PaperLib.opNorm_piLpProjectiveTripleId_le`: upper bound
  `‖piLpProjectiveTripleIdCLM p q r ι‖ ≤`
  `(Fintype.card ι : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1` for `1 ≤ p`, `1 ≤ q ≤ 2`,
  `2 ≤ r ≤ ∞`.
- `PaperLib.opNorm_piLpProjectiveTripleIdCLM_equiv`: invariance of
  `‖piLpProjectiveTripleIdCLM p q r ι‖` under index bijections `ι₁ ≃ ι₂`.
-/

public section

open scoped ENNReal NNReal Real TensorProduct

namespace PaperLib

/-! ### 1. Three-Fold Finite `PiLp` Projective Tensor Product -/

section TripleCarrier

/-- Three-fold projective tensor product `(ℓ^p(ι₁) ⊗̂_π ℓ^q(ι₂)) ⊗̂_π ℓ^r(ι₃)` over `ℝ`. -/
abbrev PiLpProjectiveTriple (p q r : ℝ≥0∞) (ι₁ ι₂ ι₃ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] : Type _ :=
  TauCeti.ProjectiveTensor ℝ
    (TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ)))
    (PiLp r (fun _ : ι₃ ↦ ℝ))

/-- Tensor product basis of `PiLpProjectiveTriple p q r ι₁ ι₂ ι₃` indexed by `ι₁ × ι₂ × ι₃`. -/
noncomputable def piLpTripleBasis (p q r : ℝ≥0∞) (ι₁ ι₂ ι₃ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    Module.Basis (ι₁ × ι₂ × ι₃) ℝ (PiLpProjectiveTriple p q r ι₁ ι₂ ι₃) :=
  ((((PiLp.basisFun p ℝ ι₁).tensorProduct (PiLp.basisFun q ℝ ι₂)).map
      (TauCeti.ProjectiveTensor.linearEquiv ℝ
        (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ))).symm).tensorProduct
    (PiLp.basisFun r ℝ ι₃)).map
    (TauCeti.ProjectiveTensor.linearEquiv ℝ
      (TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ)))
      (PiLp r (fun _ : ι₃ ↦ ℝ))).symm |>.reindex
    (Equiv.prodAssoc ι₁ ι₂ ι₃)

@[simp]
theorem piLpTripleBasis_apply (p q r : ℝ≥0∞) (ι₁ ι₂ ι₃ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (i : ι₁) (j : ι₂) (k : ι₃) :
    piLpTripleBasis p q r ι₁ ι₂ ι₃ (i, j, k) =
      (⟨(⟨PiLp.single p i 1 ⊗ₜ[ℝ] PiLp.single q j 1⟩ :
          TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ))) ⊗ₜ[ℝ]
        PiLp.single r k 1⟩ : PiLpProjectiveTriple p q r ι₁ ι₂ ι₃) := by
  simp [piLpTripleBasis, Equiv.prodAssoc_symm_apply]

/-- Canonical coordinate basis linear equivalence
`EuclideanSpace ℝ (ι₁ × ι₂ × ι₃) ≃ₗ[ℝ] PiLpProjectiveTriple p q r ι₁ ι₂ ι₃`. -/
noncomputable def piLpProjectiveTripleBasisEquiv (p q r : ℝ≥0∞) (ι₁ ι₂ ι₃ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    EuclideanSpace ℝ (ι₁ × ι₂ × ι₃) ≃ₗ[ℝ] PiLpProjectiveTriple p q r ι₁ ι₂ ι₃ :=
  (PiLp.basisFun 2 ℝ (ι₁ × ι₂ × ι₃)).equiv (piLpTripleBasis p q r ι₁ ι₂ ι₃) (Equiv.refl _)

@[simp]
theorem piLpProjectiveTripleBasisEquiv_single (p q r : ℝ≥0∞) (ι₁ ι₂ ι₃ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (i : ι₁) (j : ι₂) (k : ι₃) :
    piLpProjectiveTripleBasisEquiv p q r ι₁ ι₂ ι₃ (EuclideanSpace.single (i, j, k) 1) =
      (⟨(⟨PiLp.single p i 1 ⊗ₜ[ℝ] PiLp.single q j 1⟩ :
          TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ))) ⊗ₜ[ℝ]
        PiLp.single r k 1⟩ : PiLpProjectiveTriple p q r ι₁ ι₂ ι₃) := by
  have hsingle : (EuclideanSpace.single (i, j, k) (1 : ℝ)) =
      PiLp.basisFun 2 ℝ (ι₁ × ι₂ × ι₃) (i, j, k) := by
    rw [PiLp.basisFun_apply]
  rw [hsingle, piLpProjectiveTripleBasisEquiv, Module.Basis.equiv_apply, Equiv.refl_apply,
    piLpTripleBasis_apply]

theorem piLpProjectiveTripleBasisEquiv_apply (p q r : ℝ≥0∞) (ι₁ ι₂ ι₃ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : EuclideanSpace ℝ (ι₁ × ι₂ × ι₃)) :
    piLpProjectiveTripleBasisEquiv p q r ι₁ ι₂ ι₃ a =
      ∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃,
        a (i, j, k) •
          (⟨(⟨PiLp.single p i 1 ⊗ₜ[ℝ] PiLp.single q j 1⟩ :
              TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ))) ⊗ₜ[ℝ]
            PiLp.single r k 1⟩ : PiLpProjectiveTriple p q r ι₁ ι₂ ι₃) := by
  have ha : a = ∑ p₀ : ι₁ × ι₂ × ι₃, a p₀ • PiLp.basisFun 2 ℝ (ι₁ × ι₂ × ι₃) p₀ :=
    ((PiLp.basisFun 2 ℝ (ι₁ × ι₂ × ι₃)).sum_repr a).symm
  conv_lhs => rw [ha]
  rw [map_sum]
  simp only [map_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [piLpProjectiveTripleBasisEquiv, Module.Basis.equiv_apply, Equiv.refl_apply,
    piLpTripleBasis_apply]

/-- Continuous linear identification
`EuclideanSpace ℝ (ι × ι × ι) →L[ℝ] PiLpProjectiveTriple p q r ι ι ι`
sending standard basis vectors to elementary projective tensors. -/
@[expose]
noncomputable def piLpProjectiveTripleIdCLM (p q r : ℝ≥0∞) (ι : Type*) [Fintype ι]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    EuclideanSpace ℝ (ι × ι × ι) →L[ℝ] PiLpProjectiveTriple p q r ι ι ι :=
  have : FiniteDimensional ℝ (PiLpProjectiveTriple p q r ι ι ι) :=
    Module.Finite.of_basis (piLpTripleBasis p q r ι ι ι)
  { toLinearMap := (piLpProjectiveTripleBasisEquiv p q r ι ι ι).toLinearMap
    cont := LinearMap.continuous_of_finiteDimensional
      (f := (piLpProjectiveTripleBasisEquiv p q r ι ι ι).toLinearMap) }

@[simp]
theorem piLpProjectiveTripleIdCLM_apply (p q r : ℝ≥0∞) (ι : Type*) [Fintype ι]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (a : EuclideanSpace ℝ (ι × ι × ι)) :
    piLpProjectiveTripleIdCLM p q r ι a = piLpProjectiveTripleBasisEquiv p q r ι ι ι a :=
  rfl

/-- Trilinear form on `(ι → ℝ) × (ι → ℝ) × (ι → ℝ)` induced by a three-index real array
`a : ι × ι × ι → ℝ`. -/
@[expose]
def trilinearOfArray {ι : Type*} [Fintype ι] (a : ι × ι × ι → ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ι → ℝ)) ℝ where
  toFun x := ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * x 0 i * x 1 j * x 2 k
  map_update_add' {hDec} x m u v := by
    have hdec_eq : hDec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec_eq
    match m with
    | 0 =>
      simp only [Function.update_self, Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, mul_add, add_mul, Finset.sum_add_distrib]
    | 1 =>
      simp only [Function.update_self, Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, mul_add, add_mul, Finset.sum_add_distrib]
    | 2 =>
      simp only [Function.update_self, Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, mul_add, Finset.sum_add_distrib]
  map_update_smul' {hDec} x m c u := by
    have hdec_eq : hDec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec_eq
    match m with
    | 0 =>
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ne_eq,
        Fin.reduceEq, not_false_eq_true, Function.update_of_ne, mul_left_comm _ c, mul_assoc,
        ← Finset.mul_sum]
    | 1 =>
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ne_eq,
        Fin.reduceEq, not_false_eq_true, Function.update_of_ne, mul_left_comm _ c, mul_assoc,
        ← Finset.mul_sum]
    | 2 =>
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ne_eq,
        Fin.reduceEq, not_false_eq_true, Function.update_of_ne, mul_left_comm _ c, mul_assoc,
        ← Finset.mul_sum]

@[simp]
theorem trilinearOfArray_apply {ι : Type*} [Fintype ι]
    (a : ι × ι × ι → ℝ) (x : Fin 3 → (ι → ℝ)) :
    trilinearOfArray a x = ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * x 0 i * x 1 j * x 2 k :=
  rfl

end TripleCarrier

/-! ### 2. Tensor Duality Lower Bound -/

section DualityLower

private noncomputable def pairBilin {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    (a : ι × ι × ι → ℝ) :
    PiLp r (fun _ : ι ↦ ℝ) →ₗ[ℝ]
      (PiLp p (fun _ : ι ↦ ℝ) →ₗ[ℝ] PiLp q (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ) where
  toFun w :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * u.ofLp i * v.ofLp j * w.ofLp k)
      (fun u₁ u₂ v ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib])
      (fun c u v ↦ by simp [smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum])
      (fun u v₁ v₂ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib])
      (fun c u v ↦ by simp [smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum])
  map_add' w₁ w₂ := by
    ext u v
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    ext u v
    simp [smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum]

private noncomputable def outerBilin {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ι × ι × ι → ℝ) :
    TauCeti.ProjectiveTensor ℝ
        (PiLp p (fun _ : ι ↦ ℝ)) (PiLp q (fun _ : ι ↦ ℝ)) →ₗ[ℝ]
      PiLp r (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun z w ↦ TensorProduct.lift (pairBilin a w) z.toTensorProduct)
    (fun z₁ z₂ w ↦ by simp [TauCeti.ProjectiveTensor.toTensorProduct_add, map_add])
    (fun c z w ↦ by simp [TauCeti.ProjectiveTensor.toTensorProduct_smul, map_smul])
    (fun z w₁ w₂ ↦ by
      simp only [map_add]
      generalize z.toTensorProduct = u
      induction u using TensorProduct.inductionOn with
      | tmul u v => simp
      | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel)
    (fun c z w ↦ by
      simp only [map_smul]
      generalize z.toTensorProduct = u
      induction u using TensorProduct.inductionOn with
      | tmul u v => simp [smul_eq_mul]
      | add t₁ t₂ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂])

private noncomputable def tripleFunctionalOfArray {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : ι × ι × ι → ℝ) : PiLpProjectiveTriple p q r ι ι ι →ₗ[ℝ] ℝ where
  toFun t := TensorProduct.lift (outerBilin a) t.toTensorProduct
  map_add' t₁ t₂ := by simp [TauCeti.ProjectiveTensor.toTensorProduct_add, map_add]
  map_smul' c t := by simp [TauCeti.ProjectiveTensor.toTensorProduct_smul, map_smul]

private lemma tripleFunctionalOfArray_tmul {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : ι × ι × ι → ℝ) (u : PiLp p (fun _ : ι ↦ ℝ)) (v : PiLp q (fun _ : ι ↦ ℝ))
    (w : PiLp r (fun _ : ι ↦ ℝ)) :
    tripleFunctionalOfArray a
        (⟨(⟨u ⊗ₜ[ℝ] v⟩ :
            TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι ↦ ℝ)) (PiLp q (fun _ : ι ↦ ℝ))) ⊗ₜ[ℝ]
          w⟩ : PiLpProjectiveTriple p q r ι ι ι) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * u i * v j * w k := by
  simp [tripleFunctionalOfArray, outerBilin, pairBilin]

private lemma tripleFunctionalOfArray_basisEquiv {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : ι × ι × ι → ℝ) (b : EuclideanSpace ℝ (ι × ι × ι)) :
    tripleFunctionalOfArray a (piLpProjectiveTripleBasisEquiv p q r ι ι ι b) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) * b (i, j, k) := by
  classical
  rw [piLpProjectiveTripleBasisEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, tripleFunctionalOfArray_tmul, smul_eq_mul]
  let ei : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i (1 : ℝ)
  let ej : PiLp q (fun _ : ι ↦ ℝ) := PiLp.single q j (1 : ℝ)
  let ek : PiLp r (fun _ : ι ↦ ℝ) := PiLp.single r k (1 : ℝ)
  have hsingle : (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, a (i', j', k') * ei i' * ej j' * ek k') =
      a (i, j, k) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp [ei, ej, ek]
        · intro k' _ hk'; simp [ek, hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j' _ hj'; simp [ej, hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'; simp [ei, hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsingle, mul_comm]

private lemma norm_pairBilin_le {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (a : ι × ι × ι → ℝ)
    (w : PiLp r (fun _ : ι ↦ ℝ)) (u : PiLp p (fun _ : ι ↦ ℝ)) (v : PiLp q (fun _ : ι ↦ ℝ)) :
    ‖pairBilin a w u v‖ ≤
      (MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) * ‖w‖) *
        ‖u‖ * ‖v‖ := by
  have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> dsimp <;> exact Fact.out
  have hmul := MultilinearMap.norm_apply_le_finiteMultilinearNorm_mul_prod
    hpqr (trilinearOfArray a) ![u.ofLp, v.ofLp, w.ofLp]
  have hprod : (∏ m : Fin 3,
      ‖(WithLp.toLp (![p, q, r] m) (![u.ofLp, v.ofLp, w.ofLp] m) :
        PiLp (![p, q, r] m) (fun _ : ι ↦ ℝ))‖) = ‖u‖ * ‖v‖ * ‖w‖ := by
    rw [Fin.prod_univ_three]
    rfl
  change ‖trilinearOfArray a ![u.ofLp, v.ofLp, w.ofLp]‖ ≤ _
  calc ‖trilinearOfArray a ![u.ofLp, v.ofLp, w.ofLp]‖
      ≤ MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) *
          ∏ m : Fin 3, ‖(WithLp.toLp (![p, q, r] m) (![u.ofLp, v.ofLp, w.ofLp] m) :
            PiLp (![p, q, r] m) (fun _ : ι ↦ ℝ))‖ := hmul
    _ = MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) *
          (‖u‖ * ‖v‖ * ‖w‖) := by rw [hprod]
    _ = (MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) * ‖w‖) *
          ‖u‖ * ‖v‖ := by ring

private lemma norm_tripleFunctionalOfArray_le {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (a : ι × ι × ι → ℝ)
    (t : PiLpProjectiveTriple p q r ι ι ι) :
    ‖tripleFunctionalOfArray a t‖ ≤
      MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) * ‖t‖ := by
  set M := MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a)
  have hM_nonneg : 0 ≤ M :=
    MultilinearMap.finiteMultilinearNorm_nonneg ![p, q, r] (trilinearOfArray a)
  have hinner : ∀ (z : TauCeti.ProjectiveTensor ℝ
        (PiLp p (fun _ : ι ↦ ℝ)) (PiLp q (fun _ : ι ↦ ℝ)))
      (w : PiLp r (fun _ : ι ↦ ℝ)),
      normSeminorm ℝ ℝ (TensorProduct.lift (outerBilin a) (z ⊗ₜ[ℝ] w)) ≤
        M * (‖z‖ * ‖w‖) := by
    intro z w
    rw [TensorProduct.lift.tmul]
    have hpair : ∀ (u : PiLp p (fun _ : ι ↦ ℝ)) (v : PiLp q (fun _ : ι ↦ ℝ)),
        normSeminorm ℝ ℝ (TensorProduct.lift (pairBilin a w) (u ⊗ₜ[ℝ] v)) ≤
          (M * ‖w‖) * (‖u‖ * ‖v‖) := by
      intro u v
      rw [TensorProduct.lift.tmul, coe_normSeminorm]
      exact (norm_pairBilin_le a w u v).trans_eq (by ring)
    have hlift_z := TensorProduct.apply_le_mul_projectiveSeminorm
      (mul_nonneg hM_nonneg (norm_nonneg w)) hpair z.toTensorProduct
    change ‖TensorProduct.lift (pairBilin a w) z.toTensorProduct‖ ≤ _ at hlift_z
    rw [← TauCeti.ProjectiveTensor.norm_def] at hlift_z
    exact hlift_z.trans_eq (by ring)
  have hlift_t := TensorProduct.apply_le_mul_projectiveSeminorm hM_nonneg hinner t.toTensorProduct
  change ‖tripleFunctionalOfArray a t‖ ≤
    M * TensorProduct.projectiveSeminorm ℝ _ _ t.toTensorProduct at hlift_t
  rwa [← TauCeti.ProjectiveTensor.norm_def] at hlift_t

private lemma finiteMultilinearNorm_trilinearOfArray_pos {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {a : ι × ι × ι → ℝ} (ha : a ≠ 0) :
    0 < MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) := by
  classical
  obtain ⟨⟨i₀, j₀, k₀⟩, hijk⟩ := Function.ne_iff.mp ha
  have hpqr : ∀ m : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℝ≥0∞) m := by
    intro m; fin_cases m <;> dsimp <;> exact Fact.out
  let x : Fin 3 → (ι → ℝ) :=
    ![Pi.single i₀ (1 : ℝ), Pi.single j₀ (1 : ℝ), Pi.single k₀ (1 : ℝ)]
  have hx_norm : ∀ m : Fin 3,
      ‖(WithLp.toLp (![p, q, r] m) (x m) : PiLp (![p, q, r] m) (fun _ : ι ↦ ℝ))‖ ≤ 1 := by
    intro m; fin_cases m
    · exact (PiLp.norm_toLp_single (Fact.out : 1 ≤ p) i₀).le
    · exact (PiLp.norm_toLp_single (Fact.out : 1 ≤ q) j₀).le
    · exact (PiLp.norm_toLp_single (Fact.out : 1 ≤ r) k₀).le
  have hval : ‖trilinearOfArray a x‖ = |a (i₀, j₀, k₀)| := by
    have heq : trilinearOfArray a x = a (i₀, j₀, k₀) := by
      simp only [trilinearOfArray_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single k₀]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · intro i' _ hi'; simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [heq, Real.norm_eq_abs]
  have hpos : 0 < ‖trilinearOfArray a x‖ := hval ▸ abs_pos.mpr hijk
  by_contra hle0
  push Not at hle0
  have h0 :=
    (MultilinearMap.finiteMultilinearNorm_le_iff hpqr (trilinearOfArray a)).mp hle0 x hx_norm
  linarith

/-- **Duality lower bound**: for every nonzero array `a : ι × ι × ι → ℝ`, the ratio of its `ℓ²`
norm to the multilinear norm of `trilinearOfArray a` on `ℓ^p × ℓ^q × ℓ^r` is bounded above by the
operator norm of `piLpProjectiveTripleIdCLM p q r ι`. -/
theorem norm_div_finiteMultilinearNorm_le_opNorm_piLpProjectiveTripleId
    {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {a : ι × ι × ι → ℝ} (ha : a ≠ 0) :
    ‖(WithLp.toLp 2 a : PiLp 2 (fun _ : ι × ι × ι ↦ ℝ))‖ /
        MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a) ≤
      ‖piLpProjectiveTripleIdCLM p q r ι‖ := by
  let b : EuclideanSpace ℝ (ι × ι × ι) := WithLp.toLp 2 a
  let M := MultilinearMap.finiteMultilinearNorm ![p, q, r] (trilinearOfArray a)
  have hM_pos : 0 < M := finiteMultilinearNorm_trilinearOfArray_pos ha
  rw [div_le_iff₀ hM_pos]
  have hsq : ‖b‖ ^ 2 =
      tripleFunctionalOfArray (p := p) (q := q) (r := r) a
        (piLpProjectiveTripleIdCLM p q r ι b) := by
    rw [PiLp.norm_sq_eq_of_L2, piLpProjectiveTripleIdCLM_apply,
      tripleFunctionalOfArray_basisEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [b, Real.norm_eq_abs, sq]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr fun hb0 ↦ ha (funext fun idx ↦ by
    simpa [b] using congrArg (fun v : EuclideanSpace ℝ (ι × ι × ι) ↦ v idx) hb0)
  have hchain : ‖b‖ ^ 2 ≤ (‖piLpProjectiveTripleIdCLM p q r ι‖ * M) * ‖b‖ := by
    calc ‖b‖ ^ 2
        = ‖tripleFunctionalOfArray (p := p) (q := q) (r := r) a
            (piLpProjectiveTripleIdCLM p q r ι b)‖ := by
          rw [← hsq, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ M * ‖piLpProjectiveTripleIdCLM p q r ι b‖ := norm_tripleFunctionalOfArray_le a _
      _ ≤ M * (‖piLpProjectiveTripleIdCLM p q r ι‖ * ‖b‖) :=
          mul_le_mul_of_nonneg_left ((piLpProjectiveTripleIdCLM p q r ι).le_opNorm b) hM_pos.le
      _ = (‖piLpProjectiveTripleIdCLM p q r ι‖ * M) * ‖b‖ := by ring
  rw [sq] at hchain
  exact le_of_mul_le_mul_right hchain hb_pos

end DualityLower

/-! ### 3. Rademacher Sign-Averaging and Upper Bound -/

section UpperBound

private noncomputable def elemTriple {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    PiLpProjectiveTriple p q r ι₁ ι₂ ι₃ :=
  ⟨(⟨u ⊗ₜ[ℝ] v⟩ :
      TauCeti.ProjectiveTensor ℝ (PiLp p (fun _ : ι₁ ↦ ℝ)) (PiLp q (fun _ : ι₂ ↦ ℝ))) ⊗ₜ[ℝ] w⟩

private lemma norm_elemTriple {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    ‖elemTriple u v w‖ = ‖u‖ * ‖v‖ * ‖w‖ := by
  simp [elemTriple, TauCeti.ProjectiveTensor.norm_mk_tmul]

private lemma elemTriple_sum_mid {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ α : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (s : Finset α)
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : α → PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    elemTriple u (∑ a ∈ s, v a) w = ∑ a ∈ s, elemTriple u (v a) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemTriple, TauCeti.ProjectiveTensor.mk_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, elemTriple, TensorProduct.tmul_add,
      TauCeti.ProjectiveTensor.mk_add, TensorProduct.add_tmul] at ih ⊢
    exact congrArg (_ + ·) ih

private lemma elemTriple_sum_right {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ α : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (s : Finset α)
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : α → PiLp r (fun _ : ι₃ ↦ ℝ)) :
    elemTriple u v (∑ a ∈ s, w a) = ∑ a ∈ s, elemTriple u v (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemTriple, TauCeti.ProjectiveTensor.mk_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, elemTriple, TensorProduct.tmul_add,
      TauCeti.ProjectiveTensor.mk_add] at ih ⊢
    exact congrArg (_ + ·) ih

private lemma elemTriple_smul_mid {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (c : ℝ)
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    elemTriple u (c • v) w = c • elemTriple u v w := by
  rw [elemTriple, elemTriple, TensorProduct.tmul_smul,
    TauCeti.ProjectiveTensor.mk_smul, ← TensorProduct.smul_tmul',
    TauCeti.ProjectiveTensor.mk_smul]

private lemma elemTriple_smul_right {p q r : ℝ≥0∞} {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (c : ℝ)
    (u : PiLp p (fun _ : ι₁ ↦ ℝ)) (v : PiLp q (fun _ : ι₂ ↦ ℝ))
    (w : PiLp r (fun _ : ι₃ ↦ ℝ)) :
    elemTriple u v (c • w) = c • elemTriple u v w := by
  rw [elemTriple, elemTriple, TensorProduct.tmul_smul, TauCeti.ProjectiveTensor.mk_smul]

private def rademacherSign {ι : Type*} (ε : ι → Bool) (i : ι) : ℝ :=
  if ε i then 1 else -1

private lemma abs_rademacherSign {ι : Type*} (ε : ι → Bool) (i : ι) :
    |rademacherSign ε i| = 1 := by
  cases h : ε i <;> simp [rademacherSign, h]

private lemma rademacherSign_sq {ι : Type*} (ε : ι → Bool) (i : ι) :
    rademacherSign ε i ^ 2 = 1 := by
  cases h : ε i <;> simp [rademacherSign, h]

private lemma norm_toLp_rademacherSign {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℝ≥0∞} (hr : 1 ≤ r) (ε : ι → Bool) :
    ‖(WithLp.toLp r (rademacherSign ε) : PiLp r (fun _ : ι ↦ ℝ))‖ =
      (Fintype.card ι : ℝ) ^ (r⁻¹.toReal) := by
  have heq : ‖(WithLp.toLp r (rademacherSign ε) : PiLp r (fun _ : ι ↦ ℝ))‖ =
      ‖(WithLp.toLp r (fun _ : ι ↦ (1 : ℝ)) : PiLp r (fun _ : ι ↦ ℝ))‖ := by
    rcases eq_or_ne r ⊤ with rfl | hrt
    · simp [PiLp.norm_eq_ciSup, Real.norm_eq_abs, abs_rademacherSign]
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrt
      simp [PiLp.norm_eq_sum hr_pos, Real.norm_eq_abs, abs_rademacherSign]
  rw [heq, PiLp.norm_toLp_const_one hr]

private lemma sum_rademacherSign_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (k₁ k₂ : ι) :
    ∑ ε : ι → Bool, rademacherSign ε k₁ * rademacherSign ε k₂ =
      if k₁ = k₂ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with hkk
  · subst hkk
    simp_rw [← sq, rademacherSign_sq]
    simp [Finset.sum_const, Fintype.card_pi]
  · let flip : (ι → Bool) → (ι → Bool) := fun ε ↦ Function.update ε k₁ (!ε k₁)
    have hflip_inv : Function.Involutive flip := fun ε ↦ by
      ext i
      rcases eq_or_ne i k₁ with rfl | hi
      · simp [flip]
      · simp [flip, hi]
    have hneg : ∀ ε : ι → Bool,
        rademacherSign (flip ε) k₁ * rademacherSign (flip ε) k₂ =
          -(rademacherSign ε k₁ * rademacherSign ε k₂) := by
      intro ε
      have h1 : rademacherSign (flip ε) k₁ = -rademacherSign ε k₁ := by
        cases hε : ε k₁ <;> simp [rademacherSign, flip, hε]
      have h2 : rademacherSign (flip ε) k₂ = rademacherSign ε k₂ := by
        simp [rademacherSign, flip, Ne.symm hkk]
      rw [h1, h2, neg_mul]
    have hsum : ∑ ε : ι → Bool, rademacherSign (flip ε) k₁ * rademacherSign (flip ε) k₂ =
        ∑ ε : ι → Bool, rademacherSign ε k₁ * rademacherSign ε k₂ :=
      Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ ↦ rfl
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

private lemma sum_rademacherSign_smul_sum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (v : ι → V) (k : ι) :
    ∑ ε : ι → Bool, rademacherSign ε k • (∑ k' : ι, rademacherSign ε k' • v k') =
      ((2 : ℝ) ^ Fintype.card ι) • v k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · simp [sum_rademacherSign_mul, ← Finset.sum_smul]
  · intro k' _ hk'
    simp [sum_rademacherSign_mul, ← Finset.sum_smul, Ne.symm hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma sum_rademacherSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ ε : ι → Bool, (∑ k : ι, w k * rademacherSign ε k) ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ k : ι, w k ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single k₁]
  · simp_rw [show ∀ ε : ι → Bool,
      w k₁ * rademacherSign ε k₁ * (w k₁ * rademacherSign ε k₁) =
        w k₁ ^ 2 * (rademacherSign ε k₁ * rademacherSign ε k₁) by intro _; ring]
    simp [← Finset.mul_sum, sum_rademacherSign_mul, mul_comm, sq]
  · intro k₂ _ hk₂
    simp_rw [show ∀ ε : ι → Bool,
      w k₁ * rademacherSign ε k₁ * (w k₂ * rademacherSign ε k₂) =
        (w k₁ * w k₂) * (rademacherSign ε k₁ * rademacherSign ε k₂) by intro _; ring]
    simp [← Finset.mul_sum, sum_rademacherSign_mul, Ne.symm hk₂]
  · intro hk; exact absurd (Finset.mem_univ k₁) hk

private lemma sum_le_card_rpow_half_mul_sqrt_sum_sq {α : Type*} [Fintype α] (f : α → ℝ) :
    ∑ x : α, |f x| ≤ (Fintype.card α : ℝ) ^ (1 / 2 : ℝ) * (∑ x : α, f x ^ 2) ^ (1 / 2 : ℝ) := by
  rcases isEmpty_or_nonempty α with hempty | _
  · have : IsEmpty α := hempty; simp
  have htwo_inv : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hcs := PiLp.abs_sum_mul_le_norm_toLp (one_le_two : (1 : ℝ≥0∞) ≤ 2)
    (one_le_two : (1 : ℝ≥0∞) ≤ 2) htwo_inv (fun _ : α ↦ (1 : ℝ)) (fun x ↦ |f x|)
  have h1 : ‖(WithLp.toLp 2 (fun _ : α ↦ (1 : ℝ)) : PiLp 2 (fun _ : α ↦ ℝ))‖ =
      (Fintype.card α : ℝ) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_toLp_const_one (one_le_two : (1 : ℝ≥0∞) ≤ 2)]; norm_num
  have h2 : ‖(WithLp.toLp 2 (fun x : α ↦ |f x|) : PiLp 2 (fun _ : α ↦ ℝ))‖ =
      (∑ x : α, f x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; simp [sq]
  rw [h1, h2] at hcs
  have habs : abs (∑ x : α, (1 : ℝ) * |f x|) = ∑ x : α, |f x| := by
    simp only [one_mul]; exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rwa [habs] at hcs

private lemma opNorm_piLpProjectiveTripleId_le_card
    {ι : Type*} [Fintype ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (h2r : 2 ≤ r) :
    ‖piLpProjectiveTripleIdCLM p q r ι‖ ≤ (Fintype.card ι : ℝ) := by
  classical
  have hN_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hN_nonneg fun a ↦ ?_
  let w : ι → ι → PiLp r (fun _ : ι ↦ ℝ) := fun i j ↦ WithLp.toLp r (fun k : ι ↦ a (i, j, k))
  let sliceNorm : ι × ι → ℝ :=
    fun ij ↦ ‖(WithLp.toLp 2 (fun k : ι ↦ a (ij.1, ij.2, k)) : PiLp 2 (fun _ : ι ↦ ℝ))‖
  have hdecomp : piLpProjectiveTripleIdCLM p q r ι a =
      ∑ i : ι, ∑ j : ι, elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j (1 : ℝ)) (w i j) := by
    rw [piLpProjectiveTripleIdCLM_apply, piLpProjectiveTripleBasisEquiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : w i j = ∑ k : ι, a (i, j, k) • PiLp.single r k (1 : ℝ) := by
      ext k; simp [w, Finset.sum_apply, Pi.single_apply]
    rw [hw, elemTriple_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [elemTriple_smul_right]; rfl
  rw [hdecomp]
  have htri :
      ‖∑ i : ι, ∑ j : ι,
        elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j (1 : ℝ)) (w i j)‖ ≤
      ∑ ij : ι × ι, ‖w ij.1 ij.2‖ := by
    rw [← Fintype.sum_prod_type (f := fun ij : ι × ι ↦
      elemTriple (PiLp.single p ij.1 (1 : ℝ)) (PiLp.single q ij.2 (1 : ℝ)) (w ij.1 ij.2))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
    rw [norm_elemTriple, PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, abs_one,
      one_mul, one_mul]
  have hcard : (Fintype.card (ι × ι) : ℝ) ^ (1 / 2 : ℝ) = (Fintype.card ι : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hN_nonneg]
    norm_num
  have hsum_sq : (∑ ij : ι × ι, sliceNorm ij ^ 2) ^ (1 / 2 : ℝ) = ‖a‖ := by
    have hsq1 : ∑ ij : ι × ι, sliceNorm ij ^ 2 = ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) ^ 2 := by
      simp only [sliceNorm, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_prod_type]
    rw [hsq1, PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  calc ‖∑ i : ι, ∑ j : ι,
        elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j (1 : ℝ)) (w i j)‖
      ≤ ∑ ij : ι × ι, ‖w ij.1 ij.2‖ := htri
    _ ≤ ∑ ij : ι × ι, |sliceNorm ij| := Finset.sum_le_sum fun ij _ ↦ by
        rw [abs_norm]
        exact PiLp.norm_toLp_le_of_le (one_le_two : (1 : ℝ≥0∞) ≤ 2) h2r _
    _ ≤ (Fintype.card (ι × ι) : ℝ) ^ (1 / 2 : ℝ) *
          (∑ ij : ι × ι, sliceNorm ij ^ 2) ^ (1 / 2 : ℝ) :=
        sum_le_card_rpow_half_mul_sqrt_sum_sq sliceNorm
    _ = (Fintype.card ι : ℝ) * ‖a‖ := by rw [hcard, hsum_sq]

private lemma opNorm_piLpProjectiveTripleId_le_rpow_add
    {ι : Type*} [Fintype ι] [Nonempty ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hq2 : q ≤ 2) (_h2r : 2 ≤ r) :
    ‖piLpProjectiveTripleIdCLM p q r ι‖ ≤
      (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal + (r⁻¹).toReal) := by
  classical
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := pow_pos (by norm_num) _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hN_pos.le _) fun a ↦ ?_
  let v : (ι → Bool) → PiLp r (fun _ : ι ↦ ℝ) := fun ε ↦ WithLp.toLp r (rademacherSign ε)
  let w : (ι → Bool) → ι → PiLp q (fun _ : ι ↦ ℝ) := fun ε i ↦
    WithLp.toLp q (fun j : ι ↦ ∑ k : ι, a (i, j, k) * rademacherSign ε k)
  let radSliceNorm : (ι → Bool) × ι → ℝ := fun p₀ ↦
    ‖(WithLp.toLp 2 (fun j : ι ↦ ∑ k : ι, a (p₀.2, j, k) * rademacherSign p₀.1 k) :
      PiLp 2 (fun _ : ι ↦ ℝ))‖
  have hdecomp : ((2 : ℝ) ^ Fintype.card ι) • piLpProjectiveTripleIdCLM p q r ι a =
      ∑ ε : ι → Bool, ∑ i : ι, elemTriple (PiLp.single p i (1 : ℝ)) (w ε i) (v ε) := by
    rw [piLpProjectiveTripleIdCLM_apply, piLpProjectiveTripleBasisEquiv_apply, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_expand : ∀ ε : ι → Bool,
        w ε i = ∑ j' : ι, ∑ k' : ι,
          (a (i, j', k') * rademacherSign ε k') • PiLp.single q j' (1 : ℝ) := by
      intro ε; ext j'; simp [w, Finset.sum_apply, Pi.single_apply]
    have hv_expand : ∀ ε : ι → Bool,
        v ε = ∑ k : ι, rademacherSign ε k • PiLp.single r k (1 : ℝ) := by
      intro ε; ext k; simp [v, Finset.sum_apply, Pi.single_apply]
    have hterm : ∀ ε : ι → Bool,
        elemTriple (PiLp.single p i (1 : ℝ)) (w ε i) (v ε) =
        ∑ j' : ι, ∑ k' : ι, ∑ k : ι,
          rademacherSign ε k' •
            (rademacherSign ε k •
              (a (i, j', k') •
                elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j' (1 : ℝ))
                  (PiLp.single r k (1 : ℝ)))) := by
      intro ε
      rw [hw_expand ε, hv_expand ε, elemTriple_sum_mid]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [elemTriple_sum_mid]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [elemTriple_smul_mid, elemTriple_sum_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [elemTriple_smul_right, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have hvec := sum_rademacherSign_smul_sum
      (fun k : ι ↦ a (i, j', k') •
        elemTriple (PiLp.single p i (1 : ℝ)) (PiLp.single q j' (1 : ℝ)) (PiLp.single r k (1 : ℝ)))
      k'
    dsimp only [elemTriple] at hvec
    rw [← hvec]
    simp only [elemTriple, Finset.smul_sum]
  have hw_norm_le : ∀ (ε : ι → Bool) (i : ι),
      ‖w ε i‖ ≤ (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - 1 / 2) * radSliceNorm (ε, i) := by
    intro ε i
    have hmon := PiLp.card_rpow_mul_norm_toLp_le_of_le (Fact.out : 1 ≤ q) hq2
      (fun j : ι ↦ ∑ k : ι, a (i, j, k) * rademacherSign ε k)
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
    rw [h2inv] at hmon
    calc ‖w ε i‖
        = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal) *
            ((Fintype.card ι : ℝ) ^ (-(q⁻¹).toReal) * ‖w ε i‖) := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal) *
            ((Fintype.card ι : ℝ) ^ (-(1 / 2 : ℝ)) * radSliceNorm (ε, i)) :=
          mul_le_mul_of_nonneg_left hmon (Real.rpow_nonneg hN_pos.le _)
      _ = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - 1 / 2) * radSliceNorm (ε, i) := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, sub_eq_add_neg]
  have hsum_bound :
      ‖∑ ε : ι → Bool, ∑ i : ι, elemTriple (PiLp.single p i (1 : ℝ)) (w ε i) (v ε)‖ ≤
      (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal + (q⁻¹).toReal - 1 / 2) *
        ∑ p₀ : (ι → Bool) × ι, |radSliceNorm p₀| := by
    rw [← Fintype.sum_prod_type (f := fun p₀ : (ι → Bool) × ι ↦
      elemTriple (PiLp.single p p₀.2 (1 : ℝ)) (w p₀.1 p₀.2) (v p₀.1))]
    calc ‖∑ p₀ : (ι → Bool) × ι,
          elemTriple (PiLp.single p p₀.2 (1 : ℝ)) (w p₀.1 p₀.2) (v p₀.1)‖
        ≤ ∑ p₀ : (ι → Bool) × ι,
            ‖elemTriple (PiLp.single p p₀.2 (1 : ℝ)) (w p₀.1 p₀.2) (v p₀.1)‖ := norm_sum_le _ _
      _ = ∑ p₀ : (ι → Bool) × ι, ‖w p₀.1 p₀.2‖ * (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal) := by
          refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
          rw [norm_elemTriple, PiLp.norm_single, Real.norm_eq_abs, abs_one, one_mul,
            norm_toLp_rademacherSign (Fact.out : 1 ≤ r)]
      _ ≤ ∑ p₀ : (ι → Bool) × ι,
            ((Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - 1 / 2) * |radSliceNorm p₀|) *
              (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal) := by
          refine Finset.sum_le_sum fun p₀ _ ↦ ?_
          rw [abs_norm]
          exact mul_le_mul_of_nonneg_right (hw_norm_le p₀.1 p₀.2) (Real.rpow_nonneg hN_pos.le _)
      _ = (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal + (q⁻¹).toReal - 1 / 2) *
            ∑ p₀ : (ι → Bool) × ι, |radSliceNorm p₀| := by
          simp_rw [show ∀ p₀ : (ι → Bool) × ι,
            ((Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - 1 / 2) * |radSliceNorm p₀|) *
              (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal) =
            (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal + (q⁻¹).toReal - 1 / 2) * |radSliceNorm p₀| by
              intro p₀
              rw [mul_comm _ ((Fintype.card ι : ℝ) ^ ((r⁻¹).toReal)), ← mul_assoc,
                ← Real.rpow_add hN_pos]
              congr 2; ring]
          rw [← Finset.mul_sum]
  have hcard_prod : (Fintype.card ((ι → Bool) × ι) : ℝ) ^ (1 / 2 : ℝ) =
      ((2 : ℝ) ^ Fintype.card ι) ^ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_pi]
    simp [Nat.cast_mul, Real.mul_rpow h2N_pos.le hN_pos.le]
  have hrad_hs : (∑ p₀ : (ι → Bool) × ι, radSliceNorm p₀ ^ 2) ^ (1 / 2 : ℝ) =
      ((2 : ℝ) ^ Fintype.card ι) ^ (1 / 2 : ℝ) * ‖a‖ := by
    have hsq_eq : ∑ p₀ : (ι → Bool) × ι, radSliceNorm p₀ ^ 2 =
        (2 : ℝ) ^ Fintype.card ι * ∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) ^ 2 := by
      simp only [radSliceNorm, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ sum_rademacherSign_sq (fun k : ι ↦ a (i, j, k))
    have ha_norm : (∑ i : ι, ∑ j : ι, ∑ k : ι, a (i, j, k) ^ 2) ^ (1 / 2 : ℝ) = ‖a‖ := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp [Real.norm_eq_abs, sq]
    rw [hsq_eq, Real.mul_rpow h2N_pos.le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _), ha_norm]
  have hstep1 : (2 : ℝ) ^ Fintype.card ι * ‖piLpProjectiveTripleIdCLM p q r ι a‖ ≤
      (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal + (q⁻¹).toReal - 1 / 2) *
        ((Fintype.card ((ι → Bool) × ι) : ℝ) ^ (1 / 2 : ℝ) *
          (∑ p₀ : (ι → Bool) × ι, radSliceNorm p₀ ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [← Real.norm_of_nonneg h2N_pos.le, ← norm_smul, hdecomp]
    exact hsum_bound.trans (mul_le_mul_of_nonneg_left
      (sum_le_card_rpow_half_mul_sqrt_sum_sq radSliceNorm) (Real.rpow_nonneg hN_pos.le _))
  rw [hcard_prod, hrad_hs] at hstep1
  have hcombined :
      (2 : ℝ) ^ Fintype.card ι * ‖piLpProjectiveTripleIdCLM p q r ι a‖ ≤
        (2 : ℝ) ^ Fintype.card ι *
          ((Fintype.card ι : ℝ) ^ ((q⁻¹).toReal + (r⁻¹).toReal) * ‖a‖) := by
    refine hstep1.trans_eq ?_
    calc (Fintype.card ι : ℝ) ^ ((r⁻¹).toReal + (q⁻¹).toReal - 1 / 2) *
          ((((2 : ℝ) ^ Fintype.card ι) ^ (1 / 2 : ℝ) * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ)) *
            (((2 : ℝ) ^ Fintype.card ι) ^ (1 / 2 : ℝ) * ‖a‖))
        = (((2 : ℝ) ^ Fintype.card ι) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ Fintype.card ι) ^ (1 / 2 : ℝ)) *
            (((Fintype.card ι : ℝ) ^ ((r⁻¹).toReal + (q⁻¹).toReal - 1 / 2) *
              (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ)) * ‖a‖) := by ring
      _ = (2 : ℝ) ^ Fintype.card ι *
            ((Fintype.card ι : ℝ) ^ ((q⁻¹).toReal + (r⁻¹).toReal) * ‖a‖) := by
          rw [← Real.rpow_add h2N_pos, ← Real.rpow_add hN_pos]
          have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
          have hexp : (r⁻¹).toReal + (q⁻¹).toReal - 1 / 2 + 1 / 2 =
              (q⁻¹).toReal + (r⁻¹).toReal := by ring
          rw [hhalf, Real.rpow_one, hexp]
  exact le_of_mul_le_mul_left hcombined h2N_pos

/-- **Upper bound on the three-fold `PiLp` projective tensor identification**: for a nonempty
finite index type `ι` and exponents `1 ≤ p`, `1 ≤ q ≤ 2`, `2 ≤ r ≤ ∞`,
`‖piLpProjectiveTripleIdCLM p q r ι‖ ≤`
`(Fintype.card ι : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1`. -/
theorem opNorm_piLpProjectiveTripleId_le
    {ι : Type*} [Fintype ι] [Nonempty ι] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hq2 : q ≤ 2) (h2r : 2 ≤ r) :
    ‖piLpProjectiveTripleIdCLM p q r ι‖ ≤
      (Fintype.card ι : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1 := by
  rcases le_total ((q⁻¹).toReal + (r⁻¹).toReal) 1 with hle | hge
  · rw [min_eq_left hle]
    exact opNorm_piLpProjectiveTripleId_le_rpow_add hq2 h2r
  · rw [min_eq_right hge, Real.rpow_one]
    exact opNorm_piLpProjectiveTripleId_le_card h2r

end UpperBound

/-! ### 4. Index-Bijection Invariance of the Identification Norm -/

section IndexEquivInvariance

private lemma opNorm_piLpProjectiveTripleIdCLM_le_of_equiv
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    ‖piLpProjectiveTripleIdCLM p q r ι₂‖ ≤ ‖piLpProjectiveTripleIdCLM p q r ι₁‖ := by
  classical
  let ep : PiLp p (fun _ : ι₁ ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι₂ ↦ ℝ) :=
    (LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ e).toLinearIsometry.toContinuousLinearMap
  let eq_ : PiLp q (fun _ : ι₁ ↦ ℝ) →L[ℝ] PiLp q (fun _ : ι₂ ↦ ℝ) :=
    (LinearIsometryEquiv.piLpCongrLeft q ℝ ℝ e).toLinearIsometry.toContinuousLinearMap
  let er : PiLp r (fun _ : ι₁ ↦ ℝ) →L[ℝ] PiLp r (fun _ : ι₂ ↦ ℝ) :=
    (LinearIsometryEquiv.piLpCongrLeft r ℝ ℝ e).toLinearIsometry.toContinuousLinearMap
  let T : PiLpProjectiveTriple p q r ι₁ ι₁ ι₁ →L[ℝ] PiLpProjectiveTriple p q r ι₂ ι₂ ι₂ :=
    TauCeti.ProjectiveTensor.mapL (TauCeti.ProjectiveTensor.mapL ep eq_) er
  have hT_norm : ‖T‖ ≤ 1 := by
    have hep : ‖ep‖ ≤ 1 :=
      (LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ e).toLinearIsometry.norm_toContinuousLinearMap_le
    have heq : ‖eq_‖ ≤ 1 :=
      (LinearIsometryEquiv.piLpCongrLeft q ℝ ℝ e).toLinearIsometry.norm_toContinuousLinearMap_le
    have her : ‖er‖ ≤ 1 :=
      (LinearIsometryEquiv.piLpCongrLeft r ℝ ℝ e).toLinearIsometry.norm_toContinuousLinearMap_le
    have hpq : ‖TauCeti.ProjectiveTensor.mapL ep eq_‖ ≤ 1 :=
      (TauCeti.ProjectiveTensor.norm_mapL_le ep eq_).trans
        (by simpa only [mul_one] using mul_le_mul hep heq (norm_nonneg _) zero_le_one)
    exact (TauCeti.ProjectiveTensor.norm_mapL_le _ er).trans
      (by simpa only [mul_one] using mul_le_mul hpq her (norm_nonneg _) zero_le_one)
  let eProd : (ι₁ × ι₁ × ι₁) ≃ (ι₂ × ι₂ × ι₂) := e.prodCongr (e.prodCongr e)
  let E2 : EuclideanSpace ℝ (ι₂ × ι₂ × ι₂) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι₁ × ι₁ × ι₁) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eProd.symm
  have hmap : ∀ b : EuclideanSpace ℝ (ι₂ × ι₂ × ι₂),
      piLpProjectiveTripleIdCLM p q r ι₂ b = T (piLpProjectiveTripleIdCLM p q r ι₁ (E2 b)) := by
    intro b
    rw [piLpProjectiveTripleIdCLM_apply, piLpProjectiveTripleBasisEquiv_apply,
      piLpProjectiveTripleIdCLM_apply, piLpProjectiveTripleBasisEquiv_apply, map_sum]
    symm
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    rw [map_smul]
    congr 1
    dsimp only [T]
    rw [TauCeti.ProjectiveTensor.mapL_tmul, TauCeti.ProjectiveTensor.mapL_tmul]
    simp [ep, eq_, er, LinearIsometryEquiv.piLpCongrLeft_single]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b ↦ ?_
  rw [hmap b]
  calc ‖T (piLpProjectiveTripleIdCLM p q r ι₁ (E2 b))‖
      ≤ ‖T‖ * ‖piLpProjectiveTripleIdCLM p q r ι₁ (E2 b)‖ := T.le_opNorm _
    _ ≤ 1 * (‖piLpProjectiveTripleIdCLM p q r ι₁‖ * ‖E2 b‖) :=
        mul_le_mul hT_norm ((piLpProjectiveTripleIdCLM p q r ι₁).le_opNorm (E2 b))
          (norm_nonneg _) zero_le_one
    _ = ‖piLpProjectiveTripleIdCLM p q r ι₁‖ * ‖b‖ := by rw [one_mul, E2.norm_map]

/-- **Index-bijection invariance**: any equivalence `e : ι₁ ≃ ι₂` between finite index types
preserves the operator norm of `piLpProjectiveTripleIdCLM p q r`. -/
theorem opNorm_piLpProjectiveTripleIdCLM_equiv
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    ‖piLpProjectiveTripleIdCLM p q r ι₁‖ = ‖piLpProjectiveTripleIdCLM p q r ι₂‖ :=
  le_antisymm
    (opNorm_piLpProjectiveTripleIdCLM_le_of_equiv e.symm p q r)
    (opNorm_piLpProjectiveTripleIdCLM_le_of_equiv e p q r)

end IndexEquivInvariance

end PaperLib
