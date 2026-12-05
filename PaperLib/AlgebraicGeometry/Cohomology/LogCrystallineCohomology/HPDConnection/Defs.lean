module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.LogBialgebra
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.LogDifferential.Derivation
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.LogDifferential.Kaehler
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.LogDifferential.MonoidAlgebra

/-!
# Logarithmic Connections and HPD-Stratifications: Definitions and Coordinate Calculus

This module defines monomial basis expansions and counit/cocycle operator characterizations on
`E ⊗[B] DividedPowerAlgebra B (Fin r → B)`, coordinate logarithmic derivations `θ_i`, the right
HPD algebra homomorphism `p₂ : A[ℕ^r] →ₐ[A] Γ_B(B^r)`, bundled logarithmic HPD-stratifications
(`LogHPDStratification`) and logarithmic connections (`LogConnection`), their comparison with
differential logarithmic connections over `Ω¹_{(A[ℕ^r], ℕ^r)/(A, 1)}`, and the integrability and
quasi-nilpotence predicates.

## Main declarations

- `DividedPowerAlgebra.dpTensorFinsuppEquiv`, `DividedPowerAlgebra.dpCoeffFinsupp`,
  `DividedPowerAlgebra.dpCoeffOp`, `DividedPowerAlgebra.dpCoeffFinsupp_unique`,
  `DividedPowerAlgebra.counit_iff_dpCoeffOp_zero`,
  `DividedPowerAlgebra.cocycle_iff_dpCoeffOp_comp`: monomial basis expansion of
  `E ⊗[B] DividedPowerAlgebra B (Fin r → B)` and equivalence between counit/cocycle laws and
  coordinate operator identities.
- `AddMonoidAlgebra.coordLogDeriv`, `AddMonoidAlgebra.logKaehlerD_eq_sum_coordLogDeriv`,
  `AddMonoidAlgebra.hpdRightAlgHom`, `AddMonoidAlgebra.augmentation_hpdRightAlgHom`: coordinate
  logarithmic derivations `θ_i` and right HPD algebra homomorphism `p₂ : A[ℕ^r] →ₐ[A] Γ_B(B^r)`.
- `AddMonoidAlgebra.LogHPDStratification`, `AddMonoidAlgebra.LogHPDStratification.coeffOp`,
  `AddMonoidAlgebra.LogHPDStratification.coeffOp_mul`,
  `AddMonoidAlgebra.LogHPDStratification.commute_coeffOp`: bundled logarithmic HPD-stratifications
  and their commuting coordinate operators.
- `AddMonoidAlgebra.LogConnection`, `AddMonoidAlgebra.LogConnection.diffTensorCoordEquiv`,
  `AddMonoidAlgebra.LogConnection.equivDifferentialConnection`,
  `AddMonoidAlgebra.LogConnection.IsIntegrable`,
  `AddMonoidAlgebra.LogConnection.IsQuasiNilpotent`: bundled coordinate logarithmic connections,
  differential comparison over `Ω¹_{(A[ℕ^r], ℕ^r)/(A, 1)}`, and flatness/quasi-nilpotence
  predicates.
-/

public section
noncomputable section
open scoped TensorProduct

/-! ### 1. Monomial Basis Expansion and Counit/Cocycle Laws on General `B`-Modules -/

namespace DividedPowerAlgebra
section BasisExpansion
variable (B : Type*) [CommRing B] (r : ℕ) (E : Type*) [AddCommGroup E] [Module B E]
/-- Canonical `B`-linear equivalence `(E ⊗[B] Γ_B(B^r)) ≃ₗ[B] ((Fin r → ℕ) →₀ E)` induced by the
divided-power monomial basis `{e^[ν]}_{ν : Fin r → ℕ}`. -/
def dpTensorFinsuppEquiv : (E ⊗[B] DividedPowerAlgebra B (Fin r → B)) ≃ₗ[B] ((Fin r → ℕ) →₀ E) :=
  TensorProduct.equivFinsuppOfBasisRight (dpMonomialBasis B r)

/-- Definitional equation for `dpTensorFinsuppEquiv`. -/
theorem dpTensorFinsuppEquiv_def :
    dpTensorFinsuppEquiv B r E = TensorProduct.equivFinsuppOfBasisRight (dpMonomialBasis B r) := by
  rfl

/-- Evaluating `dpTensorFinsuppEquiv` on `y ⊗ₜ e^[ν]` yields `Finsupp.single ν y`. -/
@[simp, grind =] theorem dpTensorFinsuppEquiv_tmul_dpMonomial (y : E) (ν : Fin r → ℕ) :
    dpTensorFinsuppEquiv B r E (y ⊗ₜ[B] coordDpMonomial B r ν) = Finsupp.single ν y := by
  ext μ; rw [dpTensorFinsuppEquiv_def, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    dpMonomialBasis_repr_dpMonomial]
  rcases eq_or_ne ν μ with rfl | hne <;> simp [*]

/-- Inverse expansion `(dpTensorFinsuppEquiv B r E).symm f = ∑ ν, f ν ⊗ₜ e^[ν]`. -/
@[simp, grind =] theorem dpTensorFinsuppEquiv_symm_apply (f : (Fin r → ℕ) →₀ E) :
    (dpTensorFinsuppEquiv B r E).symm f = f.sum fun ν y ↦ y ⊗ₜ[B] coordDpMonomial B r ν := by
  rw [dpTensorFinsuppEquiv_def, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Finsupp.sum_congr fun ν _ ↦ by rw [dpMonomialBasis_apply]

/-- Evaluating `(dpTensorFinsuppEquiv B r E).symm` on `Finsupp.single ν y` yields `y ⊗ₜ e^[ν]`. -/
@[grind =] theorem dpTensorFinsuppEquiv_symm_single (ν : Fin r → ℕ) (y : E) :
    (dpTensorFinsuppEquiv B r E).symm (Finsupp.single ν y) = y ⊗ₜ[B] coordDpMonomial B r ν := by
  rw [dpTensorFinsuppEquiv_symm_apply,
    Finsupp.sum_single_index (TensorProduct.zero_tmul _ (coordDpMonomial B r ν))]
end BasisExpansion
section CounitAndCocycle
variable {A B E : Type*} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}
  [AddCommGroup E] [Module A E] [Module B E] [IsScalarTower A B E]
/-- Coordinate finitely-supported operator map `E →ₗ[A] ((Fin r → ℕ) →₀ E)` attached to an
`A`-linear map `ε : E →ₗ[A] E ⊗[B] Γ_B(B^r)`. -/
def dpCoeffFinsupp (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) :
    E →ₗ[A] ((Fin r → ℕ) →₀ E) :=
  ((dpTensorFinsuppEquiv B r E).toLinearMap.restrictScalars A).comp ε

/-- Definitional equation for `dpCoeffFinsupp`. -/
theorem dpCoeffFinsupp_def (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) :
    dpCoeffFinsupp ε = ((dpTensorFinsuppEquiv B r E).toLinearMap.restrictScalars A).comp ε := by rfl

/-- Pointwise evaluation `dpCoeffFinsupp ε x = dpTensorFinsuppEquiv B r E (ε x)`. -/
@[simp, grind =] theorem dpCoeffFinsupp_apply
    (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) (x : E) :
    dpCoeffFinsupp ε x = dpTensorFinsuppEquiv B r E (ε x) := by rfl

/-- `ν`-th coordinate `A`-linear endomorphism `D_ν : E →ₗ[A] E` in `ε x = ∑ ν, D_ν x ⊗ₜ e^[ν]`. -/
def dpCoeffOp (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) (ν : Fin r → ℕ) :
    Module.End A E := (Finsupp.lapply ν).comp (dpCoeffFinsupp ε)

/-- Definitional equation for `dpCoeffOp`. -/
theorem dpCoeffOp_def (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) (ν : Fin r → ℕ) :
    dpCoeffOp ε ν = (Finsupp.lapply ν).comp (dpCoeffFinsupp ε) := by rfl

/-- Pointwise evaluation `dpCoeffOp ε ν x = dpTensorFinsuppEquiv B r E (ε x) ν`. -/
@[simp, grind =] theorem dpCoeffOp_apply (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B))
    (ν : Fin r → ℕ) (x : E) : dpCoeffOp ε ν x = dpTensorFinsuppEquiv B r E (ε x) ν := by rfl

/-- Basis expansion `ε x = ∑ ν ∈ (dpCoeffFinsupp ε x).support, D_ν x ⊗ₜ e^[ν]`. -/
theorem sum_dpCoeffOp_tmul_dpMonomial (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B))
    (x : E) :
    (∑ ν ∈ (dpCoeffFinsupp ε x).support, dpCoeffOp ε ν x ⊗ₜ[B] coordDpMonomial B r ν) = ε x := by
  have h := (dpTensorFinsuppEquiv B r E).symm_apply_apply (ε x)
  rwa [dpTensorFinsuppEquiv_symm_apply] at h

/-- **Uniqueness of the divided-power monomial expansion**: any finitely-supported family of
`A`-linear maps `g : E →ₗ[A] ((Fin r → ℕ) →₀ E)` expanding `ε` equals `dpCoeffFinsupp ε`. -/
theorem dpCoeffFinsupp_unique (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B))
    (g : E →ₗ[A] ((Fin r → ℕ) →₀ E))
    (hg : ∀ x : E, (g x).sum (fun ν y ↦ y ⊗ₜ[B] coordDpMonomial B r ν) = ε x) :
    g = dpCoeffFinsupp ε := by
  ext x ν; have h := congrArg (dpTensorFinsuppEquiv B r E) (hg x)
  rw [← dpTensorFinsuppEquiv_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact DFunLike.congr_fun h ν

/-- Two `A`-linear maps `ε₁, ε₂ : E →ₗ[A] E ⊗[B] Γ_B(B^r)` are equal iff all `dpCoeffOp` match. -/
theorem ext_dpCoeffOp {ε₁ ε₂ : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)}
    (h : ∀ ν : Fin r → ℕ, dpCoeffOp ε₁ ν = dpCoeffOp ε₂ ν) : ε₁ = ε₂ := by
  ext x; apply (dpTensorFinsuppEquiv B r E).injective; ext ν; exact DFunLike.congr_fun (h ν) x

/-- Evaluating `rid ∘ (id_E ⊗ augmentation)` on `ε x` extracts `dpCoeffOp ε 0 x`. -/
theorem rid_lTensor_augmentation_apply
    (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) (x : E) :
    TensorProduct.rid B E (LinearMap.lTensor E (augmentation B (Fin r → B)).toLinearMap (ε x)) =
      dpCoeffOp ε 0 x := by
  conv_lhs => rw [← sum_dpCoeffOp_tmul_dpMonomial ε x]
  rw [map_sum, map_sum]; simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    augmentation_dpMonomial, TensorProduct.rid_tmul]
  by_cases h0 : (0 : Fin r → ℕ) ∈ (dpCoeffFinsupp ε x).support
  · rw [Finset.sum_eq_single 0 (fun ν _ hν ↦ by simp [hν]) (fun h ↦ (h h0).elim)]; simp
  · rw [Finset.sum_eq_zero fun ν hν ↦ by simp [show ν ≠ 0 from fun h ↦ h0 (h ▸ hν)]]
    exact (Finsupp.notMem_support_iff.mp h0).symm

/-- **Intrinsic counit characterization**: `(rid_B ∘ (id_E ⊗ augmentation)) ∘ ε = id_E` iff
`dpCoeffOp ε 0 = 1`. -/
theorem counit_iff_dpCoeffOp_zero (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) :
    (∀ x : E, TensorProduct.rid B E
      (LinearMap.lTensor E (augmentation B (Fin r → B)).toLinearMap (ε x)) = x) ↔
      dpCoeffOp ε 0 = 1 := by
  simp only [rid_lTensor_augmentation_apply, LinearMap.ext_iff, one_apply_eq_self]

private def dpPairBasis : Module.Basis ((Fin r → ℕ) × (Fin r → ℕ)) B
      (DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B)) :=
  (dpMonomialBasis B r).tensorProduct (dpMonomialBasis B r)

private lemma dpPairEquiv_tmul (y : E) (μ ν : Fin r → ℕ) :
    TensorProduct.equivFinsuppOfBasisRight (dpPairBasis (B := B) (r := r))
      (y ⊗ₜ[B] (coordDpMonomial B r μ ⊗ₜ[B] coordDpMonomial B r ν)) = Finsupp.single (μ, ν) y := by
  ext ⟨μ', ν'⟩; rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, dpPairBasis,
    Module.Basis.tensorProduct_repr_tmul_apply, dpMonomialBasis_repr_dpMonomial,
    dpMonomialBasis_repr_dpMonomial]
  rcases eq_or_ne μ μ' with rfl | hμ
  · rcases eq_or_ne ν ν' with rfl | hν <;> simp [*]
  · simp [hμ]

private lemma dpPairEquiv_lTensor_logComul_apply
    (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) (x : E) (μ ν : Fin r → ℕ) :
    TensorProduct.equivFinsuppOfBasisRight (dpPairBasis (B := B) (r := r))
        (LinearMap.lTensor E (logComul B r).toLinearMap (ε x)) (μ, ν) =
      ∑ lam ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (μ i + ν i + 1)),
        (∏ i : Fin r, Nat.logHPDConst (μ i) (ν i) (lam i)) • dpCoeffOp ε lam x := by
  let app := Finsupp.lapply (R := A) (M := E) (μ, ν)
  have hsingle : ∀ (μ' ν' : Fin r → ℕ) (y : E),
      app (Finsupp.single (μ', ν') y) = if μ' = μ ∧ ν' = ν then y else 0 := fun μ' ν' y ↦ by
    change (Finsupp.single (μ', ν') y) (μ, ν) = _; simp [Finsupp.single_apply, Prod.ext_iff]
  change app (TensorProduct.equivFinsuppOfBasisRight (dpPairBasis (B := B) (r := r))
    (LinearMap.lTensor E (logComul B r).toLinearMap (ε x))) = _
  conv_lhs => rw [← sum_dpCoeffOp_tmul_dpMonomial ε x]
  simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, logComul_dpMonomial,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_nsmul, dpPairEquiv_tmul, hsingle]
  have hterm : ∀ lam : Fin r → ℕ,
      (∑ μ' ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (lam i + 1)),
        ∑ ν' ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (lam i + 1)),
          (∏ i : Fin r, Nat.logHPDConst (μ' i) (ν' i) (lam i)) •
            (if μ' = μ ∧ ν' = ν then dpCoeffOp ε lam x else 0)) =
        (∏ i : Fin r, Nat.logHPDConst (μ i) (ν i) (lam i)) • dpCoeffOp ε lam x := fun lam ↦ by
    by_cases hμ : μ ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (lam i + 1)) <;>
      by_cases hν : ν ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (lam i + 1))
    · rw [Finset.sum_eq_single μ (fun μ' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
          (fun h ↦ (h hμ).elim),
        Finset.sum_eq_single ν (fun ν' _ hne ↦ by simp [hne]) (fun h ↦ (h hν).elim)]; simp
    · rw [Finset.sum_eq_zero fun μ' _ ↦ Finset.sum_eq_zero fun ν' hν' ↦ by
          simp [show ν' ≠ ν from fun h ↦ hν (h ▸ hν')]]
      rw [Fintype.mem_piFinset] at hν; push Not at hν; obtain ⟨i, hi⟩ := hν
      rw [Finset.mem_range, not_lt] at hi; rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (Nat.logHPDConst_eq_zero_of_lt_max (lt_of_lt_of_le hi (le_max_right _ _))), zero_smul]
    · rw [Finset.sum_eq_zero fun μ' hμ' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [show μ' ≠ μ from fun h ↦ hμ (h ▸ hμ')]]
      rw [Fintype.mem_piFinset] at hμ; push Not at hμ; obtain ⟨i, hi⟩ := hμ
      rw [Finset.mem_range, not_lt] at hi; rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (Nat.logHPDConst_eq_zero_of_lt_max (lt_of_lt_of_le hi (le_max_left _ _))), zero_smul]
    · rw [Finset.sum_eq_zero fun μ' hμ' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [show μ' ≠ μ from fun h ↦ hμ (h ▸ hμ')]]
      rw [Fintype.mem_piFinset] at hμ; push Not at hμ; obtain ⟨i, hi⟩ := hμ
      rw [Finset.mem_range, not_lt] at hi; rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (Nat.logHPDConst_eq_zero_of_lt_max (lt_of_lt_of_le hi (le_max_left _ _))), zero_smul]
  simp_rw [hterm]
  refine (Finset.sum_subset Finset.subset_union_left fun lam _ hnot ↦ by
      rw [show dpCoeffOp ε lam x = 0 from Finsupp.notMem_support_iff.mp hnot, smul_zero]).trans
    (Finset.sum_subset Finset.subset_union_right fun lam _ hlam ↦ ?_).symm
  rw [Fintype.mem_piFinset] at hlam; push Not at hlam; obtain ⟨i, hi⟩ := hlam
  rw [Finset.mem_range, not_lt] at hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.logHPDConst_eq_zero_of_add_lt hi), zero_smul]

private lemma dpPairEquiv_rhs_apply
    (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) (x : E) (μ ν : Fin r → ℕ) :
    TensorProduct.equivFinsuppOfBasisRight (dpPairBasis (B := B) (r := r))
        ((dpCoeffFinsupp ε x).sum fun ν' z ↦ (dpCoeffFinsupp ε z).sum fun μ' w ↦
            w ⊗ₜ[B] (coordDpMonomial B r μ' ⊗ₜ[B] coordDpMonomial B r ν')) (μ, ν) =
      dpCoeffOp ε μ (dpCoeffOp ε ν x) := by
  let app := Finsupp.lapply (R := A) (M := E) (μ, ν)
  have hsingle : ∀ (μ' ν' : Fin r → ℕ) (y : E),
      app (Finsupp.single (μ', ν') y) = if μ' = μ ∧ ν' = ν then y else 0 := fun μ' ν' y ↦ by
    change (Finsupp.single (μ', ν') y) (μ, ν) = _; simp [Finsupp.single_apply, Prod.ext_iff]
  change app (TensorProduct.equivFinsuppOfBasisRight (dpPairBasis (B := B) (r := r)) _) = _
  simp only [Finsupp.sum, map_sum, dpPairEquiv_tmul, hsingle]
  by_cases hν : ν ∈ (dpCoeffFinsupp ε x).support
  · rw [Finset.sum_eq_single ν (fun ν' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
        (fun h ↦ (h hν).elim)]
    by_cases hμ : μ ∈ (dpCoeffFinsupp ε (dpCoeffFinsupp ε x ν)).support
    · rw [Finset.sum_eq_single μ (fun μ' _ hne ↦ by simp [hne]) (fun h ↦ (h hμ).elim)]; simp
    · rw [Finset.sum_eq_zero fun μ' hμ' ↦ by simp [show μ' ≠ μ from fun h ↦ hμ (h ▸ hμ')]]
      exact (Finsupp.notMem_support_iff.mp hμ).symm
  · rw [Finset.sum_eq_zero fun ν' hν' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [show ν' ≠ ν from fun h ↦ hν (h ▸ hν')],
      show dpCoeffOp ε ν x = 0 from Finsupp.notMem_support_iff.mp hν, map_zero]

/-- **Logarithmic HPD cocycle characterization**: `(id_E ⊗ Δ_log) ∘ ε` matches the iterated basis
expansion `∑_{μ, ν} D_μ(D_ν x) ⊗ₜ e^[μ] ⊗ₜ e^[ν]` if and only if the coordinate operators
satisfy `D_μ * D_ν = ∑ λ, (∏ i, logHPDConst (μ i) (ν i) (λ i)) • D_λ` for all `μ, ν : Fin r → ℕ`. -/
theorem cocycle_iff_dpCoeffOp_comp (ε : E →ₗ[A] E ⊗[B] DividedPowerAlgebra B (Fin r → B)) :
    (∀ x : E, LinearMap.lTensor E (logComul B r).toLinearMap (ε x) =
        (dpCoeffFinsupp ε x).sum fun ν z ↦ (dpCoeffFinsupp ε z).sum fun μ w ↦
          w ⊗ₜ[B] (coordDpMonomial B r μ ⊗ₜ[B] coordDpMonomial B r ν)) ↔
      ∀ μ ν : Fin r → ℕ, dpCoeffOp ε μ * dpCoeffOp ε ν =
        ∑ lam ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (μ i + ν i + 1)),
          (∏ i : Fin r, Nat.logHPDConst (μ i) (ν i) (lam i)) • dpCoeffOp ε lam := by
  constructor
  · intro h μ ν; ext x
    have hx := congrArg (fun t ↦ TensorProduct.equivFinsuppOfBasisRight
      (dpPairBasis (B := B) (r := r)) t (μ, ν)) (h x)
    rw [dpPairEquiv_lTensor_logComul_apply, dpPairEquiv_rhs_apply] at hx
    simpa [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] using hx.symm
  · intro h x; apply (TensorProduct.equivFinsuppOfBasisRight
      (dpPairBasis (B := B) (r := r))).injective
    ext ⟨μ, ν⟩; rw [dpPairEquiv_lTensor_logComul_apply, dpPairEquiv_rhs_apply]
    simpa [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] using
      (DFunLike.congr_fun (h μ ν) x).symm
end CounitAndCocycle
end DividedPowerAlgebra

/-! ### 2. Coordinate Logarithmic Algebra, Connections, and HPD-Stratifications -/

namespace AddMonoidAlgebra
section CoordLogDerivAndHPD
variable (A : Type*) [CommRing A] (r : ℕ)
private def coordDerivLinear (i : Fin r) :
    AddMonoidAlgebra A (Fin r → ℕ) →ₗ[A] AddMonoidAlgebra A (Fin r → ℕ) := LinearMap.comp
    (Finsupp.lsum A (M := A) fun m : Fin r → ℕ ↦ (m i : ℕ) • AddMonoidAlgebra.lsingle (R := A) m)
    (AddMonoidAlgebra.coeffLinearEquiv A (S := A) (M := Fin r → ℕ)).toLinearMap

private lemma coordDerivLinear_single (i : Fin r) (m : Fin r → ℕ) (a : A) :
    coordDerivLinear A r i (single m a) = m i • single m a := by
  rw [coordDerivLinear, LinearMap.comp_apply]
  change (Finsupp.lsum A (M := A) fun n : Fin r → ℕ ↦
      (n i : ℕ) • AddMonoidAlgebra.lsingle (R := A) n) (Finsupp.single m a) = m i • single m a
  rw [Finsupp.lsum_single, LinearMap.smul_apply, lsingle_apply]

/-- `i`-th coordinate logarithmic derivation `θ_i : A[ℕ^r] → A[ℕ^r]` sending `x^m ↦ m_i x^m`. -/
def coordLogDeriv (i : Fin r) :
    Derivation A (AddMonoidAlgebra A (Fin r → ℕ)) (AddMonoidAlgebra A (Fin r → ℕ)) where
  toLinearMap := coordDerivLinear A r i
  map_one_eq_zero' := by
    change coordDerivLinear A r i (single 0 1) = 0
    rw [coordDerivLinear_single, Pi.zero_apply, zero_smul]
  leibniz' f g := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hf₁ hf₂ =>
      simp only [add_mul, map_add, add_smul, smul_add] at hf₁ hf₂ ⊢; rw [hf₁, hf₂, add_add_add_comm]
    | single m₁ a₁ =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hg₁ hg₂ =>
        simp only [mul_add, map_add, smul_add, add_smul] at hg₁ hg₂ ⊢
        rw [hg₁, hg₂, add_add_add_comm]
      | single m₂ a₂ =>
        simp only [single_mul_single, coordDerivLinear_single, Pi.add_apply, smul_eq_mul,
          mul_smul_comm, add_smul, mul_comm a₂ a₁, add_comm m₂ m₁]
        exact add_comm _ _

/-- Action of `coordLogDeriv A r i` on a monomial `single m a` scales by the `i`-th exponent
`m i`. -/
@[simp, grind =] theorem coordLogDeriv_single (i : Fin r) (m : Fin r → ℕ) (a : A) :
    coordLogDeriv A r i (single m a) = m i • single m a := coordDerivLinear_single A r i m a

/-- Action of `coordLogDeriv A r i` on a coordinate monomial `a x_j` fixes `a x_j` when `j = i`
and vanishes otherwise. -/
@[grind =] theorem coordLogDeriv_single_piSingle (i j : Fin r) (a : A) :
    coordLogDeriv A r i (single (Pi.single j (1 : ℕ)) a) =
      if j = i then single (Pi.single j (1 : ℕ)) a else 0 := by
  rw [coordLogDeriv_single]; rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- Pairwise commutation `[θ_i, θ_j] = 0` of the coordinate logarithmic derivations. -/
theorem commute_coordLogDeriv (i j : Fin r) :
    Commute (coordLogDeriv A r i).toLinearMap (coordLogDeriv A r j).toLinearMap := by
  refine LinearMap.ext fun b ↦ ?_
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single m a =>
    change coordLogDeriv A r i (coordLogDeriv A r j (single m a)) =
      coordLogDeriv A r j (coordLogDeriv A r i (single m a))
    rw [coordLogDeriv_single A r j, map_nsmul, coordLogDeriv_single A r i,
      map_nsmul, coordLogDeriv_single A r j, smul_comm (m i)]

/-- Decomposition `D b = ∑ i, θ_i(b) • coordinateBasis A r i` of the universal logarithmic Kähler
differential on `(A[ℕ^r], ℕ^r)` over `(A, 1)`. -/
theorem logKaehlerD_eq_sum_coordLogDeriv (b : AddMonoidAlgebra A (Fin r → ℕ)) :
    LogKaehlerDifferential.D A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) b =
      ∑ i : Fin r, coordLogDeriv A r i b • LogKaehlerDifferential.coordinateBasis A r i := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    simp only [map_add, add_smul, Finset.sum_add_distrib] at h₁ h₂ ⊢; rw [h₁, h₂]
  | single m a =>
    have hsa : single m a = algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) a *
        AddMonoidAlgebra.of A (Fin r → ℕ) (Multiplicative.ofAdd m) := by
      change single m a = single 0 (algebraMap A A a) *
        AddMonoidAlgebra.of A (Fin r → ℕ) (Multiplicative.ofAdd m)
      rw [Algebra.algebraMap_self, RingHom.id_apply, of_apply, toAdd_ofAdd,
        single_mul_single, zero_add, mul_one]
    conv_lhs => rw [hsa]
    rw [(LogKaehlerDifferential.D _ _ _ _).leibniz,
      (LogKaehlerDifferential.D _ _ _ _).map_algebraMap, smul_zero, add_zero,
      LogKaehlerDifferential.D_preLog, smul_smul, ← hsa]
    let dQ : (Fin r → ℕ) →+ LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) :=
      (LogKaehlerDifferential.dlog A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))).comp
        { toFun := fun x : Fin r → ℕ ↦ Additive.ofMul (Multiplicative.ofAdd x)
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hdlog : dQ m = ∑ i : Fin r, m i • LogKaehlerDifferential.coordinateBasis A r i := by
      conv_lhs => rw [show m = ∑ i : Fin r, m i • Pi.single i (1 : ℕ) by
        ext j; simp [Pi.single_apply]]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul]; change m i • LogKaehlerDifferential.dlog A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))
        (Additive.ofMul (Multiplicative.ofAdd (Pi.single i (1 : ℕ)))) = _
      rw [← LogKaehlerDifferential.coordinateBasis_apply]
    change single m a • dQ m = _; rw [hdlog, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordLogDeriv_single, smul_comm (single m a) (m i),
      ← Nat.cast_smul_eq_nsmul (AddMonoidAlgebra A (Fin r → ℕ)) (m i),
      ← Nat.cast_smul_eq_nsmul (AddMonoidAlgebra A (Fin r → ℕ)) (m i), smul_assoc]

private def hpdRightMonoidHom : Multiplicative (Fin r → ℕ) →*
      DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ))
        (Fin r → AddMonoidAlgebra A (Fin r → ℕ)) where
  toFun m := ∏ i : Fin r,
    (algebraMap (AddMonoidAlgebra A (Fin r → ℕ)) _ (single (Pi.single i (1 : ℕ)) (1 : A)) *
      (1 + DividedPowerAlgebra.dp (AddMonoidAlgebra A (Fin r → ℕ)) 1
        (Pi.single i (1 : AddMonoidAlgebra A (Fin r → ℕ))))) ^ (m.toAdd i)
  map_one' := by simp [toAdd_one]
  map_mul' x y := by simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Right HPD algebra homomorphism `p₂ : A[ℕ^r] →ₐ[A] Γ_B(B^r)` sending each coordinate generator
`x_i = single (Pi.single i 1) 1` to `x_i • (1 + dp B 1 (Pi.single i 1))`. -/
def hpdRightAlgHom : AddMonoidAlgebra A (Fin r → ℕ) →ₐ[A]
      DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ))
        (Fin r → AddMonoidAlgebra A (Fin r → ℕ)) :=
  AddMonoidAlgebra.lift A _ (Fin r → ℕ) (hpdRightMonoidHom A r)

/-- Value of `hpdRightAlgHom A r` on a monomial `single m a`. -/
@[simp, grind =] theorem hpdRightAlgHom_single (m : Fin r → ℕ) (a : A) :
    hpdRightAlgHom A r (single m a) = a • ∏ i : Fin r,
        (algebraMap (AddMonoidAlgebra A (Fin r → ℕ)) _ (single (Pi.single i (1 : ℕ)) (1 : A)) *
          (1 + DividedPowerAlgebra.dp (AddMonoidAlgebra A (Fin r → ℕ)) 1
            (Pi.single i (1 : AddMonoidAlgebra A (Fin r → ℕ))))) ^ (m i) :=
  AddMonoidAlgebra.lift_single (hpdRightMonoidHom A r) m a

/-- `hpdRightAlgHom A r` maps constant monomials `single 0 a` to `algebraMap A _ a`. -/
@[grind =] theorem hpdRightAlgHom_single_zero (a : A) :
    hpdRightAlgHom A r (single 0 a) = algebraMap A _ a := by
  rw [hpdRightAlgHom_single]; simp [Algebra.algebraMap_eq_smul_one]

/-- `hpdRightAlgHom A r` maps the `i`-th coordinate generator `x_i` to `x_i • (1 + γ_1(e_i))`. -/
@[grind =] theorem hpdRightAlgHom_single_piSingle_one (i : Fin r) :
    hpdRightAlgHom A r (single (Pi.single (M := fun _ : Fin r ↦ ℕ) i 1) (1 : A)) =
      single (Pi.single (M := fun _ : Fin r ↦ ℕ) i 1) (1 : A) •
        (1 + DividedPowerAlgebra.dp (AddMonoidAlgebra A (Fin r → ℕ)) 1
          (Pi.single (M := fun _ : Fin r ↦ AddMonoidAlgebra A (Fin r → ℕ)) i 1)) := by
  rw [hpdRightAlgHom_single, one_smul, Finset.prod_eq_single i]
  · simp [Algebra.smul_def]
  · intro j _ hne; rw [Pi.single_eq_of_ne (M := fun _ : Fin r ↦ ℕ) hne, pow_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Counit compatibility `augmentation ∘ p₂ = id` on `B = AddMonoidAlgebra A (Fin r → ℕ)`. -/
@[simp, grind =] theorem augmentation_hpdRightAlgHom (b : AddMonoidAlgebra A (Fin r → ℕ)) :
    DividedPowerAlgebra.augmentation (AddMonoidAlgebra A (Fin r → ℕ))
        (Fin r → AddMonoidAlgebra A (Fin r → ℕ)) (hpdRightAlgHom A r b) = b := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single m a =>
    rw [hpdRightAlgHom_single, ← IsScalarTower.algebraMap_smul (AddMonoidAlgebra A (Fin r → ℕ)) a,
      AlgHom.map_smul_of_tower, IsScalarTower.algebraMap_smul, map_prod]
    have hterm : ∀ i : Fin r, DividedPowerAlgebra.augmentation (AddMonoidAlgebra A (Fin r → ℕ))
          (Fin r → AddMonoidAlgebra A (Fin r → ℕ))
          ((algebraMap (AddMonoidAlgebra A (Fin r → ℕ)) _ (single (Pi.single i (1 : ℕ)) (1 : A)) *
            (1 + DividedPowerAlgebra.dp (AddMonoidAlgebra A (Fin r → ℕ)) 1
              (Pi.single i (1 : AddMonoidAlgebra A (Fin r → ℕ))))) ^ m i) =
          single (m i • Pi.single i (1 : ℕ)) (1 : A) := fun i ↦ by
      rw [map_pow, map_mul, AlgHom.commutes, map_add, map_one,
        DividedPowerAlgebra.augmentation_dp_of_ne_zero one_ne_zero, add_zero, mul_one,
        Algebra.algebraMap_self, RingHom.id_apply, single_pow, one_pow]
    simp_rw [hterm]
    have hprod : ∀ s : Finset (Fin r), (∏ i ∈ s, single (m i • Pi.single i (1 : ℕ)) (1 : A)) =
          single (∑ i ∈ s, m i • Pi.single i (1 : ℕ)) (1 : A) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [one_def]
      | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, single_mul_single, mul_one]
    rw [hprod, smul_single, smul_eq_mul, mul_one]; congr 1; ext j; simp [Pi.single_apply]
end CoordLogDerivAndHPD
section Definitions
variable (A : Type*) [CommRing A] (r : ℕ) (E : Type*) [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
/-- **Logarithmic HPD-stratification** on a module `E` over `(A[ℕ^r], ℕ^r)` (when `[IsScalarTower A
(AddMonoidAlgebra A (Fin r → ℕ)) E]`): an `A`-linear map `ε : E →ₗ[A] E ⊗[B] Γ_B(B^r)` that is
`p₂`-semilinear and satisfies counit and HPD cocycle laws. -/
@[ext]
structure LogHPDStratification [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E] where
  /-- Underlying `A`-linear coaction map `E →ₗ[A] E ⊗[B] Γ_B(B^r)`. -/
  toLinearMap : E →ₗ[A] E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
    DividedPowerAlgebra (AddMonoidAlgebra A (Fin r → ℕ)) (Fin r → AddMonoidAlgebra A (Fin r → ℕ))
  /-- Semilinearity `ε (b • y) = (1_E ⊗ p₂(b)) (ε y)` along `hpdRightAlgHom A r`. -/
  map_smul_right : ∀ (b : AddMonoidAlgebra A (Fin r → ℕ)) (y : E),
    toLinearMap (b • y) = LinearMap.lTensor E
      (Algebra.lmul (AddMonoidAlgebra A (Fin r → ℕ)) _ (hpdRightAlgHom A r b)) (toLinearMap y)
  /-- Counit law `(rid_B ∘ (id_E ⊗ augmentation)) (ε y) = y`. -/
  counit : ∀ y : E, TensorProduct.rid (AddMonoidAlgebra A (Fin r → ℕ)) E
    (LinearMap.lTensor E (DividedPowerAlgebra.augmentation (AddMonoidAlgebra A (Fin r → ℕ))
      (Fin r → AddMonoidAlgebra A (Fin r → ℕ))).toLinearMap (toLinearMap y)) = y
  /-- Logarithmic HPD cocycle law `(id_E ⊗ Δ_log) (ε y) = ∑_{μ, ν} D_μ(D_ν y) ⊗ₜ e^[μ] ⊗ₜ e^[ν]`. -/
  cocycle : ∀ y : E, LinearMap.lTensor E
      (DividedPowerAlgebra.logComul (AddMonoidAlgebra A (Fin r → ℕ)) r).toLinearMap
      (toLinearMap y) = (DividedPowerAlgebra.dpCoeffFinsupp toLinearMap y).sum fun ν z ↦
      (DividedPowerAlgebra.dpCoeffFinsupp toLinearMap z).sum fun μ w ↦
        w ⊗ₜ[AddMonoidAlgebra A (Fin r → ℕ)]
          (DividedPowerAlgebra.coordDpMonomial (AddMonoidAlgebra A (Fin r → ℕ)) r μ ⊗ₜ
            DividedPowerAlgebra.coordDpMonomial (AddMonoidAlgebra A (Fin r → ℕ)) r ν)

/-- **Logarithmic connection** on a module `E` over `(A[ℕ^r], ℕ^r)` over `(A, 1)`: a tuple of
`A`-linear coordinate operators `∇_i : E →ₗ[A] E` satisfying the logarithmic Leibniz rule. -/
@[ext]
structure LogConnection where
  /-- `i`-th coordinate `A`-linear operator `∇_i : E →ₗ[A] E`. -/
  coordOp : Fin r → Module.End A E
  /-- Logarithmic Leibniz rule `∇_i (b • y) = b • ∇_i y + θ_i(b) • y`. -/
  leibniz : ∀ (i : Fin r) (b : AddMonoidAlgebra A (Fin r → ℕ)) (y : E),
    coordOp i (b • y) = b • coordOp i y + coordLogDeriv A r i b • y
end Definitions
namespace LogHPDStratification
variable {A : Type*} [CommRing A] {r : ℕ} {E : Type*} [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]
/-- `ν`-th coordinate operator `D_ν : E →ₗ[A] E` of a logarithmic HPD-stratification `ε`. -/
def coeffOp (ε : LogHPDStratification A r E) (ν : Fin r → ℕ) : Module.End A E :=
  DividedPowerAlgebra.dpCoeffOp ε.toLinearMap ν

/-- Definitional equation for `LogHPDStratification.coeffOp`. -/
theorem coeffOp_def (ε : LogHPDStratification A r E) (ν : Fin r → ℕ) :
    ε.coeffOp ν = DividedPowerAlgebra.dpCoeffOp ε.toLinearMap ν := by rfl

/-- The zeroth coordinate operator of a logarithmic HPD-stratification is the identity. -/
@[simp, grind =] theorem coeffOp_zero (ε : LogHPDStratification A r E) : ε.coeffOp 0 = 1 :=
  (DividedPowerAlgebra.counit_iff_dpCoeffOp_zero ε.toLinearMap).mp ε.counit

/-- Operator product expansion of `ε.coeffOp` from the logarithmic HPD cocycle law. -/
theorem coeffOp_mul (ε : LogHPDStratification A r E) (μ ν : Fin r → ℕ) : ε.coeffOp μ * ε.coeffOp ν =
      ∑ lam ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (μ i + ν i + 1)),
        (∏ i : Fin r, Nat.logHPDConst (μ i) (ν i) (lam i)) • ε.coeffOp lam :=
  (DividedPowerAlgebra.cocycle_iff_dpCoeffOp_comp ε.toLinearMap).mp ε.cocycle μ ν

/-- Pairwise commutation `[D_μ, D_ν] = 0` of all coordinate operators of `ε`. -/
theorem commute_coeffOp (ε : LogHPDStratification A r E) (μ ν : Fin r → ℕ) :
    Commute (ε.coeffOp μ) (ε.coeffOp ν) := by
  rw [Commute, SemiconjBy, ε.coeffOp_mul μ ν, ε.coeffOp_mul ν μ,
    show (fun i : Fin r ↦ Finset.range (μ i + ν i + 1)) =
      fun i : Fin r ↦ Finset.range (ν i + μ i + 1) by ext i; rw [add_comm (μ i) (ν i)]]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ Nat.logHPDConst_comm (ν i) (μ i) (lam i)
end LogHPDStratification
namespace LogConnection
section DiffBasis
variable (A : Type*) [CommRing A] (r : ℕ) (E : Type*) [AddCommGroup E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
/-- `B`-linear coordinate equivalence `(E ⊗[B] Ω¹_{(B, ℕ^r)/(A, 1)}) ≃ₗ[B] (Fin r → E)` induced by
`LogKaehlerDifferential.coordinateBasis A r`. -/
def diffTensorCoordEquiv : (E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
        LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
          (AddMonoidAlgebra.of A (Fin r → ℕ))
          (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))) ≃ₗ[AddMonoidAlgebra A (Fin r → ℕ)]
      (Fin r → E) :=
  (TensorProduct.equivFinsuppOfBasisRight (LogKaehlerDifferential.coordinateBasis A r)).trans
    (Finsupp.linearEquivFunOnFinite (AddMonoidAlgebra A (Fin r → ℕ)) E (Fin r))

/-- Evaluating `diffTensorCoordEquiv` on `y ⊗ₜ dlog(x_i)` yields `Pi.single i y`. -/
@[simp, grind =] theorem diffTensorCoordEquiv_tmul_dlog_single (y : E) (i : Fin r) :
    diffTensorCoordEquiv A r E
        (y ⊗ₜ LogKaehlerDifferential.dlog A (AddMonoidAlgebra A (Fin r → ℕ))
          (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))
          (Additive.ofMul (Multiplicative.ofAdd (Pi.single i 1)))) =
      Pi.single i y := by
  ext j
  rw [← LogKaehlerDifferential.coordinateBasis_apply]
  simp only [diffTensorCoordEquiv, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self]
  rcases eq_or_ne i j with rfl | hne <;> simp [*]

/-- Evaluating `diffTensorCoordEquiv` on `y ⊗ₜ coordinateBasis A r i` yields `Pi.single i y`. -/
@[grind =] theorem diffTensorCoordEquiv_tmul_coordinateBasis (y : E) (i : Fin r) :
    diffTensorCoordEquiv A r E (y ⊗ₜ LogKaehlerDifferential.coordinateBasis A r i) =
      Pi.single i y := by
  ext j
  simp only [diffTensorCoordEquiv, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self]
  rcases eq_or_ne i j with rfl | hne <;> simp [*]

/-- Inverse expansion `(diffTensorCoordEquiv A r E).symm v = ∑ i, v i ⊗ₜ dlog(x_i)`. -/
@[simp, grind =] theorem diffTensorCoordEquiv_symm_apply (v : Fin r → E) :
    (diffTensorCoordEquiv A r E).symm v =
      ∑ i : Fin r, v i ⊗ₜ LogKaehlerDifferential.coordinateBasis A r i := by
  simp only [diffTensorCoordEquiv, LinearEquiv.symm_trans_apply,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Finsupp.sum_fintype _ _ fun _ ↦ TensorProduct.zero_tmul _ _
end DiffBasis
section DifferentialEquiv
variable (A : Type*) [CommRing A] (r : ℕ) (E : Type*) [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
  [IsScalarTower A (AddMonoidAlgebra A (Fin r → ℕ)) E]
/-- **Equivalence between coordinate logarithmic connections and differential logarithmic
connections** `D_diff : E →ₗ[A] E ⊗[B] Ω¹_{(B, ℕ^r)/(A, 1)}` satisfying the Kähler Leibniz rule
`D_diff (b • y) = b • D_diff y + y ⊗ₜ D b`. -/
def equivDifferentialConnection : LogConnection A r E ≃
      { D_diff : E →ₗ[A] E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
            LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
              (AddMonoidAlgebra.of A (Fin r → ℕ))
              (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) //
        ∀ (b : AddMonoidAlgebra A (Fin r → ℕ)) (y : E), D_diff (b • y) = b • D_diff y +
            y ⊗ₜ LogKaehlerDifferential.D A (AddMonoidAlgebra A (Fin r → ℕ))
              (AddMonoidAlgebra.of A (Fin r → ℕ))
              (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) b } where
  toFun conn := ⟨((diffTensorCoordEquiv A r E).symm.toLinearMap.restrictScalars A).comp
        (LinearMap.pi conn.coordOp), fun b y ↦ by
        simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
          Function.comp_apply, diffTensorCoordEquiv_symm_apply, LinearMap.pi_apply, conn.leibniz,
          TensorProduct.add_tmul, Finset.sum_add_distrib, Finset.smul_sum,
          TensorProduct.smul_tmul', logKaehlerD_eq_sum_coordLogDeriv, TensorProduct.tmul_sum,
          TensorProduct.tmul_smul]⟩
  invFun D_diff :=
    { coordOp := fun i ↦ (LinearMap.proj i).comp
        (((diffTensorCoordEquiv A r E).toLinearMap.restrictScalars A).comp D_diff.1)
      leibniz := fun i b y ↦ by
        have h := congrArg (fun t ↦ diffTensorCoordEquiv A r E t i) (D_diff.2 b y)
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
          logKaehlerD_eq_sum_coordLogDeriv, TensorProduct.tmul_sum, map_sum,
          TensorProduct.tmul_smul, diffTensorCoordEquiv_tmul_coordinateBasis, Finset.sum_apply] at h
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [Pi.single_eq_of_ne (Ne.symm hji), smul_zero])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim), Pi.single_eq_same] at h
        exact h }
  left_inv conn := by
    ext i y
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.proj_apply, LinearMap.pi_apply]
  right_inv D_diff := by
    ext y; apply (diffTensorCoordEquiv A r E).injective; ext i
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.pi_apply, LinearMap.proj_apply]

/-- Formula for the differential logarithmic connection associated to `conn`. -/
@[simp, grind =] theorem equivDifferentialConnection_apply (conn : LogConnection A r E) (y : E) :
    (equivDifferentialConnection A r E conn).1 y =
      ∑ i : Fin r, conn.coordOp i y ⊗ₜ LogKaehlerDifferential.coordinateBasis A r i :=
  diffTensorCoordEquiv_symm_apply A r E fun i ↦ conn.coordOp i y

/-- Formula for the `i`-th coordinate operator recovered from a differential logarithmic
connection `D_diff`. -/
@[simp, grind =] theorem equivDifferentialConnection_symm_coordOp
    (D_diff : { D_diff : E →ₗ[A] E ⊗[AddMonoidAlgebra A (Fin r → ℕ)]
          LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
            (AddMonoidAlgebra.of A (Fin r → ℕ))
            (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) //
      ∀ (b : AddMonoidAlgebra A (Fin r → ℕ)) (y : E), D_diff (b • y) = b • D_diff y +
          y ⊗ₜ LogKaehlerDifferential.D A (AddMonoidAlgebra A (Fin r → ℕ))
            (AddMonoidAlgebra.of A (Fin r → ℕ))
            (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) b })
    (i : Fin r) (y : E) : ((equivDifferentialConnection A r E).symm D_diff).coordOp i y =
      diffTensorCoordEquiv A r E (D_diff.1 y) i := by rfl
end DifferentialEquiv
section Predicates
variable {A : Type*} [CommRing A] {r : ℕ} {E : Type*} [AddCommGroup E] [Module A E]
  [Module (AddMonoidAlgebra A (Fin r → ℕ)) E]
/-- Integrability (flatness) of a logarithmic connection: `[∇_i, ∇_j] = 0` for all `i, j`. -/
def IsIntegrable (conn : LogConnection A r E) : Prop :=
  ∀ i j : Fin r, Commute (conn.coordOp i) (conn.coordOp j)

/-- Unfolding equivalence for `LogConnection.IsIntegrable`. -/
@[grind =] theorem isIntegrable_iff (conn : LogConnection A r E) :
    conn.IsIntegrable ↔ ∀ i j : Fin r, Commute (conn.coordOp i) (conn.coordOp j) := by rfl

/-- Quasi-nilpotence of a logarithmic connection: for every `y : E` and `i : Fin r`, some falling
factorial `(∇_i)_N` annihilates `y`. -/
def IsQuasiNilpotent (conn : LogConnection A r E) : Prop :=
  ∀ (y : E) (i : Fin r), ∃ N : ℕ, (conn.coordOp i).descPochhammerEndo N y = 0

/-- Unfolding equivalence for `LogConnection.IsQuasiNilpotent`. -/
@[grind =] theorem isQuasiNilpotent_iff (conn : LogConnection A r E) : conn.IsQuasiNilpotent ↔
      ∀ (y : E) (i : Fin r), ∃ N : ℕ, (conn.coordOp i).descPochhammerEndo N y = 0 := by rfl
end Predicates
end LogConnection
end AddMonoidAlgebra
end
end
