module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import PaperLib.RingTheory.DividedPowerAlgebra.MacaulayDuality
public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import TauCeti.LinearAlgebra.Projectivization.Veronese

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.DividedPowerAlgebra.Augmentation
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.GradedAlgebra.Quotient
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Characteristic-Zero Divided-Power Apolarity, Macaulay's Bijection, Cactus Rank, and Border Rank

This module develops the characteristic-zero isomorphism between multivariate polynomials and the
divided-power algebra, Macaulay's bijection for Artinian Gorenstein quotients, apolar ideals and
saturated zero-dimensional ideals, cactus rank, and Veronese border rank:

1. **Characteristic-zero divided-power / polynomial bridge**: `MvPolynomial.toDividedPower`,
   `MvPolynomial.ofDividedPower`, and `MvPolynomial.toDividedPowerEquiv` using factorial
   scaling `multiFactorial`, intertwining `diffOp` with `DividedPowerAlgebra.mvContract` and
   `fischerBilin` with `DividedPowerAlgebra.homogeneousContractPairing`, identifying
   `apolarAnnihilator F` with `DividedPowerAlgebra.formAnnihilator`, deducing Artinian
   Gorenstein properties for `MvPolynomial σ K ⧸ apolarAnnihilator F`, and proving
   `MvPolynomial.macaulayApolarBijection`.
2. **Apolar ideals, zero-dimensional saturated schemes, cactus rank, and border rank**:
   `MvPolynomial.IsApolarIdeal` and `MvPolynomial.isApolarIdeal_iff_degree_le`, saturation and
   stabilized Hilbert function `hilbertFun = Γ.card` for `projPointsIdeal Γ`,
   `MvPolynomial.IsZeroDimSatIdeal`, `MvPolynomial.cactusRank` with `cactusRank_le_waringRank`,
   and `MvPolynomial.secantBorderRank` via `Projectivization.secantVariety` and
   `Projectivization.veronese` with `secantBorderRank_le_waringRank`, subadditivity, and
   witnesses.

## Main declarations

- `MvPolynomial.multiFactorial_eq_prod_support`, `MvPolynomial.multiFactorial_eq_fintype_prod`,
  `MvPolynomial.multiFactorial_cast_ne_zero`
- `MvPolynomial.toDividedPower`, `MvPolynomial.ofDividedPower`,
  `MvPolynomial.toDividedPowerEquiv`, `MvPolynomial.toDividedPower_diffOp`,
  `MvPolynomial.apolarAnnihilator_eq_formAnnihilator`,
  `MvPolynomial.isGorensteinArtin_quotient_apolarAnnihilator`,
  `MvPolynomial.IsGorensteinIdealOfSocleDegree`, `MvPolynomial.macaulayApolarBijection`
- `MvPolynomial.IsApolarIdeal`, `MvPolynomial.isApolarIdeal_iff_degree_le`,
  `MvPolynomial.isSaturated_projPointsIdeal`,
  `MvPolynomial.exists_hilbertFun_eq_card_projPointsIdeal`
- `MvPolynomial.IsZeroDimSatIdeal`, `MvPolynomial.cactusRank`,
  `MvPolynomial.cactusRank_le_waringRank`
- `MvPolynomial.veroneseScaledCoeffs`, `MvPolynomial.secantBorderRank`,
  `MvPolynomial.secantBorderRank_le_waringRank`,
  `MvPolynomial.secantBorderRank_X_zero_mul_X_one_rat`
-/

public section

namespace MvPolynomial
/-! ### 1. Multi-Index Factorial Helpers -/

section MultiFactorialLemmas

variable {σ : Type*}

/-- `multiFactorial α` equals `∏ i ∈ α.support, (α i).factorial`. -/
theorem multiFactorial_eq_prod_support (α : σ →₀ ℕ) :
    multiFactorial α = ∏ i ∈ α.support, (α i).factorial := by rfl

/-- Over a finite index type `σ`, `multiFactorial α = ∏ i : σ, (α i).factorial`. -/
theorem multiFactorial_eq_fintype_prod [Fintype σ] (α : σ →₀ ℕ) :
    multiFactorial α = ∏ i : σ, (α i).factorial := by
  rw [multiFactorial_def,
    Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ Nat.factorial_zero)]

/-- Over any characteristic-zero semiring, `(multiFactorial α : K) ≠ 0`. -/
theorem multiFactorial_cast_ne_zero (K : Type*) [Semiring K] [CharZero K] (α : σ →₀ ℕ) :
    (multiFactorial α : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)

end MultiFactorialLemmas

/-! ### 2. Characteristic-Zero Divided-Power / Polynomial Bridge -/

private lemma sum_dpScaled_eq_of_subset {σ K : Type*} [CommRing K]
    (b : Module.Basis σ K (σ → K)) {s : Finset (σ →₀ ℕ)} (F : MvPolynomial σ K)
    (hs : F.support ⊆ s) :
    (∑ α ∈ F.support, (F.coeff α * (multiFactorial α : K)) •
        DividedPowerAlgebra.dpMonomial (R := K) b α) =
      ∑ α ∈ s, (F.coeff α * (multiFactorial α : K)) •
        DividedPowerAlgebra.dpMonomial (R := K) b α :=
  Finset.sum_subset hs fun α _ hα ↦ by
    rw [notMem_support_iff.mp hα, zero_mul, zero_smul]
section DividedPowerDefs

variable {σ K : Type*} [Field K] [Fintype σ]

variable (σ K) in
/-- Characteristic-zero `K`-linear map `MvPolynomial σ K →ₗ[K] DividedPowerAlgebra K (σ → K)`
sending `X^α` to `α! • dpMonomial (Pi.basisFun K σ) α`. -/
noncomputable def toDividedPower :
    MvPolynomial σ K →ₗ[K] DividedPowerAlgebra K (σ → K) where
  toFun F := ∑ α ∈ F.support, (F.coeff α * (multiFactorial α : K)) •
    DividedPowerAlgebra.dpMonomial (R := K) (Pi.basisFun K σ) α
  map_add' F G := by
    classical
    rw [sum_dpScaled_eq_of_subset (Pi.basisFun K σ) (F + G) support_add,
      sum_dpScaled_eq_of_subset (Pi.basisFun K σ) F Finset.subset_union_left,
      sum_dpScaled_eq_of_subset (Pi.basisFun K σ) G Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, add_smul]
  map_smul' c F := by
    classical
    rw [sum_dpScaled_eq_of_subset (Pi.basisFun K σ) (c • F) support_smul, Finset.smul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [coeff_smul, smul_eq_mul, mul_assoc, smul_smul]

/-- Definitional expansion of `toDividedPower` over `F.support`. -/
theorem toDividedPower_def (F : MvPolynomial σ K) :
    toDividedPower σ K F = ∑ α ∈ F.support, (F.coeff α * (multiFactorial α : K)) •
      DividedPowerAlgebra.dpMonomial (R := K) (Pi.basisFun K σ) α := by rfl

/-- Evaluation of `toDividedPower` on a monomial `monomial α c`. -/
@[simp, grind =]
theorem toDividedPower_monomial (α : σ →₀ ℕ) (c : K) :
    toDividedPower σ K (monomial α c) =
      (c * (multiFactorial α : K)) •
        DividedPowerAlgebra.dpMonomial (R := K) (Pi.basisFun K σ) α := by
  classical
  rw [toDividedPower_def,
    sum_dpScaled_eq_of_subset (Pi.basisFun K σ) (monomial α c) support_monomial_subset,
    Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

/-- Evaluation of `toDividedPower` on a constant `C c`. -/
@[simp, grind =]
theorem toDividedPower_C (c : K) :
    toDividedPower σ K (C c) = algebraMap K (DividedPowerAlgebra K (σ → K)) c := by
  rw [← monomial_zero', toDividedPower_monomial, multiFactorial_zero, Nat.cast_one, mul_one,
    DividedPowerAlgebra.dpMonomial_zero, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `toDividedPower` on `1`. -/
@[simp, grind =]
theorem toDividedPower_one : toDividedPower σ K (1 : MvPolynomial σ K) = 1 := by
  simpa using toDividedPower_C (σ := σ) (1 : K)

/-- Evaluation of `toDividedPower` on a variable `X i`. -/
@[simp, grind =]
theorem toDividedPower_X (i : σ) :
    toDividedPower σ K (X i) = DividedPowerAlgebra.embed K (σ → K) (Pi.basisFun K σ i) := by
  rw [X, toDividedPower_monomial, multiFactorial_single, Nat.factorial_one, Nat.cast_one,
    mul_one, one_smul, DividedPowerAlgebra.dpMonomial_single]
  rfl

variable (σ K) in
/-- Inverse characteristic-zero `K`-linear map
`DividedPowerAlgebra K (σ → K) →ₗ[K] MvPolynomial σ K`
sending `dpMonomial (Pi.basisFun K σ) α` to `(1 / (multiFactorial α : K)) • X^α`. -/
noncomputable def ofDividedPower : DividedPowerAlgebra K (σ → K) →ₗ[K] MvPolynomial σ K :=
  (DividedPowerAlgebra.basis (Pi.basisFun K σ)).constr K
    fun α ↦ monomial α (1 / (multiFactorial α : K))

/-- Definitional formula for `ofDividedPower`. -/
theorem ofDividedPower_def :
    ofDividedPower σ K = (DividedPowerAlgebra.basis (Pi.basisFun K σ)).constr K
      fun α ↦ monomial α (1 / (multiFactorial α : K)) := by rfl

/-- Evaluation of `ofDividedPower` on a divided-power monomial `dpMonomial`. -/
@[simp, grind =]
theorem ofDividedPower_dpMonomial (α : σ →₀ ℕ) :
    ofDividedPower σ K (DividedPowerAlgebra.dpMonomial (R := K) (Pi.basisFun K σ) α) =
      monomial α (1 / (multiFactorial α : K)) := by
  rw [ofDividedPower_def, ← DividedPowerAlgebra.basis_apply (Pi.basisFun K σ) α,
    Module.Basis.constr_basis]

end DividedPowerDefs

section DividedPowerCharZero

variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ]

/-- `ofDividedPower` is a left inverse to `toDividedPower`. -/
@[simp]
theorem ofDividedPower_toDividedPower (F : MvPolynomial σ K) :
    ofDividedPower σ K (toDividedPower σ K F) = F := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial α c =>
    rw [toDividedPower_monomial, map_smul, ofDividedPower_dpMonomial, smul_monomial, smul_eq_mul,
      one_div, mul_assoc, mul_inv_cancel₀ (multiFactorial_cast_ne_zero K α), mul_one]

/-- `toDividedPower` is a left inverse to `ofDividedPower`. -/
@[simp]
theorem toDividedPower_ofDividedPower (Φ : DividedPowerAlgebra K (σ → K)) :
    toDividedPower σ K (ofDividedPower σ K Φ) = Φ := by
  refine LinearMap.congr_fun ((DividedPowerAlgebra.basis (Pi.basisFun K σ)).ext
    (f₁ := (toDividedPower σ K).comp (ofDividedPower σ K)) (f₂ := LinearMap.id) fun α ↦ ?_) Φ
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DividedPowerAlgebra.basis_apply,
    ofDividedPower_dpMonomial, toDividedPower_monomial, one_div,
    inv_mul_cancel₀ (multiFactorial_cast_ne_zero K α), one_smul]

variable (σ K) in
/-- Characteristic-zero `K`-linear equivalence
`MvPolynomial σ K ≃ₗ[K] DividedPowerAlgebra K (σ → K)`
intertwining differentiation and Macaulay contraction. -/
noncomputable def toDividedPowerEquiv : MvPolynomial σ K ≃ₗ[K] DividedPowerAlgebra K (σ → K) :=
  LinearEquiv.ofLinearMap (toDividedPower σ K) (ofDividedPower σ K)
    (LinearMap.ext toDividedPower_ofDividedPower)
    (LinearMap.ext ofDividedPower_toDividedPower)

/-- Definitional underlying linear map of `toDividedPowerEquiv`. -/
theorem toDividedPowerEquiv_def :
    (toDividedPowerEquiv σ K).toLinearMap = toDividedPower σ K := by rfl

/-- Forward application of `toDividedPowerEquiv`. -/
@[simp, grind =]
theorem toDividedPowerEquiv_apply (F : MvPolynomial σ K) :
    toDividedPowerEquiv σ K F = toDividedPower σ K F := by rfl

/-- Inverse application of `toDividedPowerEquiv`. -/
@[simp, grind =]
theorem toDividedPowerEquiv_symm_apply (Φ : DividedPowerAlgebra K (σ → K)) :
    (toDividedPowerEquiv σ K).symm Φ = ofDividedPower σ K Φ := by rfl

/-- `toDividedPower` preserves and reflects degree-`d` homogeneity. -/
theorem toDividedPower_mem_homogeneousSubmodule_iff {F : MvPolynomial σ K} {d : ℕ} :
    toDividedPower σ K F ∈ DividedPowerAlgebra.homogeneousSubmodule (R := K) (M := σ → K) d ↔
      F ∈ homogeneousSubmodule σ K d := by
  constructor
  · intro hΦ
    rw [← ofDividedPower_toDividedPower F]
    let B := DividedPowerAlgebra.homogeneousBasis (R := K) (Pi.basisFun K σ) d
    have hc : (B.repr ⟨toDividedPower σ K F, hΦ⟩).sum (fun α c ↦ c • B α) =
        ⟨toDividedPower σ K F, hΦ⟩ := by
      simpa [Finsupp.linearCombination_apply] using
        B.linearCombination_repr ⟨toDividedPower σ K F, hΦ⟩
    have hval := congrArg (fun x : DividedPowerAlgebra.homogeneousSubmodule (R := K)
        (M := σ → K) d ↦ ofDividedPower σ K x.1) hc
    simp only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul,
      DividedPowerAlgebra.coe_homogeneousBasis_apply, ofDividedPower_dpMonomial, B] at hval
    rw [← hval, mem_homogeneousSubmodule]
    refine IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
    rw [smul_monomial]
    exact isHomogeneous_monomial _ α.2
  · intro hF
    rw [toDividedPower_def]
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_
    have hdeg : α.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact (mem_homogeneousSubmodule d F).mp hF (mem_support_iff.mp hα)
    exact hdeg ▸ DividedPowerAlgebra.dpMonomial_mem_homogeneousSubmodule (Pi.basisFun K σ) α

/-- `toDividedPower` intertwines `pderiv i` with `DividedPowerAlgebra.contractDeriv`. -/
theorem toDividedPower_pderiv (i : σ) (F : MvPolynomial σ K) :
    toDividedPower σ K (pderiv i F) =
      DividedPowerAlgebra.contractDeriv ((Pi.basisFun K σ).coord i) (toDividedPower σ K F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial β c =>
    rw [pderiv_monomial, toDividedPower_monomial, toDividedPower_monomial, Derivation.map_smul,
      DividedPowerAlgebra.contractDeriv_coord_dpMonomial]
    by_cases hβ : 0 < β i
    · have hβ_eq : (β - Finsupp.single i 1) + Finsupp.single i 1 = β := by
        ext j; by_cases hji : j = i
        · subst hji; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hji]
      have hfac : multiFactorial β = β i * multiFactorial (β - Finsupp.single i 1) := by
        conv_lhs => rw [← hβ_eq, multiFactorial_add_single]
        congr 1; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      simp only [hβ, ↓reduceIte, hfac, Nat.cast_mul]
      congr 1; ring
    · have hβ0 : β i = 0 := Nat.eq_zero_of_not_pos hβ
      simp [hβ0]

/-- `toDividedPower` intertwines `diffOp g` with `DividedPowerAlgebra.mvContract`. -/
theorem toDividedPower_diffOp (g F : MvPolynomial σ K) :
    toDividedPower σ K (diffOp g F) =
      DividedPowerAlgebra.mvContract (Pi.basisFun K σ).coord g (toDividedPower σ K F) := by
  induction g using MvPolynomial.induction_on generalizing F with
  | C r =>
    rw [diffOp_C, LinearMap.smul_apply, one_apply_eq_self, map_smul,
      DividedPowerAlgebra.mvContract_C]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe, hp,
      toDividedPower_pderiv, DividedPowerAlgebra.mvContract_mul, DividedPowerAlgebra.mvContract_X]

/-- `ofDividedPower` intertwines `DividedPowerAlgebra.mvContract` with `diffOp`. -/
theorem ofDividedPower_mvContract (g : MvPolynomial σ K) (Φ : DividedPowerAlgebra K (σ → K)) :
    ofDividedPower σ K (DividedPowerAlgebra.mvContract (Pi.basisFun K σ).coord g Φ) =
      diffOp g (ofDividedPower σ K Φ) := by
  apply (toDividedPowerEquiv σ K).injective
  simp only [toDividedPowerEquiv_apply, toDividedPower_ofDividedPower, toDividedPower_diffOp]

omit [CharZero K] in
/-- `DividedPowerAlgebra.augmentation` after `toDividedPower` extracts `constantCoeff`. -/
@[simp]
theorem augmentation_toDividedPower (F : MvPolynomial σ K) :
    DividedPowerAlgebra.augmentation K (σ → K) (toDividedPower σ K F) = constantCoeff F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial α c =>
    rw [toDividedPower_monomial, map_smul, smul_eq_mul]
    by_cases hα : α = 0
    · subst hα; simp
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
      have hαi : α i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have haug : DividedPowerAlgebra.augmentation K (σ → K)
          (DividedPowerAlgebra.dpMonomial (R := K) (Pi.basisFun K σ) α) = 0 := by
        rw [DividedPowerAlgebra.dpMonomial_def, Finsupp.prod, map_prod]
        exact Finset.prod_eq_zero hi (DividedPowerAlgebra.augmentation_dp_of_ne_zero hαi _)
      simp [haug, constantCoeff_monomial, hα]

/-- `homogeneousContractPairing` under `toDividedPower` equals `fischerBilin`. -/
theorem homogeneousContractPairing_toDividedPower {d : ℕ} (g F : MvPolynomial σ K)
    (hg : g ∈ homogeneousSubmodule σ K d) (hF : F ∈ homogeneousSubmodule σ K d) :
    DividedPowerAlgebra.homogeneousContractPairing (Pi.basisFun K σ) d ⟨g, hg⟩
        ⟨toDividedPower σ K F, toDividedPower_mem_homogeneousSubmodule_iff.mpr hF⟩ =
      fischerBilin σ K g F := by
  rw [DividedPowerAlgebra.homogeneousContractPairing_apply, ← toDividedPower_diffOp,
    augmentation_toDividedPower, constantCoeff_diffOp_eq_fischerBilin]

/-- `toDividedPower` maps `linearForm v ^ d` to `d! • dp K d v`. -/
theorem toDividedPower_linearForm_pow (v : σ → K) (d : ℕ) :
    toDividedPower σ K (linearForm v ^ d) =
      (d.factorial : K) • DividedPowerAlgebra.dp K d v := by
  have hL : toDividedPower σ K (linearForm v ^ d) ∈
      DividedPowerAlgebra.homogeneousSubmodule (R := K) (M := σ → K) d :=
    toDividedPower_mem_homogeneousSubmodule_iff.mpr (by
      simpa only [mem_homogeneousSubmodule, one_mul] using (isHomogeneous_linearForm v).pow d)
  have hR : (d.factorial : K) • DividedPowerAlgebra.dp K d v ∈
      DividedPowerAlgebra.homogeneousSubmodule (R := K) (M := σ → K) d :=
    Submodule.smul_mem _ _ (DividedPowerAlgebra.dp_mem_homogeneousSubmodule d v)
  refine eq_of_sub_eq_zero (DividedPowerAlgebra.eq_zero_of_forall_homogeneousContractPairing_eq_zero
    (Pi.basisFun K σ) (Submodule.sub_mem _ hL hR) fun g hg ↦ ?_)
  rw [map_sub, map_sub, sub_eq_zero, ← toDividedPower_diffOp, augmentation_toDividedPower,
    constantCoeff_diffOp_eq_fischerBilin,
    fischerBilin_linearForm_pow v ((mem_homogeneousSubmodule d g).mp hg),
    map_smul, map_smul, DividedPowerAlgebra.mvContract_dp_of_isHomogeneous _ hg le_rfl v,
    map_smul, Nat.sub_self d, DividedPowerAlgebra.dp_zero, map_one]
  simp only [smul_eq_mul, mul_one]; congr 2

end DividedPowerCharZero

/-! ### 3. Apolar Annihilator Gorenstein Duality and Macaulay's Bijection -/

section MacaulayBijection

variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ]

/-- In characteristic zero, `apolarAnnihilator F` coincides with
`DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F)`. -/
theorem apolarAnnihilator_eq_formAnnihilator (F : MvPolynomial σ K) :
    apolarAnnihilator F =
      DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F) := by
  ext g
  simp only [mem_apolarAnnihilator_iff, DividedPowerAlgebra.mem_formAnnihilator_iff,
    ← toDividedPower_diffOp]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (toDividedPowerEquiv σ K).injective (by simpa using h)⟩

end MacaulayBijection

section MacaulayBijectionFinite

variable {σ K : Type*} [Field K] [CharZero K] [Finite σ]

/-- For homogeneous `F`, `MvPolynomial σ K ⧸ apolarAnnihilator F` is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_apolarAnnihilator {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) : FiniteDimensional K (MvPolynomial σ K ⧸ apolarAnnihilator F) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [apolarAnnihilator_eq_formAnnihilator]
  exact DividedPowerAlgebra.finiteDimensional_quotient_formAnnihilator (Pi.basisFun K σ)
    (toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF))

/-- For homogeneous `F`, `MvPolynomial σ K ⧸ apolarAnnihilator F` is an Artinian ring. -/
theorem isArtinianRing_quotient_apolarAnnihilator {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) : IsArtinianRing (MvPolynomial σ K ⧸ apolarAnnihilator F) :=
  have := finiteDimensional_quotient_apolarAnnihilator hF
  IsArtinianRing.of_finite K (MvPolynomial σ K ⧸ apolarAnnihilator F)

/-- For nonzero homogeneous `F`, `MvPolynomial σ K ⧸ apolarAnnihilator F` is a local ring. -/
theorem isLocalRing_quotient_apolarAnnihilator {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsLocalRing (MvPolynomial σ K ⧸ apolarAnnihilator F) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [apolarAnnihilator_eq_formAnnihilator]
  exact DividedPowerAlgebra.isLocalRing_quotient_formAnnihilator (Pi.basisFun K σ)
    (toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF))
    (mt (toDividedPowerEquiv σ K).map_eq_zero_iff.mp hF0)

/-- For nonzero homogeneous `F`, `MvPolynomial σ K ⧸ apolarAnnihilator F` is Gorenstein Artinian. -/
theorem isGorensteinArtin_quotient_apolarAnnihilator {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    @IsLocalRing.IsGorensteinArtin (MvPolynomial σ K ⧸ apolarAnnihilator F) _
      (isLocalRing_quotient_apolarAnnihilator hF hF0) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have heq := apolarAnnihilator_eq_formAnnihilator (σ := σ) (K := K) F
  let hFdp :=
    toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF)
  let hFdp0 : toDividedPower σ K F ≠ 0 := mt (toDividedPowerEquiv σ K).map_eq_zero_iff.mp hF0
  let e : (MvPolynomial σ K ⧸ apolarAnnihilator F) ≃+*
      (MvPolynomial σ K ⧸
        DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F)) :=
    Ideal.quotEquivOfEq heq
  have : IsLocalRing (MvPolynomial σ K ⧸ apolarAnnihilator F) :=
    isLocalRing_quotient_apolarAnnihilator hF hF0
  have : IsLocalRing (MvPolynomial σ K ⧸
      DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F)) :=
    DividedPowerAlgebra.isLocalRing_quotient_formAnnihilator (Pi.basisFun K σ) hFdp hFdp0
  exact (e.isGorensteinArtin_iff).mpr
    (DividedPowerAlgebra.isGorensteinArtin_quotient_formAnnihilator (Pi.basisFun K σ) hFdp hFdp0)

/-- Top-degree piece of `MvPolynomial σ K ⧸ apolarAnnihilator F` has dimension `1`. -/
theorem finrank_quotientPiece_apolarAnnihilator_top {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
      (homogeneousSubmodule σ K) (apolarAnnihilator F) d) = 1 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [apolarAnnihilator_eq_formAnnihilator]
  exact DividedPowerAlgebra.finrank_quotientPiece_formAnnihilator_top (Pi.basisFun K σ)
    (toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF))
    (mt (toDividedPowerEquiv σ K).map_eq_zero_iff.mp hF0)

/-- Poincaré duality symmetry for the Hilbert function of
`MvPolynomial σ K ⧸ apolarAnnihilator F`. -/
theorem finrank_quotientPiece_apolarAnnihilator_symm {F : MvPolynomial σ K} {d t : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (htd : t ≤ d) :
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
        (homogeneousSubmodule σ K) (apolarAnnihilator F) t) =
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
        (homogeneousSubmodule σ K) (apolarAnnihilator F) (d - t)) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [apolarAnnihilator_eq_formAnnihilator]
  exact DividedPowerAlgebra.finrank_quotientPiece_formAnnihilator_symm (Pi.basisFun K σ)
    (toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF))
    (mt (toDividedPowerEquiv σ K).map_eq_zero_iff.mp hF0) htd

/-- The socle of `MvPolynomial σ K ⧸ apolarAnnihilator F` equals its degree-`d` homogeneous
piece. -/
theorem socle_quotient_apolarAnnihilator {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    ((@IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ apolarAnnihilator F) _
          (isLocalRing_quotient_apolarAnnihilator hF hF0)).socle
        (MvPolynomial σ K ⧸ apolarAnnihilator F)).restrictScalars K =
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (apolarAnnihilator F) d := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have heq := apolarAnnihilator_eq_formAnnihilator (σ := σ) (K := K) F
  let hFdp :=
    toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF)
  let hFdp0 : toDividedPower σ K F ≠ 0 := mt (toDividedPowerEquiv σ K).map_eq_zero_iff.mp hF0
  have hsoc := DividedPowerAlgebra.socle_quotient_formAnnihilator (Pi.basisFun K σ) hFdp hFdp0
  let e : (MvPolynomial σ K ⧸ apolarAnnihilator F) ≃ₐ[K]
      (MvPolynomial σ K ⧸
        DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F)) :=
    { Ideal.quotEquivOfEq heq with commutes' := fun _ ↦ rfl }
  have : IsLocalRing (MvPolynomial σ K ⧸ apolarAnnihilator F) :=
    isLocalRing_quotient_apolarAnnihilator hF hF0
  have : IsLocalRing (MvPolynomial σ K ⧸
      DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F)) :=
    DividedPowerAlgebra.isLocalRing_quotient_formAnnihilator (Pi.basisFun K σ) hFdp hFdp0
  have hsoc_map :
      ((IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ apolarAnnihilator F)).socle
        (MvPolynomial σ K ⧸ apolarAnnihilator F)).restrictScalars K =
      (((IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸
          DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ) (toDividedPower σ K F))).socle
        (MvPolynomial σ K ⧸ DividedPowerAlgebra.formAnnihilator (Pi.basisFun K σ)
          (toDividedPower σ K F))).restrictScalars K).comap e.toLinearMap := by
    ext x
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, AlgEquiv.toLinearMap_apply,
      Ideal.mem_socle_iff, smul_eq_mul]
    refine ⟨fun hx b hb ↦ ?_, fun hx a ha ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective b
      simpa [← map_mul] using congrArg e (hx a (e.toRingEquiv.mem_maximalIdeal_iff.mp hb))
    · exact e.injective
        (by simpa [map_mul] using hx (e a) (e.toRingEquiv.mem_maximalIdeal_iff.mpr ha))
  rw [hsoc_map, hsoc]; ext x
  simp only [Submodule.mem_comap, AlgEquiv.toLinearMap_apply,
    TauCeti.GradedAlgebra.mem_quotientPiece_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, e.injective (by simpa [e] using hyx)⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by simp [e, ← hyx]⟩⟩

/-- The `K`-dimension of the socle of `MvPolynomial σ K ⧸ apolarAnnihilator F` is `1`. -/
theorem finrank_socle_quotient_apolarAnnihilator_eq_one {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    Module.finrank K (((@IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ apolarAnnihilator F) _
          (isLocalRing_quotient_apolarAnnihilator hF hF0)).socle
        (MvPolynomial σ K ⧸ apolarAnnihilator F)).restrictScalars K) = 1 := by
  rw [socle_quotient_apolarAnnihilator hF hF0, finrank_quotientPiece_apolarAnnihilator_top hF hF0]

end MacaulayBijectionFinite

section GorensteinIdealSocle

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- A homogeneous ideal `I` defines an Artinian Gorenstein quotient with socle in degree `d` when
its top nonzero graded piece sits in degree `d` and the quotient is Gorenstein Artinian. -/
@[expose] def IsGorensteinIdealOfSocleDegree (σ K : Type*) [Field K] (d : ℕ)
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  I.IsHomogeneous (homogeneousSubmodule σ K) ∧
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I d ≠ ⊥ ∧
    (∀ t, d < t → TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I t = ⊥) ∧
    ∃ hLoc : IsLocalRing (MvPolynomial σ K ⧸ I),
      @IsLocalRing.IsGorensteinArtin (MvPolynomial σ K ⧸ I) _ hLoc

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Definitional characterization of `IsGorensteinIdealOfSocleDegree`. -/
theorem isGorensteinIdealOfSocleDegree_def (σ K : Type*) [Field K] (d : ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    IsGorensteinIdealOfSocleDegree σ K d I ↔
      I.IsHomogeneous (homogeneousSubmodule σ K) ∧
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I d ≠ ⊥ ∧
        (∀ t, d < t → TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I t = ⊥) ∧
        ∃ hLoc : IsLocalRing (MvPolynomial σ K ⧸ I),
          @IsLocalRing.IsGorensteinArtin (MvPolynomial σ K ⧸ I) _ hLoc := by rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Unfolding lemma for `IsGorensteinIdealOfSocleDegree`. -/
@[simp, grind =]
theorem isGorensteinIdealOfSocleDegree_iff {σ K : Type*} [Field K] {d : ℕ}
    {I : Ideal (MvPolynomial σ K)} :
    IsGorensteinIdealOfSocleDegree σ K d I ↔
      I.IsHomogeneous (homogeneousSubmodule σ K) ∧
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I d ≠ ⊥ ∧
        (∀ t, d < t → TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I t = ⊥) ∧
        ∃ hLoc : IsLocalRing (MvPolynomial σ K ⧸ I),
          @IsLocalRing.IsGorensteinArtin (MvPolynomial σ K ⧸ I) _ hLoc := by rfl

end GorensteinIdealSocle

section MacaulayBijectionFinite2

variable {σ K : Type*} [Field K] [CharZero K] [Finite σ]

omit [CharZero K] [Finite σ] in
private lemma eq_zero_of_degree_eq_zero_abc {α : σ →₀ ℕ} (hα : α.degree = 0) : α = 0 := by
  classical
  by_contra h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h
  have hle : α i ≤ α.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  omega

omit [CharZero K] [Finite σ] in
private lemma quotient_zero_piece_subset_bot_abc (I : Ideal (MvPolynomial σ K)) :
    ∀ x ∈ TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I 0,
      x ∈ (⊥ : Subalgebra K (MvPolynomial σ K ⧸ I)) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hfC : f = C (f.coeff 0) := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.sum_eq_single 0 (fun α hα hne ↦ absurd (eq_zero_of_degree_eq_zero_abc
      (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hα))) hne)
      (fun hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, map_zero]), C_apply]
  rw [hfC, ← algebraMap_eq]
  exact Algebra.mem_bot.mpr ⟨f.coeff 0, rfl⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
omit [CharZero K] [Finite σ] in
private lemma finrank_socle_eq_one_of_isGorensteinIdeal {d : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsGorensteinIdealOfSocleDegree σ K d I) :
    Module.finrank K (((@IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ I) _
        (@DividedPowerAlgebra.isLocalRing_quotient_of_bounded σ K _ I hI.1 d hI.2.2.1
          (DividedPowerAlgebra.nontrivial_of_quotientPiece_ne_bot hI.2.1))).socle
        (MvPolynomial σ K ⧸ I)).restrictScalars K) = 1 := by
  rcases hI with ⟨hI_hom, hne, hbound, hLoc, hGor⟩
  have hnt := DividedPowerAlgebra.nontrivial_of_quotientPiece_ne_bot hne
  have hLoc' : IsLocalRing (MvPolynomial σ K ⧸ I) :=
    DividedPowerAlgebra.isLocalRing_quotient_of_bounded hI_hom hbound
  have hGor' : @IsLocalRing.IsGorensteinArtin (MvPolynomial σ K ⧸ I) _ hLoc' := by
    rwa [Subsingleton.elim hLoc' hLoc]
  let _ : IsLocalRing (MvPolynomial σ K ⧸ I) := hLoc'
  let Q := MvPolynomial σ K ⧸ I
  let S := (IsLocalRing.maximalIdeal Q).socle Q
  have hsimple : IsSimpleModule Q S :=
    (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle Q).mp hGor'
  have hS_nt : Nontrivial S := IsSimpleModule.nontrivial Q S
  obtain ⟨⟨x, hx_soc⟩, hx0⟩ := exists_ne (0 : S)
  have hx_val0 : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  rw [finrank_eq_one_iff']
  refine ⟨⟨x, hx_soc⟩, fun h ↦ hx0 (Subtype.ext (congrArg Subtype.val h)), fun ⟨y, hy_soc⟩ ↦ ?_⟩
  have hspan : Submodule.span Q ({⟨x, hx_soc⟩} : Set S) = ⊤ :=
    IsSimpleModule.span_singleton_eq_top Q
      (show (⟨x, hx_soc⟩ : S) ≠ 0 from fun h ↦ hx_val0 (congrArg Subtype.val h))
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top :
    (⟨y, hy_soc⟩ : S) ∈ Submodule.span Q ({⟨x, hx_soc⟩} : Set S))
  let J : HomogeneousIdeal (homogeneousSubmodule σ K) := ⟨I, hI_hom⟩
  let _ : GradedAlgebra J.quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ K) I hI_hom
  obtain ⟨c, hc⟩ := TauCeti.GradedAlgebra.exists_sub_algebraMap_mem_irrelevant
    J.quotientGrading (quotient_zero_piece_subset_bot_abc I) q
  have hmax : (HomogeneousIdeal.irrelevant J.quotientGrading).toIdeal =
      IsLocalRing.maximalIdeal Q :=
    IsLocalRing.eq_maximalIdeal (TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant _
      (quotient_zero_piece_subset_bot_abc I))
  have hkill : (q - algebraMap K Q c) • x = 0 := hx_soc _ (hmax ▸ hc)
  refine ⟨c, Subtype.ext ?_⟩
  have hqx := congrArg Subtype.val hq
  simp only [SetLike.val_smul, smul_eq_mul] at hqx ⊢
  rw [← hqx]
  have hdiff : q * x - algebraMap K Q c * x = 0 := by rw [← sub_mul]; exact hkill
  rw [sub_eq_zero] at hdiff; rw [Algebra.smul_def]; exact hdiff.symm

/-- Every nonzero degree-`d` form `F` satisfies
`IsGorensteinIdealOfSocleDegree σ K d (apolarAnnihilator F)`. -/
theorem isGorensteinIdealOfSocleDegree_apolarAnnihilator {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGorensteinIdealOfSocleDegree σ K d (apolarAnnihilator F) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨isHomogeneous_apolarAnnihilator hF, ?_, ?_,
    isLocalRing_quotient_apolarAnnihilator hF hF0,
    isGorensteinArtin_quotient_apolarAnnihilator hF hF0⟩
  · intro hbot
    have hfin := finrank_quotientPiece_apolarAnnihilator_top hF hF0
    rw [hbot, finrank_bot] at hfin; exact one_ne_zero hfin.symm
  · intro t hdt
    rw [apolarAnnihilator_eq_formAnnihilator]
    exact DividedPowerAlgebra.quotientPiece_formAnnihilator_eq_bot_of_lt (Pi.basisFun K σ)
      (toDividedPower_mem_homogeneousSubmodule_iff.mpr ((mem_homogeneousSubmodule d F).mpr hF)) hdt

/-- Characterization: `IsGorensteinIdealOfSocleDegree σ K d I` holds iff `I = apolarAnnihilator F`
for some nonzero degree-`d` homogeneous polynomial `F`. -/
theorem isGorensteinIdealOfSocleDegree_iff_exists_apolarAnnihilator {d : ℕ}
    {I : Ideal (MvPolynomial σ K)} :
    IsGorensteinIdealOfSocleDegree σ K d I ↔
      ∃ F : MvPolynomial σ K, F.IsHomogeneous d ∧ F ≠ 0 ∧ I = apolarAnnihilator F := by
  let _ : Fintype σ := Fintype.ofFinite σ
  constructor
  · intro hI
    obtain ⟨Φ, hΦ_hom, hΦ0, rfl⟩ :=
      DividedPowerAlgebra.exists_eq_formAnnihilator_of_finrank_socle_eq_one
        (Pi.basisFun K σ) hI.1 hI.2.1 hI.2.2.1 (finrank_socle_eq_one_of_isGorensteinIdeal hI)
    let F := ofDividedPower σ K Φ
    have hF_hom : F.IsHomogeneous d := by
      rw [← mem_homogeneousSubmodule, ← toDividedPower_mem_homogeneousSubmodule_iff,
        toDividedPower_ofDividedPower]; exact hΦ_hom
    have hF0 : F ≠ 0 := fun h0 ↦ hΦ0 (by
      have := congrArg (toDividedPower σ K) h0
      rwa [toDividedPower_ofDividedPower, map_zero] at this)
    refine ⟨F, hF_hom, hF0, ?_⟩
    rw [apolarAnnihilator_eq_formAnnihilator, toDividedPower_ofDividedPower]
  · rintro ⟨F, hF, hF0, rfl⟩
    exact isGorensteinIdealOfSocleDegree_apolarAnnihilator hF hF0

variable (σ K) in
/-- **Macaulay's bijection**: in characteristic zero, projective classes `[F]` of nonzero
degree-`d` homogeneous polynomials correspond bijectively to homogeneous ideals `I` whose
quotient is Artinian Gorenstein with socle in degree `d`, via `[F] ↦ apolarAnnihilator F`. -/
noncomputable def macaulayApolarBijection (d : ℕ) :
    Projectivization K (homogeneousSubmodule σ K d) ≃
      {I : Ideal (MvPolynomial σ K) // IsGorensteinIdealOfSocleDegree σ K d I} :=
  let toFun : Projectivization K (homogeneousSubmodule σ K d) →
      {I : Ideal (MvPolynomial σ K) // IsGorensteinIdealOfSocleDegree σ K d I} :=
    Projectivization.lift
      (fun F ↦ ⟨apolarAnnihilator F.1.1,
        isGorensteinIdealOfSocleDegree_apolarAnnihilator
          ((mem_homogeneousSubmodule d F.1.1).mp F.1.2) (fun h0 ↦ F.2 (Subtype.ext h0))⟩)
      (by
        rintro ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ c hc; apply Subtype.ext
        have hFeq : F₁.1 = c • F₂.1 := congrArg Subtype.val hc
        have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hFeq; exact h₁ (Subtype.ext hFeq)
        dsimp only; rw [hFeq]; exact apolarAnnihilator_smul hc0 F₂.1)
  Equiv.ofBijective toFun
    ⟨by
      let _ : Fintype σ := Fintype.ofFinite σ
      intro x y hxy
      induction x using Projectivization.ind with | h F₁ h₁ => ?_
      induction y using Projectivization.ind with | h F₂ h₂ => ?_
      have heq : apolarAnnihilator F₁.1 = apolarAnnihilator F₂.1 := congrArg Subtype.val hxy
      rw [apolarAnnihilator_eq_formAnnihilator, apolarAnnihilator_eq_formAnnihilator] at heq
      obtain ⟨c, hc⟩ := (DividedPowerAlgebra.formAnnihilator_eq_iff_exists_units_smul
        (Pi.basisFun K σ) (toDividedPower_mem_homogeneousSubmodule_iff.mpr F₁.2)
        (toDividedPower_mem_homogeneousSubmodule_iff.mpr F₂.2)).mp heq
      have hF : F₁ = (c : K) • F₂ := Subtype.ext (by
        have := congrArg (ofDividedPower σ K) hc; simpa [map_smul] using this)
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨c, hF.symm⟩,
     by
      rintro ⟨I, hI⟩
      obtain ⟨F, hF_hom, hF0, rfl⟩ :=
        isGorensteinIdealOfSocleDegree_iff_exists_apolarAnnihilator.mp hI
      exact ⟨Projectivization.mk K ⟨F, (mem_homogeneousSubmodule d F).mpr hF_hom⟩
        (fun h ↦ hF0 (congrArg Subtype.val h)), Subtype.ext rfl⟩⟩

/-- Definitional formula for `macaulayApolarBijection`. -/
theorem macaulayApolarBijection_def (d : ℕ)
    (F : homogeneousSubmodule σ K d) (hF : F ≠ 0) :
    (macaulayApolarBijection σ K d (Projectivization.mk K F hF) : Ideal (MvPolynomial σ K)) =
      apolarAnnihilator F.1 := by rfl

/-- Evaluation of `macaulayApolarBijection` on a projective class `[F]`. -/
@[simp, grind =]
theorem macaulayApolarBijection_apply (d : ℕ)
    (F : homogeneousSubmodule σ K d) (hF : F ≠ 0) :
    (macaulayApolarBijection σ K d (Projectivization.mk K F hF) : Ideal (MvPolynomial σ K)) =
      apolarAnnihilator F.1 := by rfl

end MacaulayBijectionFinite2

/-! ### 4. Apolar Ideals, Saturated Point Ideals, and Cactus Rank -/

section ApolarIdeals

variable {σ R : Type*} [CommRing R]

/-- An ideal `I` is *apolar* to `F` if `I ≤ apolarAnnihilator F`. -/
@[expose] def IsApolarIdeal (F : MvPolynomial σ R) (I : Ideal (MvPolynomial σ R)) : Prop :=
  I ≤ apolarAnnihilator F

/-- Definitional expansion of `IsApolarIdeal`. -/
theorem isApolarIdeal_def (F : MvPolynomial σ R) (I : Ideal (MvPolynomial σ R)) :
    IsApolarIdeal F I ↔ I ≤ apolarAnnihilator F := by rfl

/-- Unfolding characterization of `IsApolarIdeal`. -/
@[simp, grind =]
theorem isApolarIdeal_iff {F : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)} :
    IsApolarIdeal F I ↔ I ≤ apolarAnnihilator F := by rfl

/-- `⊥` is apolar to every polynomial. -/
theorem isApolarIdeal_bot (F : MvPolynomial σ R) : IsApolarIdeal F ⊥ := bot_le

/-- Every ideal is apolar to `0`. -/
theorem isApolarIdeal_zero (I : Ideal (MvPolynomial σ R)) :
    IsApolarIdeal (0 : MvPolynomial σ R) I := by
  simp [isApolarIdeal_iff]

/-- Apolarity is monotone in subideals. -/
theorem isApolarIdeal_of_le {F : MvPolynomial σ R} {I J : Ideal (MvPolynomial σ R)}
    (hIJ : I ≤ J) (hJ : IsApolarIdeal F J) : IsApolarIdeal F I :=
  hIJ.trans hJ

end ApolarIdeals

section ApolarDegreeCharacterizations

variable {σ K : Type*} [Field K]

/-- Scaling by a nonzero field element preserves apolar ideals. -/
theorem isApolarIdeal_smul {c : K} (hc : c ≠ 0) (F : MvPolynomial σ K)
    (I : Ideal (MvPolynomial σ K)) :
    IsApolarIdeal (c • F) I ↔ IsApolarIdeal F I := by
  simp [isApolarIdeal_iff, apolarAnnihilator_smul hc]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over a characteristic-zero field, a homogeneous ideal `I` is apolar to a degree-`d`
homogeneous polynomial `F` if and only if `I_d ≤ (F^⊥)_d`. -/
theorem isApolarIdeal_iff_degree_le [CharZero K] {F : MvPolynomial σ K} {d : ℕ}
    (hF : F ∈ homogeneousSubmodule σ K d) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    IsApolarIdeal F I ↔
      I.restrictScalars K ⊓ homogeneousSubmodule σ K d ≤
        (apolarAnnihilator F).restrictScalars K ⊓ homogeneousSubmodule σ K d := by
  have hFd : F.IsHomogeneous d := (mem_homogeneousSubmodule d F).mp hF
  constructor
  · intro h g ⟨hgI, hgd⟩
    exact ⟨h hgI, hgd⟩
  · intro hle f hfI
    rw [← sum_homogeneousComponent f, mem_apolarAnnihilator_iff, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha_mem := homogeneousComponent_mem (σ := σ) (R := K) a f
    have ha_hom : (homogeneousComponent a f).IsHomogeneous a :=
      homogeneousComponent_isHomogeneous a f
    have ha_I : homogeneousComponent a f ∈ I := homogeneousComponent_mem_of_mem hI hfI a
    rcases lt_trichotomy a d with had | rfl | hda
    · refine eq_zero_of_forall_fischerBilin_eq_zero
        (isHomogeneous_diffOp ha_hom hFd had.le) fun q hq ↦ ?_
      rw [← constantCoeff_diffOp_eq_fischerBilin, ← mul_apply_eq_comp, ← diffOp_mul]
      have hqd : (q * homogeneousComponent a f).IsHomogeneous d := by
        simpa [Nat.sub_add_cancel had.le] using hq.mul ha_hom
      have hqI : q * homogeneousComponent a f ∈ I := I.mul_mem_left q ha_I
      have hq_ap := (hle ⟨hqI, (mem_homogeneousSubmodule d _).mpr hqd⟩).1
      rw [mem_apolarAnnihilator_iff.mp hq_ap, map_zero]
    · exact mem_apolarAnnihilator_iff.mp (hle ⟨ha_I, ha_mem⟩).1
    · exact diffOp_eq_zero_of_lt ha_hom hFd hda

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Elementwise degree-`d` criterion for homogeneous ideals to be apolar to a degree-`d` form. -/
theorem isApolarIdeal_iff_forall_isHomogeneous [CharZero K] {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    IsApolarIdeal F I ↔
      ∀ g : MvPolynomial σ K, g.IsHomogeneous d → g ∈ I → g ∈ apolarAnnihilator F := by
  rw [isApolarIdeal_iff_degree_le ((mem_homogeneousSubmodule d F).mpr hF) hI]
  exact ⟨fun h g hg hgI ↦ (h ⟨hgI, (mem_homogeneousSubmodule d g).mpr hg⟩).1,
    fun h g ⟨hgI, hgd⟩ ↦ ⟨h g ((mem_homogeneousSubmodule d g).mp hgd) hgI, hgd⟩⟩

end ApolarDegreeCharacterizations

section SaturatedPointsIdeals

variable {σ K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The homogeneous vanishing ideal `projPointIdeal P` of any projective point is saturated. -/
theorem isSaturated_projPointIdeal (P : Projectivization K (σ → K)) :
    (projPointIdeal P).IsSaturated :=
  (HomogeneousIdeal.not_irrelevant_le_iff_isSaturated (isPrime_projPointIdeal P)).mp
    (not_irrelevant_le_projPointIdeal P)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The homogeneous vanishing ideal `projPointsIdeal X` of any set of projective points is
saturated with respect to the irrelevant ideal. -/
theorem isSaturated_projPointsIdeal (X : Set (Projectivization K (σ → K))) :
    (projPointsIdeal X).IsSaturated := fun _ hx ↦
  mem_projPointsIdeal_iff.mpr fun P hP ↦
    isSaturated_projPointIdeal P fun g hg ↦ mem_projPointsIdeal_iff.mp (hx g hg) P hP

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Apolarity reformulation of the Apolarity Lemma for finite projective point sets. -/
theorem isApolarIdeal_projPointsIdeal_iff [CharZero K] [Fintype σ]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d)
    (X : Finset (Projectivization K (σ → K))) :
    IsApolarIdeal F (projPointsIdeal (X : Set (Projectivization K (σ → K)))).toIdeal ↔
      ∃ c : X → K, F = ∑ P : X, C (c P) * linearForm P.1.rep ^ d :=
  apolarity_lemma hF X

end SaturatedPointsIdeals

section HilbertPoints

variable {K : Type*} [Field K]

private lemma exists_linearForm_eval_eq_zero_ne_zero {n : ℕ}
    {P Q : Projectivization K (Fin (n + 1) → K)} (hPQ : Q ≠ P) :
    ∃ L : MvPolynomial (Fin (n + 1)) K,
      L.IsHomogeneous 1 ∧ eval Q.rep L = 0 ∧ eval P.rep L ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), Q.rep i ≠ 0 := by
    by_contra! h; exact Q.rep_ne_zero (_root_.funext h)
  have hneq : ∃ j : Fin (n + 1), Q.rep i * P.rep j - Q.rep j * P.rep i ≠ 0 := by
    by_contra! h; apply hPQ.symm
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep i / Q.rep i, _root_.funext fun j ↦ ?_⟩
    have hj := sub_eq_zero.mp (h j)
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm (P.rep i), ← hj,
      mul_div_cancel_left₀ _ hi]
  obtain ⟨j, hj⟩ := hneq
  refine ⟨C (Q.rep i) * X j - C (Q.rep j) * X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), ?_, ?_⟩
  · simp only [map_sub, map_mul, eval_C, eval_X]; ring
  · simp only [map_sub, map_mul, eval_C, eval_X]; exact hj

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def evalAtProjPoints {n : ℕ}
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) (t : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) K t →ₗ[K] (Γ → K) where
  toFun f P := eval P.1.rep f.1
  map_add' _ _ := _root_.funext fun _ ↦ by simp
  map_smul' _ _ := _root_.funext fun _ ↦ by simp

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma ker_evalAtProjPoints {n : ℕ}
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) (t : ℕ) :
    LinearMap.ker (evalAtProjPoints (K := K) Γ t) =
      ((projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.restrictScalars
        K).comap (homogeneousSubmodule (Fin (n + 1)) K t).subtype := by
  ext ⟨f, hf⟩
  simp only [LinearMap.mem_ker, evalAtProjPoints, LinearMap.coe_mk, AddHom.coe_mk,
    _root_.funext_iff, Pi.zero_apply, Subtype.forall]
  exact (mem_projPointsIdeal_iff_of_isHomogeneous ((mem_homogeneousSubmodule t f).mp hf)).symm

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma surjective_evalAtProjPoints {n : ℕ}
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) {t : ℕ} (ht : Γ.card - 1 ≤ t) :
    Function.Surjective (evalAtProjPoints (K := K) Γ t) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]; intro v _
  rw [show v = ∑ P : Γ, v P • Pi.single P (1 : K) by ext Q; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun P _ ↦ Submodule.smul_mem _ _ ?_
  choose L hL using fun Q (hQ : Q ∈ Γ.erase P.1) ↦
    exists_linearForm_eval_eq_zero_ne_zero (Finset.ne_of_mem_erase hQ)
  let pSep : MvPolynomial (Fin (n + 1)) K := ∏ Q ∈ (Γ.erase P.1).attach, L Q.1 Q.2
  have hpSep_hom : pSep.IsHomogeneous (Γ.card - 1) := by
    have hcard : (Γ.erase P.1).attach.card = Γ.card - 1 := by
      rw [Finset.card_attach, Finset.card_erase_of_mem P.2]
    simpa [hcard] using IsHomogeneous.prod (Γ.erase P.1).attach
      (fun Q ↦ L Q.1 Q.2) (fun _ ↦ 1) (fun Q _ ↦ (hL Q.1 Q.2).1)
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), P.1.rep k ≠ 0 := by
    by_contra! h; exact P.1.rep_ne_zero (_root_.funext h)
  let hP : MvPolynomial (Fin (n + 1)) K := pSep * X k ^ (t - (Γ.card - 1))
  have hhP_hom : hP.IsHomogeneous t := by
    have hmul := hpSep_hom.mul (isHomogeneous_X_pow (R := K) k (t - (Γ.card - 1)))
    rwa [Nat.add_sub_of_le ht] at hmul
  have heval_P : eval P.1.rep hP ≠ 0 := by
    simp only [hP, pSep, map_mul, map_pow, map_prod, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun Q _ ↦ (hL Q.1 Q.2).2.2) (pow_ne_zero _ hk)
  refine ⟨(eval P.1.rep hP)⁻¹ • ⟨hP, (mem_homogeneousSubmodule t hP).mpr hhP_hom⟩, ?_⟩
  ext Q
  simp only [evalAtProjPoints, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
    smul_eq_C_mul, map_mul, eval_C, Pi.single_apply]
  by_cases hQP : Q = P
  · subst hQP; simp [inv_mul_cancel₀ heval_P]
  · have hQ_erase : Q.1 ∈ Γ.erase P.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ hQP (Subtype.ext h), Q.2⟩
    have hpSep_Q : eval Q.1.rep pSep = 0 := by
      simp only [pSep, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨Q.1, hQ_erase⟩) (hL Q.1 hQ_erase).2.1
    simp [hP, hpSep_Q, hQP]

end HilbertPoints

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For every `t : ℕ`, the Hilbert function of `projPointsIdeal Γ` in degree `t` is bounded
above by `Γ.card`. -/
theorem hilbertFun_projPointsIdeal_le_card (K : Type*) [Field K] (n : ℕ)
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) (t : ℕ) :
    hilbertFun K n (projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal t ≤
      Γ.card := by
  change Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K t ⧸
    ((projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.restrictScalars
      K).comap (homogeneousSubmodule (Fin (n + 1)) K t).subtype) ≤ Γ.card
  rw [← ker_evalAtProjPoints Γ t, (evalAtProjPoints (K := K) Γ t).quotKerEquivRange.finrank_eq]
  calc Module.finrank K (LinearMap.range (evalAtProjPoints (K := K) Γ t))
    _ ≤ Module.finrank K (Γ → K) := Submodule.finrank_le _
    _ = Γ.card := by simp

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For every `t ≥ Γ.card - 1`, `hilbertFun K n (projPointsIdeal Γ).toIdeal t = Γ.card`. -/
theorem hilbertFun_projPointsIdeal_eq_card_of_le (K : Type*) [Field K] (n : ℕ)
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) {t : ℕ} (ht : Γ.card - 1 ≤ t) :
    hilbertFun K n (projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal t =
      Γ.card := by
  change Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K t ⧸
    ((projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.restrictScalars
      K).comap (homogeneousSubmodule (Fin (n + 1)) K t).subtype) = Γ.card
  rw [← ker_evalAtProjPoints Γ t]
  have hrange : LinearMap.range (evalAtProjPoints (K := K) Γ t) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_evalAtProjPoints Γ ht)
  rw [((evalAtProjPoints (K := K) Γ t).quotKerEquivRange.trans
    (LinearEquiv.ofTop _ hrange)).finrank_eq]
  simp

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For any finite projective point set `Γ`, `hilbertFun` of `projPointsIdeal Γ` stabilizes at
`Γ.card` for sufficiently large degrees `t`. -/
theorem exists_hilbertFun_eq_card_projPointsIdeal (K : Type*) [Field K] (n : ℕ)
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      hilbertFun K n (projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal t =
        Γ.card :=
  ⟨Γ.card - 1, fun _ ht ↦ hilbertFun_projPointsIdeal_eq_card_of_le K n Γ ht⟩

section CactusRank

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `I : Ideal (MvPolynomial (Fin (n + 1)) K)` is a zero-dimensional saturated homogeneous ideal
of degree `s` if it is homogeneous, saturated with respect to the irrelevant ideal, and has
constant eventual Hilbert function equal to `s`. -/
@[expose] def IsZeroDimSatIdeal (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (s : ℕ) : Prop :=
  I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) ∧
    (∀ x : MvPolynomial (Fin (n + 1)) K,
      (∀ g ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K), g * x ∈ I) →
        x ∈ I) ∧
    ∃ t₀ : ℕ, ∀ t ≥ t₀, hilbertFun K n I t = s

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Definitional characterization of `IsZeroDimSatIdeal`. -/
theorem isZeroDimSatIdeal_def (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (s : ℕ) :
    IsZeroDimSatIdeal K n I s ↔
      I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) ∧
        (∀ x : MvPolynomial (Fin (n + 1)) K,
          (∀ g ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K), g * x ∈ I) →
            x ∈ I) ∧
        ∃ t₀ : ℕ, ∀ t ≥ t₀, hilbertFun K n I t = s := by rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Unfolding lemma for `IsZeroDimSatIdeal`. -/
@[simp, grind =]
theorem isZeroDimSatIdeal_iff {K : Type*} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)} {s : ℕ} :
    IsZeroDimSatIdeal K n I s ↔
      I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) ∧
        (∀ x : MvPolynomial (Fin (n + 1)) K,
          (∀ g ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K), g * x ∈ I) →
            x ∈ I) ∧
        ∃ t₀ : ℕ, ∀ t ≥ t₀, hilbertFun K n I t = s := by rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The unit ideal `⊤` is zero-dimensional saturated of degree `0`. -/
theorem isZeroDimSatIdeal_top (K : Type*) [Field K] (n : ℕ) :
    IsZeroDimSatIdeal K n (⊤ : Ideal (MvPolynomial (Fin (n + 1)) K)) 0 :=
  ⟨Ideal.IsHomogeneous.top _, fun _ _ ↦ Submodule.mem_top, 0, fun t _ ↦ hilbertFun_top K n t⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For every finite projective point set `Γ`, `projPointsIdeal Γ` is zero-dimensional saturated
of degree `Γ.card`. -/
theorem isZeroDimSatIdeal_projPointsIdeal (K : Type*) [Field K] (n : ℕ)
    (Γ : Finset (Projectivization K (Fin (n + 1) → K))) :
    IsZeroDimSatIdeal K n
      (projPointsIdeal (Γ : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal Γ.card :=
  ⟨(projPointsIdeal _).isHomogeneous,
    isSaturated_projPointsIdeal _,
    exists_hilbertFun_eq_card_projPointsIdeal K n Γ⟩

variable {K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- A zero-dimensional saturated ideal of degree `0` must be `⊤`. -/
theorem eq_top_of_isZeroDimSatIdeal_zero {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : IsZeroDimSatIdeal K n I 0) : I = ⊤ := by
  rcases hI with ⟨hI_hom, hsat, t₀, ht₀⟩
  have hall : ∀ d ≥ t₀, ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous d → f ∈ I := by
    intro d hd f hf
    have h0 : hilbertFun K n I d = 0 := ht₀ d hd
    have hq : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I d =
        ⊥ := by
      rw [← Submodule.finrank_eq_zero, ← (homogeneousQuotientLinearEquiv K n I d).finrank_eq]
      exact h0
    exact (TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff _ _).mp hq f
      ((mem_homogeneousSubmodule d f).mpr hf)
  have hdown : ∀ m : ℕ, (∀ f : MvPolynomial (Fin (n + 1)) K,
      (∃ d, m ≤ d ∧ f.IsHomogeneous d) → f ∈ I) →
      ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous 0 → f ∈ I := by
    intro m; induction m with
    | zero => intro hm f hf; exact hm f ⟨0, le_rfl, hf⟩
    | succ m ih =>
      intro hm; refine ih fun f ⟨d, hmd, hfd⟩ ↦ ?_
      rcases eq_or_lt_of_le hmd with rfl | hlt
      · refine hsat f fun g hg ↦ ?_
        rw [← sum_homogeneousComponent g, Finset.sum_mul]
        refine I.sum_mem fun k _ ↦ ?_
        by_cases hk0 : k = 0
        · subst hk0
          have hg0 : (homogeneousComponent 0 g : MvPolynomial (Fin (n + 1)) K) = 0 := by
            rw [← decomposition.decompose'_apply]; exact hg
          rw [hg0, zero_mul]; exact I.zero_mem
        · refine hm _ ⟨k + m, by omega, (homogeneousComponent_isHomogeneous k g).mul hfd⟩
      · exact hm f ⟨d, by omega, hfd⟩
  exact I.eq_top_iff_one.mpr
    (hdown t₀ (fun f ⟨d, hd, hfd⟩ ↦ hall d hd f hfd) 1 (isHomogeneous_one _ K))

/-- The **cactus rank** of a degree-`d` homogeneous polynomial `F : MvPolynomial (Fin (n + 1)) K`:
the minimum eventual Hilbert length `s` of a zero-dimensional saturated apolar ideal `I ≤ F^⊥`. -/
noncomputable def cactusRank {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (d : ℕ) : ℕ :=
  sInf { s : ℕ | F.IsHomogeneous d ∧ ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K),
    IsZeroDimSatIdeal K n I s ∧ I ≤ apolarAnnihilator F }

/-- Definitional expansion of `cactusRank`. -/
theorem cactusRank_def {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    cactusRank F d = sInf { s : ℕ | F.IsHomogeneous d ∧
      ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K),
        IsZeroDimSatIdeal K n I s ∧ I ≤ apolarAnnihilator F } := by rfl

/-- The cactus rank of `0` is `0`. -/
@[simp, grind =]
theorem cactusRank_zero {n : ℕ} (d : ℕ) :
    cactusRank (0 : MvPolynomial (Fin (n + 1)) K) d = 0 := by
  rw [cactusRank_def]
  exact Nat.sInf_eq_zero.mpr (Or.inl ⟨isHomogeneous_zero _ K d, ⊤,
    isZeroDimSatIdeal_top K n, le_of_eq apolarAnnihilator_zero.symm⟩)

/-- Every zero-dimensional saturated apolar ideal of length `s` gives `cactusRank F d ≤ s`. -/
theorem cactusRank_le_of_isZeroDimSatIdeal {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K} {d s : ℕ}
    (hF : F.IsHomogeneous d) {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : IsZeroDimSatIdeal K n I s) (hAp : I ≤ apolarAnnihilator F) :
    cactusRank F d ≤ s :=
  Nat.sInf_le ⟨hF, I, hI, hAp⟩

/-- For any degree-`d` form `F` in characteristic zero, `cactusRank F d = 0 ↔ F = 0`. -/
theorem cactusRank_eq_zero_iff [CharZero K] {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hF : F.IsHomogeneous d) : cactusRank F d = 0 ↔ F = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; exact cactusRank_zero d⟩
  obtain ⟨r, hr⟩ := exists_hasWaringDecomp hF
  let X : Finset (Projectivization K (Fin (n + 1) → K)) :=
    Finset.univ.image fun i ↦ Projectivization.mk K (hr.choose_spec.choose i)
      (hr.choose_spec.choose_spec.1 i)
  have hmem : X.card ∈ { s : ℕ | F.IsHomogeneous d ∧
      ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K),
        IsZeroDimSatIdeal K n I s ∧ I ≤ apolarAnnihilator F } :=
    ⟨hF, _, isZeroDimSatIdeal_projPointsIdeal K n X,
      (apolarity_lemma_fin hF hr.choose_spec.choose hr.choose_spec.choose_spec.1).mpr
        ⟨hr.choose, hr.choose_spec.choose_spec.2⟩⟩
  rw [cactusRank_def] at h0
  obtain ⟨_, I, hIsat, hIap⟩ := h0 ▸ Nat.sInf_mem ⟨X.card, hmem⟩
  rw [eq_top_of_isZeroDimSatIdeal_zero hIsat, top_le_iff, apolarAnnihilator_eq_top_iff] at hIap
  exact hIap

private lemma isHomogeneous_smul_abc {σ : Type*} {c : K} (hc : c ≠ 0)
    {F : MvPolynomial σ K} {d : ℕ} : (c • F).IsHomogeneous d ↔ F.IsHomogeneous d := by
  constructor
  · intro h; rw [← inv_smul_smul₀ hc F, smul_eq_C_mul, ← zero_add d]
    exact (isHomogeneous_C σ _).mul h
  · intro h; rw [smul_eq_C_mul, ← zero_add d]
    exact (isHomogeneous_C σ _).mul h

/-- Scaling by a nonzero scalar preserves `cactusRank`. -/
@[simp]
theorem cactusRank_smul {n : ℕ} {c : K} (hc : c ≠ 0) (F : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    cactusRank (c • F) d = cactusRank F d := by
  rw [cactusRank_def, cactusRank_def]; congr 1; ext s
  simp only [Set.mem_ofPred_eq, apolarAnnihilator_smul hc, isHomogeneous_smul_abc hc]

/-- In characteristic zero, **cactus rank is bounded above by Waring rank**:
`cactusRank F d ≤ waringRank F d`. -/
theorem cactusRank_le_waringRank [CharZero K] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K)
    (d : ℕ) : cactusRank F d ≤ waringRank F d := by
  classical
  by_cases hF : F.IsHomogeneous d
  · obtain ⟨α, v, hv, hFv⟩ := hasWaringDecomp_waringRank hF
    let X : Finset (Projectivization K (Fin (n + 1) → K)) :=
      Finset.univ.image fun i ↦ Projectivization.mk K (v i) (hv i)
    calc cactusRank F d
      _ ≤ X.card := cactusRank_le_of_isZeroDimSatIdeal hF
          (isZeroDimSatIdeal_projPointsIdeal K n X)
          ((apolarity_lemma_fin hF v hv).mpr ⟨α, hFv⟩)
      _ ≤ (Finset.univ : Finset (Fin (waringRank F d))).card := Finset.card_image_le
      _ = waringRank F d := Finset.card_fin _
  · have hbot : cactusRank F d = 0 := by
      rw [cactusRank_def]
      exact Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem fun s hs ↦ absurd hs.1 hF))
    rw [hbot]; exact Nat.zero_le _

/-- For `v ≠ 0` in characteristic zero, `cactusRank (linearForm v ^ d) d = 1`. -/
theorem cactusRank_linearForm_pow [CharZero K] {n : ℕ} {v : Fin (n + 1) → K} (hv : v ≠ 0)
    (d : ℕ) : cactusRank (linearForm v ^ d) d = 1 := by
  have hhom : (linearForm v ^ d).IsHomogeneous d := by
    simpa only [one_mul] using (isHomogeneous_linearForm v).pow d
  have hne : linearForm v ^ d ≠ 0 := pow_ne_zero d (mt linearForm_eq_zero_iff.mp hv)
  have hle : cactusRank (linearForm v ^ d) d ≤ 1 :=
    (cactusRank_le_waringRank _ d).trans (waringRank_le_of_hasWaringDecomp
      ⟨fun _ ↦ 1, fun _ ↦ v, fun _ ↦ hv, by simp⟩)
  have hge : 1 ≤ cactusRank (linearForm v ^ d) d :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt (cactusRank_eq_zero_iff hhom).mp hne))
  omega

end CactusRank

/-! ### 5. Veronese Scaled Coordinates and Border Rank -/

section BorderRank

variable {K : Type*} [Field K]

/-- Factorial-scaled Veronese coordinate vector of `F : MvPolynomial (Fin N) R` in degree `d`:
its `k`-th entry is `F.coeff α_k * α_k!`. -/
noncomputable def veroneseScaledCoeffs {N : ℕ} {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin N) R) (d : ℕ) : Fin (TauCeti.veroneseDim N d) → R :=
  fun k ↦
    let α := Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N d k)
    F.coeff α * (multiFactorial α : R)

/-- Definitional formula for `veroneseScaledCoeffs`. -/
theorem veroneseScaledCoeffs_def {N : ℕ} {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin N) R) (d : ℕ) :
    veroneseScaledCoeffs F d = fun k ↦
      let α := Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N d k)
      F.coeff α * (multiFactorial α : R) := by rfl

/-- Coordinate evaluation of `veroneseScaledCoeffs`. -/
@[simp, grind =]
theorem veroneseScaledCoeffs_apply {N : ℕ} {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin N) R) (d : ℕ) (k : Fin (TauCeti.veroneseDim N d)) :
    veroneseScaledCoeffs F d k =
      F.coeff (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N d k)) *
        (multiFactorial (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N d k)) : R) :=
  by rfl

@[simp]
theorem veroneseScaledCoeffs_zero {N : ℕ} {R : Type*} [CommSemiring R] (d : ℕ) :
    veroneseScaledCoeffs (0 : MvPolynomial (Fin N) R) d = 0 := by ext k; simp

theorem veroneseScaledCoeffs_add {N : ℕ} {R : Type*} [CommSemiring R]
    (F G : MvPolynomial (Fin N) R) (d : ℕ) :
    veroneseScaledCoeffs (F + G) d = veroneseScaledCoeffs F d + veroneseScaledCoeffs G d := by
  ext k; simp [add_mul]

theorem veroneseScaledCoeffs_smul {N : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (F : MvPolynomial (Fin N) R) (d : ℕ) :
    veroneseScaledCoeffs (c • F) d = c • veroneseScaledCoeffs F d := by
  ext k; simp [smul_eq_mul, mul_assoc]

/-- On `linearForm v ^ d`, `veroneseScaledCoeffs` equals `d! • TauCeti.veroneseMonomials d v`. -/
@[simp]
theorem veroneseScaledCoeffs_linearForm_pow {N : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin N → R) (d : ℕ) :
    veroneseScaledCoeffs (linearForm v ^ d) d =
      (d.factorial : R) • TauCeti.veroneseMonomials d v := by
  ext k
  set α : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N d k)
  have hdeg : α.degree = d := by
    rw [Finsupp.degree_eq_sum]; simp [α, TauCeti.sum_veroneseExponent (N := N) d k]
  have hfb := fischerBilin_linearForm_pow v (isHomogeneous_monomial (1 : R) hdeg)
  rw [fischerBilin_def,
    Finset.sum_subset support_monomial_subset
      (fun β _ hβ ↦ by rw [notMem_support_iff.mp hβ, mul_zero, zero_mul]),
    Finset.sum_singleton, coeff_monomial, ite_eq_left rfl, mul_one, mul_comm] at hfb
  rw [veroneseScaledCoeffs_apply, hfb, Pi.smul_apply, smul_eq_mul,
    TauCeti.veroneseMonomials_apply, eval_monomial, one_mul]
  congr 1
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

/-- In characteristic zero, `veroneseScaledCoeffs · d` is injective on `IsHomogeneous d` forms. -/
theorem veroneseScaledCoeffs_injOn_isHomogeneous [CharZero K] {N d : ℕ}
    {F G : MvPolynomial (Fin N) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (heq : veroneseScaledCoeffs F d = veroneseScaledCoeffs G d) : F = G := by
  ext α
  by_cases hdeg : α.degree = d
  · have hsum : ∑ i : Fin N, (Finsupp.equivFunOnFinite α) i = d := by
      simpa [Finsupp.degree_eq_sum] using hdeg
    let k := (TauCeti.veroneseExponentEquiv N d).symm ⟨Finsupp.equivFunOnFinite α, hsum⟩
    have hk := congrFun heq k
    have hα : Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent N d k) = α := by simp [k]
    rw [veroneseScaledCoeffs_apply, veroneseScaledCoeffs_apply, hα] at hk
    exact mul_right_cancel₀ (multiFactorial_cast_ne_zero K α) hk
  · rw [hF.coeff_eq_zero hdeg, hG.coeff_eq_zero hdeg]

/-- The **secant border rank** of a degree-`d` form `F : MvPolynomial (Fin (n + 1)) K`: the least
`s` such that its Veronese coordinate vector lies in the affine cone of the `s`-th secant variety
`secantVariety s (Set.range (Projectivization.veronese K d))`. -/
noncomputable def secantBorderRank {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (d : ℕ) : ℕ :=
  sInf { s : ℕ | F.IsHomogeneous d ∧
    veroneseScaledCoeffs F d ∈
      Projectivization.affineCone
        (Projectivization.secantVariety s
          (Set.range (Projectivization.veronese (N := n + 1) K d))) }

/-- Definitional expansion of `secantBorderRank`. -/
theorem secantBorderRank_def {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    secantBorderRank F d = sInf { s : ℕ | F.IsHomogeneous d ∧
      veroneseScaledCoeffs F d ∈
        Projectivization.affineCone
          (Projectivization.secantVariety s
            (Set.range (Projectivization.veronese (N := n + 1) K d))) } := by rfl

/-- The secant border rank of `0` is `0`. -/
@[simp, grind =]
theorem secantBorderRank_zero {n : ℕ} (d : ℕ) :
    secantBorderRank (0 : MvPolynomial (Fin (n + 1)) K) d = 0 := by
  rw [secantBorderRank_def]
  exact Nat.sInf_eq_zero.mpr (Or.inl ⟨isHomogeneous_zero _ K d, by
    rw [veroneseScaledCoeffs_zero]; exact Projectivization.zero_mem_affineCone _⟩)

/-- Upper bound for `secantBorderRank` from membership in the affine cone of a secant variety. -/
theorem secantBorderRank_le_of_mem_affineCone_secantVariety {n : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} {d s : ℕ} (hF : F.IsHomogeneous d)
    (hmem : veroneseScaledCoeffs F d ∈ Projectivization.affineCone
      (Projectivization.secantVariety s
        (Set.range (Projectivization.veronese (N := n + 1) K d)))) :
    secantBorderRank F d ≤ s :=
  Nat.sInf_le ⟨hF, hmem⟩

private lemma mem_affineCone_secantVariety_of_hasWaringDecomp {n d r : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (h : HasWaringDecomp F d r) :
    veroneseScaledCoeffs F d ∈ Projectivization.affineCone
      (Projectivization.secantVariety r
        (Set.range (Projectivization.veronese (N := n + 1) K d))) := by
  obtain ⟨α, v, hv, hFv⟩ := h
  rw [Projectivization.secantVariety_def]
  refine Projectivization.affineCone_mono (Projectivization.subset_projZariskiClosure (K := K) _) ?_
  rw [Projectivization.affineCone_secantLocus_eq_range_sum]
  refine ⟨fun i ↦ (α i * (d.factorial : K)) • TauCeti.veroneseMonomials d (v i),
    fun i ↦ Projectivization.smul_mem_affineCone _
      ((Projectivization.mem_affineCone_iff_mk_mem
        (TauCeti.veroneseMonomials_ne_zero d (hv i))).mpr
        ⟨Projectivization.mk K (v i) (hv i),
          Projectivization.veronese_mk K d (v i) (hv i)⟩), ?_⟩
  rw [hFv]; ext k
  simp only [veroneseScaledCoeffs_apply, coeff_sum, coeff_C_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec := congrFun (veroneseScaledCoeffs_linearForm_pow (v i) d) k
  simp only [veroneseScaledCoeffs_apply, Pi.smul_apply, smul_eq_mul] at hvec
  rw [mul_assoc (α i), hvec, ← mul_assoc]

/-- **Secant border rank is bounded above by Waring rank**. -/
theorem secantBorderRank_le_waringRank [CharZero K] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K)
    (d : ℕ) : secantBorderRank F d ≤ waringRank F d := by
  by_cases hF : F.IsHomogeneous d
  · exact secantBorderRank_le_of_mem_affineCone_secantVariety hF
      (mem_affineCone_secantVariety_of_hasWaringDecomp (hasWaringDecomp_waringRank hF))
  · have hbot : secantBorderRank F d = 0 := by
      rw [secantBorderRank_def]
      exact Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem fun s hs ↦ absurd hs.1 hF))
    rw [hbot]; exact Nat.zero_le _

/-- For a degree-`d` form `F` in characteristic zero, `secantBorderRank F d = 0 ↔ F = 0`. -/
theorem secantBorderRank_eq_zero_iff [CharZero K] {n : ℕ} {F : MvPolynomial (Fin (n + 1)) K}
    {d : ℕ} (hF : F.IsHomogeneous d) : secantBorderRank F d = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; exact secantBorderRank_zero d⟩
  have hne : { s : ℕ | F.IsHomogeneous d ∧
      veroneseScaledCoeffs F d ∈
        Projectivization.affineCone
          (Projectivization.secantVariety s
            (Set.range (Projectivization.veronese (N := n + 1) K d))) }.Nonempty :=
    ⟨waringRank F d, hF,
      mem_affineCone_secantVariety_of_hasWaringDecomp (hasWaringDecomp_waringRank hF)⟩
  rw [secantBorderRank_def] at h0
  obtain ⟨_, hmem⟩ := h0 ▸ Nat.sInf_mem hne
  rw [Projectivization.secantVariety_zero, Projectivization.affineCone_empty,
    Set.mem_singleton_iff] at hmem
  exact veroneseScaledCoeffs_injOn_isHomogeneous hF (isHomogeneous_zero _ K d)
    (hmem.trans (veroneseScaledCoeffs_zero d).symm)

/-- For `v ≠ 0` in characteristic zero, `secantBorderRank (linearForm v ^ d) d = 1`. -/
theorem secantBorderRank_linearForm_pow [CharZero K] {n : ℕ} {v : Fin (n + 1) → K} (hv : v ≠ 0)
    (d : ℕ) : secantBorderRank (linearForm v ^ d) d = 1 := by
  have hhom : (linearForm v ^ d).IsHomogeneous d := by
    simpa only [one_mul] using (isHomogeneous_linearForm v).pow d
  have hne : linearForm v ^ d ≠ 0 := pow_ne_zero d (mt linearForm_eq_zero_iff.mp hv)
  have hle : secantBorderRank (linearForm v ^ d) d ≤ 1 :=
    (secantBorderRank_le_waringRank _ d).trans (waringRank_le_of_hasWaringDecomp
      ⟨fun _ ↦ 1, fun _ ↦ v, fun _ ↦ hv, by simp⟩)
  have hge : 1 ≤ secantBorderRank (linearForm v ^ d) d :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt (secantBorderRank_eq_zero_iff hhom).mp hne))
  omega

/-- Scaling by a nonzero scalar preserves `secantBorderRank`. -/
@[simp]
theorem secantBorderRank_smul {n : ℕ} {c : K} (hc : c ≠ 0) (F : MvPolynomial (Fin (n + 1)) K)
    (d : ℕ) : secantBorderRank (c • F) d = secantBorderRank F d := by
  rw [secantBorderRank_def, secantBorderRank_def]; congr 1; ext s
  simp only [Set.mem_ofPred_eq, veroneseScaledCoeffs_smul, isHomogeneous_smul_abc hc]
  exact and_congr_right fun _ ↦
    ⟨fun hmem ↦ by
        rw [← inv_smul_smul₀ hc (veroneseScaledCoeffs F d)]
        exact Projectivization.smul_mem_affineCone c⁻¹ hmem,
     fun hmem ↦ Projectivization.smul_mem_affineCone c hmem⟩

private lemma zariskiClosure_add_subset_abc {ι : Type*} (A B : Set (ι → K)) :
    {z | ∃ a ∈ zariskiClosure K A, ∃ b ∈ zariskiClosure K B, z = a + b} ⊆
      zariskiClosure K {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b} := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  let T : Set (ι → K) := {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b}
  have hmem_poly : ∀ {S : Set (ι → K)} {p : ι → MvPolynomial ι K} {f : (ι → K) → (ι → K)},
      (∀ y i, aeval y (p i) = f y i) → (∀ y ∈ S, f y ∈ zariskiClosure K T) →
      ∀ v ∈ zariskiClosure K S, f v ∈ zariskiClosure K T := by
    intro S p f hf hmap v hv
    have h := image_zariskiClosure_subset_zariskiClosure_image p S ⟨v, hv, rfl⟩
    have hfeq : (fun y : ι → K ↦ fun i : ι ↦ aeval y (p i)) = f :=
      _root_.funext fun y ↦ _root_.funext (hf y)
    rw [hfeq] at h
    exact ((zariskiClosure K).closure_min (by rintro _ ⟨y, hy, rfl⟩; exact hmap y hy)
      ((zariskiClosure K).isClosed_closure T)) h
  have h1 : ∀ x ∈ A, x + b ∈ zariskiClosure K T := fun x hx ↦
    hmem_poly (p := fun i ↦ C (x i) + X i) (f := (x + ·)) (fun _ _ ↦ by simp)
      (fun y hy ↦ (zariskiClosure K).le_closure _ ⟨x, hx, y, hy, rfl⟩) b hb
  exact hmem_poly (p := fun i ↦ X i + C (b i)) (f := (· + b)) (fun _ _ ↦ by simp) h1 a ha

/-- Subadditivity of secant border rank for degree-`d` homogeneous forms in char zero. -/
theorem secantBorderRank_add_le [CharZero K] {n : ℕ} {F G : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) :
    secantBorderRank (F + G) d ≤ secantBorderRank F d + secantBorderRank G d := by
  let S (H : MvPolynomial (Fin (n + 1)) K) : Set ℕ :=
    { s : ℕ | H.IsHomogeneous d ∧
      veroneseScaledCoeffs H d ∈ Projectivization.affineCone
        (Projectivization.secantVariety s
          (Set.range (Projectivization.veronese (N := n + 1) K d))) }
  have hne : ∀ {H : MvPolynomial (Fin (n + 1)) K}, H.IsHomogeneous d → (S H).Nonempty := by
    intro H hH; obtain ⟨r, hr⟩ := exists_hasWaringDecomp hH
    exact ⟨r, hH, mem_affineCone_secantVariety_of_hasWaringDecomp hr⟩
  obtain ⟨_, hFmem⟩ := Nat.sInf_mem (hne hF)
  obtain ⟨_, hGmem⟩ := Nat.sInf_mem (hne hG)
  change veroneseScaledCoeffs F d ∈ Projectivization.affineCone
      (Projectivization.secantVariety (secantBorderRank F d) _) at hFmem
  change veroneseScaledCoeffs G d ∈ Projectivization.affineCone
      (Projectivization.secantVariety (secantBorderRank G d) _) at hGmem
  rw [Projectivization.secantVariety_def, Projectivization.affineCone_projZariskiClosure]
    at hFmem hGmem
  refine secantBorderRank_le_of_mem_affineCone_secantVariety (hF.add hG) ?_
  rw [Projectivization.secantVariety_def, Projectivization.affineCone_projZariskiClosure,
    veroneseScaledCoeffs_add]
  have hsub : {z : Fin (TauCeti.veroneseDim (n + 1) d) → K |
      ∃ a ∈ Projectivization.affineCone (Projectivization.secantLocus (secantBorderRank F d)
        (Set.range (Projectivization.veronese (N := n + 1) K d))),
      ∃ b ∈ Projectivization.affineCone (Projectivization.secantLocus (secantBorderRank G d)
        (Set.range (Projectivization.veronese (N := n + 1) K d))),
      z = a + b} ⊆
      Projectivization.affineCone (Projectivization.secantLocus
        (secantBorderRank F d + secantBorderRank G d)
        (Set.range (Projectivization.veronese (N := n + 1) K d))) := by
    rintro z ⟨a, ha, b, hb, rfl⟩
    rw [Projectivization.affineCone_secantLocus_eq_range_sum] at ha hb ⊢
    obtain ⟨va, hva, rfl⟩ := ha; obtain ⟨vb, hvb, rfl⟩ := hb
    let e := finSumFinEquiv (m := secantBorderRank F d) (n := secantBorderRank G d)
    refine ⟨fun i ↦ Sum.elim va vb (e.symm i), fun i ↦ ?_, ?_⟩
    · cases h : e.symm i with | inl j => simpa [h] using hva j | inr j => simpa [h] using hvb j
    · rw [Fintype.sum_equiv e.symm _ (Sum.elim va vb) (fun _ ↦ rfl)]; simp [Fintype.sum_sum_type]
  exact ((zariskiClosure K).monotone hsub)
    (zariskiClosure_add_subset_abc _ _ ⟨_, hFmem, _, hGmem, rfl⟩)

/-- Concrete witness over `ℚ`: `secantBorderRank (X 0 * X 1) 2 = 2` on `Fin 2`. -/
theorem secantBorderRank_X_zero_mul_X_one_rat :
    secantBorderRank (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 2 = 2 := by
  let F : MvPolynomial (Fin 2) ℚ := X 0 * X 1
  have hhom : F.IsHomogeneous 2 := (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
  have hle : secantBorderRank F 2 ≤ 2 :=
    (secantBorderRank_le_waringRank F 2).trans_eq waringRank_X_zero_mul_X_one_rat
  have hne0 : secantBorderRank F 2 ≠ 0 := fun h0 ↦ by
    have he := congrArg (eval ![1, 1]) ((secantBorderRank_eq_zero_iff hhom).mp h0)
    simp [F] at he
  have hne1 : secantBorderRank F 2 ≠ 1 := by
    intro h1
    have h2mem : HasWaringDecomp F 2 2 := by
      have hw : waringRank F 2 = 2 := waringRank_X_zero_mul_X_one_rat
      simpa [F, hw] using hasWaringDecomp_waringRank hhom
    obtain ⟨_, hmem⟩ := Nat.sInf_mem
      (s := { s : ℕ | F.IsHomogeneous 2 ∧
        veroneseScaledCoeffs F 2 ∈ Projectivization.affineCone
          (Projectivization.secantVariety s
            (Set.range (Projectivization.veronese (N := 2) ℚ 2))) })
      ⟨2, hhom, mem_affineCone_secantVariety_of_hasWaringDecomp h2mem⟩
    change veroneseScaledCoeffs F 2 ∈ Projectivization.affineCone
      (Projectivization.secantVariety (secantBorderRank F 2) _) at hmem
    rw [h1, Projectivization.secantVariety_one, Projectivization.affineCone_projZariskiClosure,
      mem_zariskiClosure_iff] at hmem
    let a := (TauCeti.veroneseExponentEquiv 2 2).symm ⟨![2, 0], by decide⟩
    let b := (TauCeti.veroneseExponentEquiv 2 2).symm ⟨![0, 2], by decide⟩
    let c := (TauCeti.veroneseExponentEquiv 2 2).symm ⟨![1, 1], by decide⟩
    let q : TauCeti.VeroneseRelationIndex 2 2 := ⟨((a, b), (c, c)), by
      ext i; simp only [Pi.add_apply]
      rw [TauCeti.veroneseExponent_veroneseExponentEquiv_symm,
        TauCeti.veroneseExponent_veroneseExponentEquiv_symm,
        TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
      fin_cases i <;> decide⟩
    have hzero := hmem (TauCeti.veroneseRelation ℚ 2 2 q) fun y hy ↦ by
      change eval y (TauCeti.veroneseRelation ℚ 2 2 q) = 0
      rcases Projectivization.mem_affineCone_iff.mp hy with rfl | ⟨hy0, P, hP⟩
      · rw [TauCeti.eval_veroneseRelation]; simp
      · have hmk : Projectivization.mk ℚ (TauCeti.veroneseMonomials 2 P.rep)
            (TauCeti.veroneseMonomials_ne_zero 2 P.rep_ne_zero) =
            Projectivization.mk ℚ y hy0 := by
          rw [← Projectivization.veronese_mk ℚ 2 P.rep P.rep_ne_zero, P.mk_rep, hP]
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp hmk
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [zero_smul] at ht
          exact TauCeti.veroneseMonomials_ne_zero 2 P.rep_ne_zero ht.symm
        have hmul : t ^ 2 * eval y (TauCeti.veroneseRelation ℚ 2 2 q) = 0 := by
          rw [← (TauCeti.isHomogeneous_veroneseRelation ℚ 2 2 q).eval_smul, ht,
            TauCeti.eval_veroneseMonomials_veroneseRelation]
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht0)
    change eval (veroneseScaledCoeffs F 2) (TauCeti.veroneseRelation ℚ 2 2 q) = 0 at hzero
    rw [TauCeti.eval_veroneseRelation] at hzero
    have hF_mon : F = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℚ) := by
      rw [show F = X 0 * X 1 from rfl, X, X, MvPolynomial.monomial_mul_monomial, one_mul]
    have ha : veroneseScaledCoeffs F 2 a = 0 := by
      have ha1 : (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent 2 2 a)) 1 = 0 := by
        change TauCeti.veroneseExponent 2 2 a 1 = 0
        rw [TauCeti.veroneseExponent_veroneseExponentEquiv_symm]; rfl
      have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠
          Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent 2 2 a) := fun heq ↦ by
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simp [ha1] at h1'
      simp [veroneseScaledCoeffs_apply, hF_mon, coeff_monomial, hne]
    have hc : veroneseScaledCoeffs F 2 c = 1 := by
      have hc0 : (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent 2 2 c)) =
          Finsupp.single 0 1 + Finsupp.single 1 1 := by
        ext i; change TauCeti.veroneseExponent 2 2 c i = _
        rw [TauCeti.veroneseExponent_veroneseExponentEquiv_symm]; fin_cases i <;> simp
      simp [veroneseScaledCoeffs_apply, hc0, hF_mon, coeff_monomial, multiFactorial_eq_fintype_prod,
        Fin.prod_univ_two]
    rw [ha, hc] at hzero; norm_num at hzero
  change secantBorderRank F 2 = 2; omega

end BorderRank
end MvPolynomial
