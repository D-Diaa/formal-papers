module

public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Generalized δ-Derivations and Classical Classes Without Nontrivial δ-Derivations

Building on `PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic`, we develop generalized
$\delta$-derivations (in the sense of Kaygorodov), prove the absence of nontrivial
$\delta$-derivations for the classical families of unital associative, alternative, and
commutative Jordan algebras (including symmetrized matrix algebras and quadratic spin factors),
and supply concrete positive and negative witnesses.

1. **Generalized $\delta$-derivations**: `NonAssocRing.IsGeneralizedDeltaDerivation` satisfies the
   unital dichotomy $\delta = 1$ or $\chi = \varphi$, forcing
   $\chi \in \mathrm{Der}(A) + \Gamma(A)$ whenever `HasNoNontrivialDeltaDerivations K A` holds.
2. **Absence of nontrivial $\delta$-derivations for classical classes**:
   - Unital associative algebras (`[Ring A]`) over any field (arbitrary characteristic).
   - Unital alternative algebras (`[IsAlternative A]`) over fields with $3 \ne 0$ (Filippov), via
     the identity $3 [c, x, y] = 0$ for $c \in Z_{\mathrm{comm}}(A)$.
   - Unital commutative Jordan algebras (`[NonAssocCommRing J] [IsCommJordan J]`) spanned by
     idempotents (via Albert Peirce decomposition), instantiated to symmetrized matrix algebras
     `(Matrix ι ι K)ˢʸᵐ`, and all quadratic spin factors `PaperLib.CommJordan.SpinFactor B` for
     symmetric
     left-separating bilinear forms `B` in arbitrary dimension.
3. **Positive and negative witnesses**: `ℚ`,
   `PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)`,
   `TauCeti.Octonion ℚ`, and `(Matrix (Fin n) (Fin n) ℚ)ˢʸᵐ` admit no nontrivial
   $\delta$-derivations, whereas `NonAltRing R` carries an explicit nontrivial $(-1)$-derivation
   whenever $2 \ne 0$ and $3 \ne 0$ in `R` (e.g. `ℤ` and `ℚ`).

## Main declarations

- `NonAssocRing.IsGeneralizedDeltaDerivation`,
  `NonAssocRing.IsGeneralizedDeltaDerivation.eq_one_or_eq`,
  `NonAssocRing.IsGeneralizedDeltaDerivation.mem_derivation_sup_centroid`
- `NonAssocRing.hasNoNontrivialDeltaDerivations_of_ring`,
  `NonAssocRing.three_nsmul_associator_eq_zero_of_comm`,
  `NonAssocRing.commCenter_eq_assocCenterSubalgebra_of_isAlternative`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_of_isAlternative`,
  `NonAssocRing.IsDeltaDerivation.isCentroidMap_of_span_idempotents`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_of_span_idempotents`,
  `NonAssocRing.span_isIdempotentElem_symAlg_matrix`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_symAlg_matrix`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_spinFactor`
- `NonAssocRing.nonAltDeltaMap`, `NonAssocRing.isNontrivialDeltaDerivation_nonAltDeltaMap`,
  `NonAssocRing.not_hasNoNontrivialDeltaDerivations_nonAltRing`
-/

public section

namespace NonAssocRing

/-! ### 1. Generalized δ-derivations -/

section GeneralizedDeltaDerivation

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A linear map `χ : A →ₗ[R] A` is a *generalized `δ`-derivation* associated with a `δ`-derivation
`φ : A →ₗ[R] A` if `χ (x * y) = δ • (χ x * y + x * φ y)` and
`χ (x * y) = δ • (φ x * y + x * χ y)` for all `x, y : A`. -/
def IsGeneralizedDeltaDerivation (δ : R) (χ φ : A →ₗ[R] A) : Prop :=
  IsDeltaDerivation δ φ ∧
    ∀ x y : A, χ (x * y) = δ • (χ x * y + x * φ y) ∧ χ (x * y) = δ • (φ x * y + x * χ y)

/-- Characterization of `NonAssocRing.IsGeneralizedDeltaDerivation`. -/
@[simp, grind =]
theorem isGeneralizedDeltaDerivation_iff {δ : R} {χ φ : A →ₗ[R] A} :
    IsGeneralizedDeltaDerivation δ χ φ ↔
      IsDeltaDerivation δ φ ∧
        ∀ x y : A, χ (x * y) = δ • (χ x * y + x * φ y) ∧ χ (x * y) = δ • (φ x * y + x * χ y) :=
  Iff.rfl

/-- Every `δ`-derivation is a generalized `δ`-derivation associated with itself. -/
theorem IsDeltaDerivation.toIsGeneralizedDeltaDerivation {δ : R} {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) : IsGeneralizedDeltaDerivation δ φ φ :=
  ⟨hφ, fun x y ↦ ⟨hφ.map_mul x y, hφ.map_mul x y⟩⟩

/-- For any `1`-derivation `φ` and centroid map `ψ`, `φ + ψ` is a generalized `1`-derivation
associated with `φ`. -/
theorem isGeneralizedDeltaDerivation_add_centroid_one {φ ψ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation (1 : R) φ) (hψ : IsCentroidMap ψ) :
    IsGeneralizedDeltaDerivation (1 : R) (φ + ψ) φ := by
  refine ⟨hφ, fun x y ↦ ⟨?_, ?_⟩⟩
  · simp only [LinearMap.add_apply, one_smul, hφ.map_mul x y, hψ.map_mul_right x y, add_mul]
    ac_rfl
  · simp only [LinearMap.add_apply, one_smul, hφ.map_mul x y, hψ.map_mul_left x y, mul_add]
    ac_rfl

end GeneralizedDeltaDerivation

section GeneralizedDeltaDerivationRing

variable {R A : Type*} [Ring R] [NonUnitalNonAssocRing A] [Module R A]

/-- The difference `χ - φ` of a generalized `δ`-derivation and its associated `δ`-derivation
satisfies `(χ - φ) (x * y) = δ • ((χ - φ) x * y)`. -/
theorem IsGeneralizedDeltaDerivation.sub_apply_mul_right {δ : R} {χ φ : A →ₗ[R] A}
    (h : IsGeneralizedDeltaDerivation δ χ φ) (x y : A) :
    (χ - φ) (x * y) = δ • ((χ - φ) x * y) := by
  simp only [LinearMap.sub_apply, (h.2 x y).1, h.1.map_mul x y, ← smul_sub, sub_mul]
  congr 1
  abel

/-- The difference `χ - φ` of a generalized `δ`-derivation and its associated `δ`-derivation
satisfies `(χ - φ) (x * y) = δ • (x * (χ - φ) y)`. -/
theorem IsGeneralizedDeltaDerivation.sub_apply_mul_left {δ : R} {χ φ : A →ₗ[R] A}
    (h : IsGeneralizedDeltaDerivation δ χ φ) (x y : A) :
    (χ - φ) (x * y) = δ • (x * (χ - φ) y) := by
  simp only [LinearMap.sub_apply, (h.2 x y).2, h.1.map_mul x y, ← smul_sub, mul_sub]
  congr 1
  abel

/-- For a generalized `1`-derivation `(χ, φ)`, the difference `χ - φ` is a centroid map. -/
theorem IsGeneralizedDeltaDerivation.isCentroidMap_sub_of_eq_one {χ φ : A →ₗ[R] A}
    (h : IsGeneralizedDeltaDerivation (1 : R) χ φ) : IsCentroidMap (χ - φ) :=
  isCentroidMap_iff.mpr fun x y ↦
    ⟨by simpa only [one_smul] using h.sub_apply_mul_right x y,
      by simpa only [one_smul] using h.sub_apply_mul_left x y⟩

end GeneralizedDeltaDerivationRing

section GeneralizedDeltaDerivationUnital

variable {R A : Type*} [Ring R] [NonAssocRing A] [Module R A]

/-- In a unital nonassociative algebra, `(1 - δ) • (χ - φ) 1 = 0`. -/
theorem IsGeneralizedDeltaDerivation.one_sub_smul_sub_map_one_eq_zero {δ : R} {χ φ : A →ₗ[R] A}
    (h : IsGeneralizedDeltaDerivation δ χ φ) : (1 - δ) • (χ - φ) 1 = 0 := by
  have h1 := h.sub_apply_mul_right 1 1
  simp only [mul_one] at h1
  rw [sub_smul, one_smul, ← h1, sub_self]

/-- In a unital nonassociative algebra, if `1 - δ` is a unit in `R`, then every generalized
`δ`-derivation coincides with its associated `δ`-derivation: `χ = φ`. -/
theorem IsGeneralizedDeltaDerivation.eq_of_isUnit_one_sub {δ : R} {χ φ : A →ₗ[R] A}
    (h : IsGeneralizedDeltaDerivation δ χ φ) (hu : IsUnit (1 - δ)) : χ = φ := by
  obtain ⟨u, hu'⟩ := hu
  have h1 : (χ - φ) 1 = 0 := by
    have h0 := congrArg ((↑u⁻¹ : R) • ·) h.one_sub_smul_sub_map_one_eq_zero
    rw [smul_smul, ← hu', Units.inv_mul, one_smul, smul_zero] at h0
    exact h0
  refine sub_eq_zero.mp (LinearMap.ext fun x ↦ ?_)
  have hx := h.sub_apply_mul_left x 1
  simpa only [mul_one, h1, mul_zero, smul_zero, LinearMap.zero_apply] using hx

end GeneralizedDeltaDerivationUnital

section GeneralizedDeltaDerivationField

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A : Type*} [Field K] [NonAssocRing A] [Module K A]

/-- In a unital algebra over a field `K`, every generalized `δ`-derivation satisfies `δ = 1` or
`χ = φ`. -/
theorem IsGeneralizedDeltaDerivation.eq_one_or_eq {δ : K} {χ φ : A →ₗ[K] A}
    (h : IsGeneralizedDeltaDerivation δ χ φ) : δ = 1 ∨ χ = φ := by
  by_cases hδ : δ = 1
  · exact Or.inl hδ
  · exact Or.inr (h.eq_of_isUnit_one_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hδ))))

/-- If a unital nonassociative `K`-algebra has no nontrivial `δ`-derivations, then every
generalized `δ`-derivation lies in `Der(A) + Γ(A)`. -/
theorem IsGeneralizedDeltaDerivation.mem_derivation_sup_centroid
    [SMulCommClass K A A] [IsScalarTower K A A]
    (hno : HasNoNontrivialDeltaDerivations K A) {δ : K} {χ φ : A →ₗ[K] A}
    (h : IsGeneralizedDeltaDerivation δ χ φ) :
    χ ∈ (TauCeti.derivationLieAlgebra K A).toSubmodule ⊔ centroidSubmodule K A := by
  rcases h.eq_one_or_eq with rfl | rfl
  · have hφ : φ ∈ (TauCeti.derivationLieAlgebra K A).toSubmodule :=
      isDeltaDerivation_one_iff_mem_derivationLieAlgebra.mp h.1
    have hψ : χ - φ ∈ centroidSubmodule K A :=
      mem_centroidSubmodule_iff.mpr h.isCentroidMap_sub_of_eq_one
    have hadd : χ = φ + (χ - φ) := (add_sub_cancel φ χ).symm
    rw [hadd]
    exact Submodule.add_mem_sup hφ hψ
  · rcases (isTrivialDeltaDerivation_iff.mp
      (hasNoNontrivialDeltaDerivations_iff_forall_trivial.mp hno δ χ h.1)).2 with
      rfl | rfl | rfl | hcent
    · exact zero_mem _
    · rw [h.1.eq_zero_of_delta_eq_zero]; exact zero_mem _
    · exact Submodule.mem_sup_left (isDeltaDerivation_one_iff_mem_derivationLieAlgebra.mp h.1)
    · exact Submodule.mem_sup_right (mem_centroidSubmodule_iff.mpr hcent)

end GeneralizedDeltaDerivationField

/-! ### 2. Absence of nontrivial δ-derivations: associative, alternative, and Jordan algebras -/

section Associative

/-- Over a ring `R` with `2 * δ = 1`, every `δ`-derivation of a unital associative ring `A` is a
centroid map. -/
theorem IsDeltaDerivation.isCentroidMap_of_ring {R A : Type*} [Ring R] [Ring A] [Module R A]
    {δ : R} (hδ : (2 : R) * δ = 1) {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) :
    IsCentroidMap φ := by
  rw [hφ.isCentroidMap_iff_map_one_mem_assocCenter hδ, mem_assocCenter_iff, mem_nucleus_iff,
    mem_leftNucleus_iff, mem_middleNucleus_iff, mem_rightNucleus_iff]
  refine ⟨⟨?_, ?_, ?_⟩, fun x ↦ hφ.map_one_comm_of_two_mul_eq_one hδ x⟩ <;>
    intro x y <;> simp only [associator_apply, mul_assoc, sub_self]

/-- Every unital associative algebra over a field `K` (of arbitrary characteristic) has no
nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_of_ring {K A : Type*} [Field K] [Ring A] [Module K A] :
    HasNoNontrivialDeltaDerivations K A := by
  by_cases h2 : (2 : K) = 0
  · exact hasNoNontrivialDeltaDerivations_of_two_eq_zero h2
  · rw [hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2]
    exact fun φ hφ ↦ hφ.isCentroidMap_of_ring (mul_inv_cancel₀ h2)

end Associative

section Alternative

/-- In any alternative ring, an element commuting with all elements of `A` obeys
`3 • associator c x y = 0` for all `x, y : A`. -/
theorem three_nsmul_associator_eq_zero_of_comm {A : Type*} [NonUnitalNonAssocRing A]
    [IsAlternative A] {c : A} (hc : ∀ x : A, c * x = x * c) (x y : A) :
    (3 : ℕ) • associator c x y = 0 := by
  have hsum : associator c x y + associator x y c = associator x c y := by
    simp only [associator_apply]
    rw [← hc (x * y), ← hc y, hc x]
    abel
  have hcyc : associator x y c = associator c x y := associator_cycle_left c x y
  have hswap : associator x c y = -associator c x y := associator_swap_left c x y
  rw [hcyc, hswap] at hsum
  have h3 : (3 : ℕ) • associator c x y =
      associator c x y + associator c x y + associator c x y := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  rw [h3, hsum, neg_add_cancel]

/-- In an alternative algebra over a commutative ring `R` with `IsUnit (3 : R)`, every element of
the commutative center lies in the commutative-associative center `assocCenter A`. -/
theorem mem_assocCenter_of_mem_commCenter_of_isAlternative {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [IsAlternative A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] (h3 : IsUnit (3 : R)) {c : A} (hc : c ∈ commCenter R A) :
    c ∈ assocCenter A := by
  obtain ⟨u, hu⟩ := h3
  have hc' := mem_commCenter_iff.mp hc
  have hleft : c ∈ leftNucleus A := by
    rw [mem_leftNucleus_iff]
    intro x y
    have h0 : (3 : R) • associator c x y = 0 := by
      have hcast : (3 : R) • associator c x y = (3 : ℕ) • associator c x y := by
        have : (3 : R) = (1 : R) + 1 + 1 := by ring
        rw [this, add_smul, add_smul, one_smul]
        simp only [succ_nsmul, zero_nsmul, zero_add]
      rw [hcast]
      exact three_nsmul_associator_eq_zero_of_comm hc' x y
    have hmul := congrArg ((↑u⁻¹ : R) • ·) h0
    rw [smul_smul, ← hu, Units.inv_mul, one_smul, smul_zero] at hmul
    exact hmul
  rw [mem_assocCenter_iff, ← leftNucleus_eq_nucleus A]
  exact ⟨hleft, hc'⟩

/-- In an alternative algebra over a commutative ring `R` with `IsUnit (3 : R)`, the commutative
center coincides with the commutative-associative center subalgebra. -/
theorem commCenter_eq_assocCenterSubalgebra_of_isAlternative (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [IsAlternative A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] (h3 : IsUnit (3 : R)) :
    commCenter R A = (assocCenterSubalgebra R A).toSubmodule :=
  le_antisymm
    (fun _ hc ↦ mem_assocCenterSubalgebra_iff.mpr
      (mem_assocCenter_of_mem_commCenter_of_isAlternative h3 hc))
    (assocCenter_le_commCenter R A)

/-- Over a commutative ring `R` with `IsUnit (3 : R)` and `2 * δ = 1`, every `δ`-derivation of a
unital alternative ring `A` is a centroid map (Filippov). -/
theorem IsDeltaDerivation.isCentroidMap_of_isAlternative {R A : Type*} [CommRing R]
    [NonAssocRing A] [IsAlternative A] [Module R A]
    (h3 : IsUnit (3 : R)) {δ : R} (hδ : (2 : R) * δ = 1) {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) : IsCentroidMap φ := by
  obtain ⟨u, hu⟩ := h3
  rw [hφ.isCentroidMap_iff_map_one_mem_assocCenter hδ, mem_assocCenter_iff,
    ← leftNucleus_eq_nucleus A, mem_leftNucleus_iff]
  have hcomm : ∀ x : A, φ 1 * x = x * φ 1 := fun x ↦ hφ.map_one_comm_of_two_mul_eq_one hδ x
  refine ⟨fun x y ↦ ?_, hcomm⟩
  have h0 : (3 : R) • associator (φ 1) x y = 0 := by
    have hcast : (3 : R) • associator (φ 1) x y = (3 : ℕ) • associator (φ 1) x y := by
      have : (3 : R) = (1 : R) + 1 + 1 := by ring
      rw [this, add_smul, add_smul, one_smul]
      simp only [succ_nsmul, zero_nsmul, zero_add]
    rw [hcast]
    exact three_nsmul_associator_eq_zero_of_comm hcomm x y
  have hmul := congrArg ((↑u⁻¹ : R) • ·) h0
  rw [smul_smul, ← hu, Units.inv_mul, one_smul, smul_zero] at hmul
  exact hmul

/-- Over a field `K` with `(3 : K) ≠ 0`, every unital alternative `K`-algebra has no nontrivial
`δ`-derivations (Filippov). -/
theorem hasNoNontrivialDeltaDerivations_of_isAlternative {K A : Type*} [Field K]
    [NonAssocRing A] [IsAlternative A] [Module K A] (h3 : (3 : K) ≠ 0) :
    HasNoNontrivialDeltaDerivations K A := by
  by_cases h2 : (2 : K) = 0
  · exact hasNoNontrivialDeltaDerivations_of_two_eq_zero h2
  · rw [hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2]
    exact fun φ hφ ↦ hφ.isCentroidMap_of_isAlternative (isUnit_iff_ne_zero.mpr h3)
      (mul_inv_cancel₀ h2)

end Alternative

section CommJordanPeirce

variable {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]

/-- If `2 * δ = 1` in `R`, then for any `δ`-derivation `φ` of a commutative unital nonassociative
algebra and any idempotent `e`, the Peirce `1/2`-component of `φ 1` relative to `e` vanishes. -/
theorem IsDeltaDerivation.peirceProjHalf_map_one_eq_zero {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : J →ₗ[R] J} (hφ : IsDeltaDerivation δ φ) {e : J} (he : IsIdempotentElem e) :
    CommJordan.peirceProjHalf R e (φ 1) = 0 := by
  have h := hφ.two_smul_map_one_mul_mul hδ e e
  rw [he.eq, mul_comm (φ 1 * e) e, mul_comm (φ 1) e, ← two_smul R (e * (e * φ 1))] at h
  have hinv := congrArg (δ • ·) h
  have hδ2 : δ * (2 : R) = 1 := by rw [mul_comm, hδ]
  simp only [smul_smul, hδ2, one_smul] at hinv
  rw [CommJordan.peirceProjHalf_apply, ← hinv, sub_self, smul_zero]

/-- In a commutative Jordan algebra `J`, if `2 * δ = 1` and `φ` is a `δ`-derivation, then for any
idempotent `e : J`, left multiplication by `e` commutes with left multiplication by `φ 1`. -/
theorem IsDeltaDerivation.mul_map_one_mul_eq_of_isIdempotentElem [IsCommJordan J]
    {δ : R} (hδ : (2 : R) * δ = 1) {φ : J →ₗ[R] J} (hφ : IsDeltaDerivation δ φ)
    {e : J} (he : IsIdempotentElem e) (y : J) :
    e * (φ 1 * y) = φ 1 * (e * y) := by
  have : Invertible (2 : R) := ⟨δ, by rw [mul_comm, hδ], hδ⟩
  set a := φ 1
  set a₁ := CommJordan.peirceProjOne R e a
  set a₀ := CommJordan.peirceProjZero R e a
  have ha₁ : a₁ ∈ CommJordan.peirceOne R e := CommJordan.peirceProjOne_mem_peirceOne R he a
  have ha₀ : a₀ ∈ CommJordan.peirceZero R e := CommJordan.peirceProjZero_mem_peirceZero R he a
  have ha : a = a₁ + a₀ := by
    have hd := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e a
    rw [hφ.peirceProjHalf_map_one_eq_zero hδ he, add_zero] at hd
    exact hd
  set y₁ := CommJordan.peirceProjOne R e y
  set y₂ := CommJordan.peirceProjHalf R e y
  set y₀ := CommJordan.peirceProjZero R e y
  have hy₁ : y₁ ∈ CommJordan.peirceOne R e := CommJordan.peirceProjOne_mem_peirceOne R he y
  have hy₂ : y₂ ∈ CommJordan.peirceHalf R e := CommJordan.peirceProjHalf_mem_peirceHalf R he y
  have hy₀ : y₀ ∈ CommJordan.peirceZero R e := CommJordan.peirceProjZero_mem_peirceZero R he y
  have h1 : e * (a * y₁) = a * (e * y₁) := by
    have hay : a * y₁ = a₁ * y₁ := by
      rw [ha, add_mul, mul_comm a₀ y₁,
        CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero R he hy₁ ha₀, add_zero]
    rw [hay, (CommJordan.mem_peirceOne_iff R).mp hy₁,
      (CommJordan.mem_peirceOne_iff R).mp (CommJordan.mul_mem_peirceOne R he ha₁ hy₁), ← hay]
  have h2 : e * (a * y₂) = a * (e * y₂) := by
    have hmem : a * y₂ ∈ CommJordan.peirceHalf R e := by
      rw [ha, add_mul]
      exact Submodule.add_mem _
        (by rw [mul_comm a₁ y₂]; exact CommJordan.mul_mem_peirceHalf_of_mem_peirceOne R he hy₂ ha₁)
        (by rw [mul_comm a₀ y₂]; exact CommJordan.mul_mem_peirceHalf_of_mem_peirceZero R he hy₂ ha₀)
    rw [(CommJordan.mem_peirceHalf_iff R).mp hmem, (CommJordan.mem_peirceHalf_iff R).mp hy₂,
      mul_smul_comm]
  have h0 : e * (a * y₀) = a * (e * y₀) := by
    have hay : a * y₀ = a₀ * y₀ := by
      rw [ha, add_mul,
        CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero R he ha₁ hy₀, zero_add]
    rw [hay, (CommJordan.mem_peirceZero_iff R).mp hy₀, mul_zero,
      (CommJordan.mem_peirceZero_iff R).mp (CommJordan.mul_mem_peirceZero R he ha₀ hy₀)]
  have hy : y = y₁ + y₂ + y₀ :=
    CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e y
  calc
    e * (a * y) = e * (a * (y₁ + y₂ + y₀)) := by rw [← hy]
    _ = e * (a * y₁) + e * (a * y₂) + e * (a * y₀) := by simp only [mul_add]
    _ = a * (e * y₁) + a * (e * y₂) + a * (e * y₀) := by rw [h1, h2, h0]
    _ = a * (e * (y₁ + y₂ + y₀)) := by simp only [mul_add]
    _ = a * (e * y) := by rw [← hy]

/-- In a commutative Jordan algebra `J` spanned over `R` by its idempotents, every `δ`-derivation
with `2 * δ = 1` is a centroid map. -/
theorem IsDeltaDerivation.isCentroidMap_of_span_idempotents [IsCommJordan J]
    {δ : R} (hδ : (2 : R) * δ = 1) (hspan : Submodule.span R {e : J | IsIdempotentElem e} = ⊤)
    {φ : J →ₗ[R] J} (hφ : IsDeltaDerivation δ φ) : IsCentroidMap φ := by
  have : IsScalarTower R J J :=
    ⟨fun r x y ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  let S : Submodule R J :=
    { carrier := {x : J | ∀ y : J, x * (φ 1 * y) = φ 1 * (x * y)}
      zero_mem' := fun y ↦ by simp
      add_mem' := fun {x₁ x₂} hx₁ hx₂ y ↦ by simp only [add_mul, mul_add, hx₁ y, hx₂ y]
      smul_mem' := fun r x hx y ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, hx y] }
  have hle : Submodule.span R {e : J | IsIdempotentElem e} ≤ S :=
    Submodule.span_le.mpr fun e he y ↦ hφ.mul_map_one_mul_eq_of_isIdempotentElem hδ he y
  have htop : S = ⊤ := eq_top_iff.mpr (hspan ▸ hle)
  have hcomm_assoc : ∀ x y : J, φ 1 * (x * y) = x * (φ 1 * y) := fun x y ↦ by
    have hx : x ∈ S := htop.symm ▸ Submodule.mem_top
    exact (hx y).symm
  rw [isCentroidMap_iff]
  intro x y
  rw [hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ (x * y),
    hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ x,
    hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ y]
  exact ⟨by rw [mul_comm x y, hcomm_assoc y x, mul_comm y (φ 1 * x)], hcomm_assoc x y⟩

end CommJordanPeirce

/-- Over any field `K`, a commutative Jordan `K`-algebra spanned by its idempotents has no
nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_of_span_idempotents {K J : Type*} [Field K]
    [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    (hspan : Submodule.span K {e : J | IsIdempotentElem e} = ⊤) :
    HasNoNontrivialDeltaDerivations K J := by
  by_cases h2 : (2 : K) = 0
  · exact hasNoNontrivialDeltaDerivations_of_two_eq_zero h2
  · rw [hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2]
    exact fun φ hφ ↦ hφ.isCentroidMap_of_span_idempotents (mul_inv_cancel₀ h2) hspan

section SymAlgMatrix

/-- Every symmetrized matrix algebra `(Matrix ι ι R)ˢʸᵐ` over a commutative ring `R` is spanned by
its idempotents (`E_{ii}` and `E_{ii} + E_{ij}`). -/
theorem span_isIdempotentElem_symAlg_matrix (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]
    [Invertible (2 : Matrix ι ι R)] :
    Submodule.span R {e : (Matrix ι ι R)ˢʸᵐ | IsIdempotentElem e} = ⊤ := by
  have hmem_idem : ∀ M : Matrix ι ι R, M * M = M →
      SymAlg.sym M ∈ Submodule.span R {e : (Matrix ι ι R)ˢʸᵐ | IsIdempotentElem e} := by
    intro M hM
    apply Submodule.subset_span
    change SymAlg.sym M * SymAlg.sym M = SymAlg.sym M
    exact SymAlg.unsym_injective (by rw [SymAlg.unsym_mul_self, SymAlg.unsym_sym, hM])
  have hsingle : ∀ i j : ι,
      SymAlg.sym (Matrix.single i j (1 : R)) ∈
        Submodule.span R {e : (Matrix ι ι R)ˢʸᵐ | IsIdempotentElem e} := by
    intro i j
    have hdiag : SymAlg.sym (Matrix.single i i (1 : R)) ∈
        Submodule.span R {e : (Matrix ι ι R)ˢʸᵐ | IsIdempotentElem e} :=
      hmem_idem _ (by rw [Matrix.single_mul_single_same, mul_one])
    by_cases hij : i = j
    · subst hij; exact hdiag
    · have hsum_idem :
          (Matrix.single i i (1 : R) + Matrix.single i j (1 : R)) *
            (Matrix.single i i (1 : R) + Matrix.single i j (1 : R)) =
          Matrix.single i i (1 : R) + Matrix.single i j (1 : R) := by
        simp only [add_mul, mul_add, Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne (1 : R) i j i (Ne.symm hij) (1 : R), mul_one, add_zero]
      have hsub := Submodule.sub_mem _ (hmem_idem _ hsum_idem) hdiag
      simpa only [← SymAlg.sym_sub, add_sub_cancel_left] using hsub
  rw [eq_top_iff]
  intro x _
  have hx : SymAlg.unsym x = ∑ i : ι, ∑ j : ι, SymAlg.unsym x i j • Matrix.single i j (1 : R) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (SymAlg.unsym x)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  let unsymHom : (Matrix ι ι R)ˢʸᵐ →+ Matrix ι ι R :=
    ⟨⟨SymAlg.unsym, SymAlg.unsym_zero⟩, SymAlg.unsym_add⟩
  have hx_sym : x = ∑ i : ι, ∑ j : ι,
      (SymAlg.unsym x i j) • SymAlg.sym (Matrix.single i j (1 : R)) := by
    apply SymAlg.unsym_injective
    have h1 : SymAlg.unsym (∑ i : ι, ∑ j : ι,
        (SymAlg.unsym x i j) • SymAlg.sym (Matrix.single i j (1 : R))) =
        ∑ i : ι, ∑ j : ι, SymAlg.unsym x i j • Matrix.single i j (1 : R) := by
      change unsymHom (∑ i : ι, ∑ j : ι,
        (SymAlg.unsym x i j) • SymAlg.sym (Matrix.single i j (1 : R))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change SymAlg.unsym ((SymAlg.unsym x i j) • SymAlg.sym (Matrix.single i j (1 : R))) = _
      rw [SymAlg.unsym_smul, SymAlg.unsym_sym]
    rw [h1, ← hx]
  rw [hx_sym]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hsingle i j)

/-- Over any field `K` with `2` invertible in `Matrix ι ι K`, the symmetrized matrix Jordan
algebra `(Matrix ι ι K)ˢʸᵐ` has no nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_symAlg_matrix (K ι : Type*) [Field K] [Fintype ι]
    [DecidableEq ι] [Invertible (2 : Matrix ι ι K)] :
    HasNoNontrivialDeltaDerivations K (Matrix ι ι K)ˢʸᵐ :=
  hasNoNontrivialDeltaDerivations_of_span_idempotents (span_isIdempotentElem_symAlg_matrix K ι)

end SymAlgMatrix

section SpinFactor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} [Fact B.IsSymm]

/-- Over a field `K` with `2 * δ = 1`, every `δ`-derivation of
`PaperLib.CommJordan.SpinFactor B` (for a
symmetric left-separating bilinear form `B` on a vector space `V` of arbitrary dimension) is a
centroid map. -/
theorem IsDeltaDerivation.isCentroidMap_spinFactor (hsep : B.SeparatingLeft)
    {δ : K} (hδ : (2 : K) * δ = 1)
    {φ : PaperLib.CommJordan.SpinFactor B →ₗ[K] PaperLib.CommJordan.SpinFactor B}
    (hφ : IsDeltaDerivation δ φ) :
    IsCentroidMap φ := by
  set a : PaperLib.CommJordan.SpinFactor B := φ 1
  have hvec : ∀ u w : V, (2 * B u w) • a.vec = B a.vec u • w + B a.vec w • u := by
    intro u w
    have h := congrArg PaperLib.CommJordan.SpinFactor.vec
      (hφ.two_smul_map_one_mul_mul hδ ⟨0, u⟩ ⟨0, w⟩)
    simpa only [PaperLib.CommJordan.SpinFactor.smul_vec, PaperLib.CommJordan.SpinFactor.mul_vec,
      PaperLib.CommJordan.SpinFactor.mul_scalar, PaperLib.CommJordan.SpinFactor.add_vec,
      mul_zero, zero_mul,
      zero_add, smul_zero, zero_smul, add_zero, smul_smul] using h
  have hbilin : ∀ u w : V, B u w • a.vec = B a.vec u • w := by
    intro u w
    by_cases hv : a.vec = 0
    · simp [hv]
    · have hrel : ∀ z : V, B a.vec z • a.vec = B a.vec a.vec • z := by
        intro z
        have hz := hvec a.vec z
        rw [two_mul, add_smul] at hz
        exact eq_of_sub_eq_zero (by linear_combination (norm := abel) hz)
      by_cases hvv : B a.vec a.vec = 0
      · exfalso
        apply hv
        refine hsep a.vec fun z ↦ ?_
        have hz := hrel z
        rw [hvv, zero_smul, smul_eq_zero] at hz
        exact hz.resolve_right hv
      · have hscaled : B a.vec a.vec • (B u w • a.vec) = B a.vec a.vec • (B a.vec u • w) := by
          calc
            B a.vec a.vec • (B u w • a.vec) = (B a.vec a.vec * B u w) • a.vec := by
              rw [smul_smul]
            _ = B (B a.vec a.vec • u) w • a.vec := by
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            _ = B (B a.vec u • a.vec) w • a.vec := by rw [← hrel u]
            _ = (B a.vec u * B a.vec w) • a.vec := by
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            _ = B a.vec u • (B a.vec w • a.vec) := by rw [smul_smul]
            _ = B a.vec u • (B a.vec a.vec • w) := by rw [hrel w]
            _ = B a.vec a.vec • (B a.vec u • w) := smul_comm _ _ _
        have hcancel := congrArg ((B a.vec a.vec)⁻¹ • ·) hscaled
        simpa only [smul_smul, inv_mul_cancel_left₀ hvv] using hcancel
  have hleft : ∀ x y : PaperLib.CommJordan.SpinFactor B, a * (x * y) = a * x * y := by
    intro x y
    refine PaperLib.CommJordan.SpinFactor.ext ?_ ?_
    · simp only [PaperLib.CommJordan.SpinFactor.mul_scalar,
        PaperLib.CommJordan.SpinFactor.mul_vec, map_add,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [PaperLib.CommJordan.SpinFactor.mul_vec,
        PaperLib.CommJordan.SpinFactor.mul_scalar, add_smul,
        smul_add, smul_smul]
      rw [hbilin x.vec y.vec]
      module
  rw [isCentroidMap_iff]
  intro x y
  rw [hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ (x * y),
    hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ x,
    hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ y]
  exact ⟨hleft x y, by rw [mul_comm x y, hleft y x, mul_comm (a * y) x]⟩

/-- Over any field `K` (of arbitrary characteristic), the quadratic spin factor
`PaperLib.CommJordan.SpinFactor B` associated to a symmetric left-separating bilinear form `B`
on a vector
space `V` of arbitrary dimension has no nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_spinFactor (hsep : B.SeparatingLeft) :
    HasNoNontrivialDeltaDerivations K (PaperLib.CommJordan.SpinFactor B) := by
  by_cases h2 : (2 : K) = 0
  · exact hasNoNontrivialDeltaDerivations_of_two_eq_zero h2
  · rw [hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2]
    exact fun φ hφ ↦ hφ.isCentroidMap_spinFactor hsep (mul_inv_cancel₀ h2)

end SpinFactor

/-! ### 3. Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `ℚ` has no nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_rat : HasNoNontrivialDeltaDerivations ℚ ℚ :=
  hasNoNontrivialDeltaDerivations_of_ring

/-- Positive witness: the quadratic spin factor
`PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)`
has no nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_spinFactor_dotBilin_rat :
    HasNoNontrivialDeltaDerivations ℚ
      (PaperLib.CommJordan.SpinFactor (PaperLib.CommJordan.dotBilin ℚ)) :=
  let _ : Fact (PaperLib.CommJordan.dotBilin ℚ).IsSymm := ⟨PaperLib.CommJordan.dotBilin_isSymm ℚ⟩
  hasNoNontrivialDeltaDerivations_spinFactor (PaperLib.CommJordan.dotBilin_separatingLeft ℚ)

/-- Positive witness: Zorn's split octonion algebra `TauCeti.Octonion ℚ` has no nontrivial
`δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_octonion_rat :
    HasNoNontrivialDeltaDerivations ℚ (TauCeti.Octonion ℚ) :=
  hasNoNontrivialDeltaDerivations_of_isAlternative (by norm_num)

/-- Positive witness: the symmetrized `n × n` matrix Jordan algebra over `ℚ` has no nontrivial
`δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_symAlg_matrix_rat (n : ℕ)
    [Invertible (2 : Matrix (Fin n) (Fin n) ℚ)] :
    HasNoNontrivialDeltaDerivations ℚ (Matrix (Fin n) (Fin n) ℚ)ˢʸᵐ :=
  hasNoNontrivialDeltaDerivations_symAlg_matrix ℚ (Fin n)

/-- Diagonal linear endomorphism `⟨a₁, a₂⟩ ↦ ⟨a₁, (-2) * a₂⟩` on `NonAltRing R`, providing an
explicit nontrivial `(-1)`-derivation whenever `2 ≠ 0` and `3 ≠ 0` in `R`. -/
def nonAltDeltaMap (R : Type*) [CommRing R] : NonAltRing R →ₗ[R] NonAltRing R where
  toFun x := ⟨x.fst, (-2 : R) * x.snd⟩
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by
    ext
    · simp
    · simp only [NonAltRing.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

/-- Pointwise formula for `NonAssocRing.nonAltDeltaMap`. -/
theorem nonAltDeltaMap_def (R : Type*) [CommRing R] (x : NonAltRing R) :
    nonAltDeltaMap R x = ⟨x.fst, (-2 : R) * x.snd⟩ := by rfl

/-- First coordinate of `nonAltDeltaMap R x`. -/
@[simp, grind =]
theorem nonAltDeltaMap_apply_fst {R : Type*} [CommRing R] (x : NonAltRing R) :
    (nonAltDeltaMap R x).fst = x.fst := by rfl

/-- Second coordinate of `nonAltDeltaMap R x`. -/
@[simp, grind =]
theorem nonAltDeltaMap_apply_snd {R : Type*} [CommRing R] (x : NonAltRing R) :
    (nonAltDeltaMap R x).snd = (-2 : R) * x.snd := by rfl

/-- `nonAltDeltaMap R` is a `(-1)`-derivation of `NonAltRing R` over any commutative ring `R`. -/
theorem isDeltaDerivation_nonAltDeltaMap (R : Type*) [CommRing R] :
    IsDeltaDerivation (-1 : R) (nonAltDeltaMap R) := by
  rw [isDeltaDerivation_iff]
  intro x y
  ext
  · simp only [nonAltDeltaMap_apply_fst, NonAltRing.mul_fst, NonAltRing.smul_fst,
      NonAltRing.add_fst, nonAltDeltaMap_apply_snd, smul_eq_mul]
    ring
  · simp

/-- Over any commutative ring `R` with `(3 : R) ≠ 0`, `nonAltDeltaMap R` is not a centroid map. -/
theorem not_isCentroidMap_nonAltDeltaMap {R : Type*} [CommRing R] (h3 : (3 : R) ≠ 0) :
    ¬ IsCentroidMap (nonAltDeltaMap R) := by
  intro h
  have h1 := congrArg NonAltRing.fst (h.map_mul_left ⟨1, 0⟩ ⟨0, 1⟩)
  simp only [nonAltDeltaMap_apply_fst, NonAltRing.mul_fst, nonAltDeltaMap_apply_snd, mul_one,
    one_mul] at h1
  apply h3
  have : (3 : R) = 1 - (-2 : R) := by ring
  rw [this, sub_eq_zero]
  exact h1

/-- Over any commutative ring `R` with `(2 : R) ≠ 0` and `(3 : R) ≠ 0`, `nonAltDeltaMap R` is a
nontrivial `(-1)`-derivation of `NonAltRing R`. -/
theorem isNontrivialDeltaDerivation_nonAltDeltaMap {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    IsNontrivialDeltaDerivation (-1 : R) (nonAltDeltaMap R) := by
  have h10 : (1 : R) ≠ 0 := fun h1 ↦ h2 (by rw [← one_add_one_eq_two, h1, add_zero])
  rw [isNontrivialDeltaDerivation_iff]
  refine ⟨isDeltaDerivation_nonAltDeltaMap R, ?_, neg_ne_zero.mpr h10, ?_,
    not_isCentroidMap_nonAltDeltaMap h3⟩
  · intro h0
    have hf := congrArg NonAltRing.fst (DFunLike.congr_fun h0 ⟨1, 0⟩)
    simp only [nonAltDeltaMap_apply_fst, LinearMap.zero_apply, NonAltRing.zero_fst] at hf
    exact h10 hf
  · intro heq
    apply h2
    have : (2 : R) = 1 - (-1 : R) := by ring
    rw [this, sub_eq_zero]
    exact heq.symm

/-- Negative witness: whenever `(2 : R) ≠ 0` and `(3 : R) ≠ 0`, `NonAltRing R` fails
`HasNoNontrivialDeltaDerivations`. -/
theorem not_hasNoNontrivialDeltaDerivations_nonAltRing {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    ¬ HasNoNontrivialDeltaDerivations R (NonAltRing R) :=
  fun h ↦ hasNoNontrivialDeltaDerivations_iff.mp h (-1 : R) (nonAltDeltaMap R)
    (isNontrivialDeltaDerivation_nonAltDeltaMap h2 h3)

/-- Concrete separation over `ℤ`: `NonAltRing ℤ` admits a nontrivial `(-1)`-derivation. -/
theorem exists_isNontrivialDeltaDerivation_nonAltRing_int :
    ∃ (δ : ℤ) (φ : NonAltRing ℤ →ₗ[ℤ] NonAltRing ℤ), IsNontrivialDeltaDerivation δ φ :=
  ⟨-1, nonAltDeltaMap ℤ, isNontrivialDeltaDerivation_nonAltDeltaMap (by decide) (by decide)⟩

/-- Concrete separation over `ℚ`: `NonAltRing ℚ` does not satisfy
`HasNoNontrivialDeltaDerivations`. -/
theorem not_hasNoNontrivialDeltaDerivations_nonAltRing_rat :
    ¬ HasNoNontrivialDeltaDerivations ℚ (NonAltRing ℚ) :=
  not_hasNoNontrivialDeltaDerivations_nonAltRing (by norm_num) (by norm_num)

/-- Negative witness for `commCenter`: over any nontrivial commutative ring `R`, `⟨1, 0⟩` does not
belong to `commCenter R (NonAltRing R)`. -/
theorem not_mem_commCenter_nonAltRing {R : Type*} [CommRing R] [Nontrivial R] :
    (⟨1, 0⟩ : NonAltRing R) ∉ commCenter R (NonAltRing R) := by
  intro hc
  have h := congrArg NonAltRing.fst (mem_commCenter_iff.mp hc ⟨0, 1⟩)
  simp only [NonAltRing.mul_fst, mul_one, mul_zero] at h
  exact one_ne_zero h

end Witnesses

end NonAssocRing

end
