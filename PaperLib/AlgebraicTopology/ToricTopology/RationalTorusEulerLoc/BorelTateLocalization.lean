module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.TorusSubgroupIsotropy.TorusIsotropyLattice
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.Submonoid.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.Module

/-!
# Rational Borel Rings, Multiplicative Euler Localizations, and the Hasse–Tate Fracture Square

This module develops the rational equivariant Borel coefficient rings, inflation homomorphisms,
essential-character Euler multiplicative sets, product rings over finite subgroups, localized
Tate rings, and the Hasse–Tate pullback fracture square for compact tori `T^r = (ℝ / ℤ)^r`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.quotientCharacterSpace` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.RationalBorelRing`: the rationalized character
  space
  `X^*(T^r / H) ⊗_ℤ ℚ` and the rational Borel cohomology ring
  `R_H = H^*(B(T^r / H); ℚ) = Sym_ℚ(X^*(T^r / H) ⊗_ℤ ℚ)` (with characters in cohomological
  degree `-2`).
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelEulerClass` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelInflation`: Euler classes `c(χ) ∈ R_H` and
  functorial inflation maps `R_L →ₐ[ℚ] R_K` for `K ≤ L`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.essentialEulerSubmonoid` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.relativeEulerSubmonoid`: Greenlees's
  multiplicatively
  closed sets `ℰ_K = {∏ c(α) | ker α ≱ K}` of `K`-essential Euler classes.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.FiniteSubgroupBorelProduct`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.ConnectedComponentBorelProduct`, and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.CircleBorelProduct`: the full product rings
  `𝒪_ℱ = ∏_{dim K = 0} R_K`, `𝒪_{ℱ/H} = ∏_{K⁰ = H} R_K`, and `∏_{n ≥ 1} ℚ[c_n]` in rank `1`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleEulerSubmonoid` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.CircleTateRing`: the rank-`1` Euler
  multiplicative set
  and localized Tate ring `t_ℱ = ℰ_1⁻¹ 𝒪_ℱ`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.HasseTatePullback`: the Hasse–Tate pullback
  fracture
  reconstruction `N ×_{t_ℱ ⊗ V} V` from Borel completion and geometric fixed points.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.rationalBorelRing_quotientTorus_polyRing`:
  `R_H ≃ₐ[ℚ] MvPolynomial (Fin H.codim) ℚ`, establishing `IsDomain` and `IsNoetherianRing`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.multiplicativeEulerSet_essentialForK`:
  characterization, zero-avoidance, and monotonicity of the `K`-essential Euler submonoid `ℰ_K`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.finiteSubgroupBorelProductOneEquiv`:
  canonical `ℚ`-algebra isomorphism `𝒪_ℱ(T^1) ≃ₐ[ℚ] ∏_{n ≥ 1} ℚ[c_n]`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleBorelToTate_injective` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.circleTate_component_eventually_regular`:
  injectivity of `𝒪_ℱ → t_ℱ` and the restricted-product (finite-pole) structure of `t_ℱ`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.hasseTatePullback_universal`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.hasseTate_mayerVietoris_exact`, and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.hasseTatePullbackSphereEquivRat`:
  universal pullback property, Mayer–Vietoris exactness, and sphere `S⁰` fracture reconstruction.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy I: Calculating groups of
  `G`-equivariant homotopy classes*, J. Pure Appl. Algebra 212 (2008), 72–98.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct

public section

/-! ### Rational Borel Rings `R_H = H^*(B(T^r / H); ℚ)` and Inflation Maps -/

/-- Canonical embedding `χ ↦ (χ(i) : ℚ)` of the integral character lattice into `ℚ^r`. -/
def characterToRatVec {r : ℕ} (χ : CharacterLattice r) : Fin r → ℚ :=
  fun i ↦ (χ i : ℚ)

theorem characterToRatVec_def {r : ℕ} (χ : CharacterLattice r) :
    characterToRatVec χ = fun i ↦ (χ i : ℚ) := by rfl

@[simp] theorem characterToRatVec_zero (r : ℕ) :
    characterToRatVec (0 : CharacterLattice r) = 0 := by ext i; simp [characterToRatVec_def]

@[simp] theorem characterToRatVec_add {r : ℕ} (χ₁ χ₂ : CharacterLattice r) :
    characterToRatVec (χ₁ + χ₂) = characterToRatVec χ₁ + characterToRatVec χ₂ := by
  ext i; simp [characterToRatVec_def]

@[simp] theorem characterToRatVec_neg {r : ℕ} (χ : CharacterLattice r) :
    characterToRatVec (-χ) = -characterToRatVec χ := by
  ext i; simp [characterToRatVec_def]

theorem characterToRatVec_injective (r : ℕ) :
    Function.Injective (characterToRatVec (r := r)) := by
  intro χ₁ χ₂ h; ext i; exact Int.cast_injective (congr_fun h i)

/-- The rationalized character vector space `X^*(T^r / H) ⊗_ℤ ℚ ⊆ ℚ^r` of the quotient torus
`T^r / H`, realized via Pontryagin duality as `latticeRatSpan r (characterAnnihilator r H)`. -/
def quotientCharacterSpace {r : ℕ} (H : ClosedTorusSubgroup r) : Submodule ℚ (Fin r → ℚ) :=
  latticeRatSpan r (characterAnnihilator r H.subgroup)

theorem quotientCharacterSpace_def {r : ℕ} (H : ClosedTorusSubgroup r) :
    quotientCharacterSpace H = latticeRatSpan r (characterAnnihilator r H.subgroup) := by rfl

@[simp] theorem finrank_quotientCharacterSpace {r : ℕ} (H : ClosedTorusSubgroup r) :
    Module.finrank ℚ (quotientCharacterSpace H) = H.codim := by
  rw [quotientCharacterSpace_def, ClosedTorusSubgroup.codim_def, latticeRank_def]

theorem quotientCharacterSpace_anti {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L) :
    quotientCharacterSpace L ≤ quotientCharacterSpace K :=
  latticeRatSpan_mono (characterAnnihilator_anti h)

@[simp] theorem quotientCharacterSpace_identityComponent {r : ℕ} (H : ClosedTorusSubgroup r) :
    quotientCharacterSpace H.identityComponent = quotientCharacterSpace H := by
  rw [quotientCharacterSpace_def, ClosedTorusSubgroup.characterAnnihilator_identityComponent,
    latticeRatSpan_latticeSaturation, quotientCharacterSpace_def]

@[simp] theorem quotientCharacterSpace_bot {r : ℕ} :
    quotientCharacterSpace (⊥ : ClosedTorusSubgroup r) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin r, v i • characterToRatVec (Pi.single i (1 : ℤ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, characterToRatVec_def]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hv, quotientCharacterSpace_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (mem_latticeRatSpan_of_mem (by simp))

/-- The rational Borel cohomology ring `R_H = H^*(B(T^r / H); ℚ) = Sym_ℚ(X^*(T^r / H) ⊗_ℤ ℚ)`,
with linear generators placed in cohomological (homological) grading `-2`. -/
abbrev RationalBorelRing {r : ℕ} (H : ClosedTorusSubgroup r) : Type :=
  SymmetricAlgebra ℚ (quotientCharacterSpace H)

/-- Homological degree `-2d` attached to symmetric polynomial degree `d` in `H^*(B(T^r/H); ℚ)`. -/
def borelCohomologicalDegree (d : ℕ) : ℤ := -2 * (d : ℤ)

@[simp] theorem borelCohomologicalDegree_zero : borelCohomologicalDegree 0 = 0 := by rfl

@[simp] theorem borelCohomologicalDegree_one : borelCohomologicalDegree 1 = -2 := by rfl

@[simp] theorem borelCohomologicalDegree_add (d₁ d₂ : ℕ) :
    borelCohomologicalDegree (d₁ + d₂) =
      borelCohomologicalDegree d₁ + borelCohomologicalDegree d₂ := by
  simp [borelCohomologicalDegree]; ring

/-- The Borel Euler class `c(χ) ∈ R_H` of a character `χ ∈ H^⊥ = X^*(T^r / H)`. -/
def borelEulerClass {r : ℕ} (H : ClosedTorusSubgroup r) (χ : CharacterLattice r)
    (hχ : χ ∈ characterAnnihilator r H.subgroup) : RationalBorelRing H :=
  SymmetricAlgebra.ι ℚ _ ⟨characterToRatVec χ, mem_latticeRatSpan_of_mem hχ⟩

theorem mem_quotientCharacterSpace_of_mem {r : ℕ} {H : ClosedTorusSubgroup r}
    {χ : CharacterLattice r} (hχ : χ ∈ characterAnnihilator r H.subgroup) :
    characterToRatVec χ ∈ quotientCharacterSpace H := by
  rw [quotientCharacterSpace_def, characterToRatVec_def]
  exact mem_latticeRatSpan_of_mem hχ

theorem borelEulerClass_def {r : ℕ} (H : ClosedTorusSubgroup r) (χ : CharacterLattice r)
    (hχ : χ ∈ characterAnnihilator r H.subgroup) :
    borelEulerClass H χ hχ =
      SymmetricAlgebra.ι ℚ _ ⟨characterToRatVec χ, mem_quotientCharacterSpace_of_mem hχ⟩ := by rfl

/-- The global Borel Euler class `c(χ) ∈ R_⊥ = H^*(BT^r; ℚ)` of any character `χ ∈ X^*(T^r)`. -/
def borelEulerClassBot {r : ℕ} (χ : CharacterLattice r) :
    RationalBorelRing (⊥ : ClosedTorusSubgroup r) :=
  borelEulerClass (⊥ : ClosedTorusSubgroup r) χ (by simp)

theorem borelEulerClassBot_def {r : ℕ} (χ : CharacterLattice r) :
    borelEulerClassBot χ = borelEulerClass (⊥ : ClosedTorusSubgroup r) χ (by simp) := by rfl

theorem borelEulerClass_zero {r : ℕ} (H : ClosedTorusSubgroup r) :
    borelEulerClass H 0 (characterAnnihilator r H.subgroup).zero_mem = 0 := by
  unfold borelEulerClass
  have h0 : (⟨characterToRatVec (0 : CharacterLattice r),
      mem_latticeRatSpan_of_mem (characterAnnihilator r H.subgroup).zero_mem⟩ :
      quotientCharacterSpace H) = 0 := Subtype.ext (characterToRatVec_zero r)
  rw [h0, map_zero]

theorem borelEulerClass_add {r : ℕ} (H : ClosedTorusSubgroup r) {χ₁ χ₂ : CharacterLattice r}
    (h₁ : χ₁ ∈ characterAnnihilator r H.subgroup) (h₂ : χ₂ ∈ characterAnnihilator r H.subgroup) :
    borelEulerClass H (χ₁ + χ₂) ((characterAnnihilator r H.subgroup).add_mem h₁ h₂) =
      borelEulerClass H χ₁ h₁ + borelEulerClass H χ₂ h₂ := by
  unfold borelEulerClass
  rw [← map_add]
  congr 1; apply Subtype.ext; exact characterToRatVec_add χ₁ χ₂

/-- Explicit `ℚ`-algebra isomorphism `R_H ≃ₐ[ℚ] MvPolynomial (Fin H.codim) ℚ` chosen via a
canonical `ℚ`-basis of `X^*(T^r / H) ⊗_ℤ ℚ`. -/
noncomputable def rationalBorelRingEquivMvPolynomial {r : ℕ} (H : ClosedTorusSubgroup r) :
    RationalBorelRing H ≃ₐ[ℚ] MvPolynomial (Fin H.codim) ℚ :=
  (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℚ (quotientCharacterSpace H))).trans
    (MvPolynomial.renameEquiv ℚ (finCongr (finrank_quotientCharacterSpace H)))

/-- **Polynomial-ring structure of rational Borel rings `R_H = H^*(B(T^r / H); ℚ)`**:
For every closed subgroup `H ≤ T^r`, `R_H` is `ℚ`-algebra isomorphic to the polynomial ring
`ℚ[c_1, …, c_{codim H}]`, and is therefore a Noetherian integral domain. -/
theorem rationalBorelRing_quotientTorus_polyRing {r : ℕ} (H : ClosedTorusSubgroup r) :
    Nonempty (RationalBorelRing H ≃ₐ[ℚ] MvPolynomial (Fin H.codim) ℚ) ∧
      IsDomain (RationalBorelRing H) ∧ IsNoetherianRing (RationalBorelRing H) := by
  let e := rationalBorelRingEquivMvPolynomial H
  have hdom : IsDomain (RationalBorelRing H) := inferInstance
  have hnoeth : IsNoetherianRing (RationalBorelRing H) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin H.codim) ℚ) e.symm.toRingEquiv
  exact ⟨⟨e⟩, hdom, hnoeth⟩

/-- The Borel Euler class `c(χ) ∈ R_H` vanishes if and only if `χ = 0`. -/
theorem borelEulerClass_eq_zero_iff {r : ℕ} (H : ClosedTorusSubgroup r) {χ : CharacterLattice r}
    (hχ : χ ∈ characterAnnihilator r H.subgroup) :
    borelEulerClass H χ hχ = 0 ↔ χ = 0 := by
  constructor
  · intro h0
    let b := Module.finBasis ℚ (quotientCharacterSpace H)
    have he := congrArg (SymmetricAlgebra.equivMvPolynomial b) h0
    rw [map_zero] at he
    set v : quotientCharacterSpace H := ⟨characterToRatVec χ, mem_latticeRatSpan_of_mem hχ⟩
    have hv_sum : v = ∑ i, (b.repr v i) • b i := (b.sum_repr v).symm
    have hv0 : v = 0 := by
      have hlin : SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι ℚ _ v) =
          ∑ i, (b.repr v i) • MvPolynomial.X i := by
        conv_lhs => rw [hv_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply]
      rw [borelEulerClass] at he
      rw [hlin] at he
      have hcoeff : ∀ i, b.repr v i = 0 := fun i ↦ by
        have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single i 1)) he
        simp only [map_zero, map_sum, MvPolynomial.coeffAddMonoidHom_apply,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul] at hc
        rw [Finset.sum_eq_single i] at hc
        · simpa using hc
        · intro j _ hji
          have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun hEq ↦
            hji (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) hEq)
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hv_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, zero_smul]
    exact characterToRatVec_injective r (by simpa [v] using congrArg Subtype.val hv0)
  · rintro rfl; exact borelEulerClass_zero H

theorem borelEulerClass_ne_zero {r : ℕ} (H : ClosedTorusSubgroup r) {χ : CharacterLattice r}
    (hχ : χ ∈ characterAnnihilator r H.subgroup) (hne : χ ≠ 0) :
    borelEulerClass H χ hχ ≠ 0 :=
  mt (borelEulerClass_eq_zero_iff H hχ).mp hne

/-- For `H = ⊤` (`T^r / T^r = 1`), `R_⊤ ≃ₐ[ℚ] ℚ`. -/
noncomputable def rationalBorelRingTopEquivRat (r : ℕ) :
    RationalBorelRing (⊤ : ClosedTorusSubgroup r) ≃ₐ[ℚ] ℚ :=
  (rationalBorelRingEquivMvPolynomial (⊤ : ClosedTorusSubgroup r)).trans
    (have : IsEmpty (Fin (⊤ : ClosedTorusSubgroup r).codim) := by
       rw [ClosedTorusSubgroup.codim_top]; infer_instance
     MvPolynomial.isEmptyAlgEquiv ℚ _)

/-- For `r = 1` and any finite (dimension-`0`) closed subgroup `K ≤ T^1`, `R_K ≃ₐ[ℚ] ℚ[X]`. -/
noncomputable def rationalBorelRingDimZeroOneEquivPoly (K : ClosedTorusSubgroup 1)
    (hdim : K.dim = 0) : RationalBorelRing K ≃ₐ[ℚ] Polynomial ℚ :=
  have hcodim : K.codim = 1 := by have h := K.dim_add_codim; omega
  (rationalBorelRingEquivMvPolynomial K).trans
    ((MvPolynomial.renameEquiv ℚ (finCongr hcodim)).trans (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)))

/-- Functorial inflation map `R_L →ₐ[ℚ] R_K` induced by an inclusion `K ≤ L` of closed subgroups
of `T^r` (dually `L^⊥ ≤ K^⊥`). -/
def borelInflation {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L) :
    RationalBorelRing L →ₐ[ℚ] RationalBorelRing K :=
  SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι ℚ (quotientCharacterSpace K)).comp
      (Submodule.inclusion (quotientCharacterSpace_anti h)))

@[simp] theorem borelInflation_refl {r : ℕ} (K : ClosedTorusSubgroup r) :
    borelInflation (le_refl K) = AlgHom.id ℚ (RationalBorelRing K) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun x ↦ ?_
  simp [borelInflation]; rfl

theorem borelInflation_comp {r : ℕ} {K L M : ClosedTorusSubgroup r} (h₁ : K ≤ L) (h₂ : L ≤ M) :
    (borelInflation h₁).comp (borelInflation h₂) = borelInflation (le_trans h₁ h₂) := by
  apply SymmetricAlgebra.algHom_ext
  ext x
  simp [borelInflation]; rfl

@[simp] theorem borelInflation_eulerClass {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L)
    {χ : CharacterLattice r} (hχ : χ ∈ characterAnnihilator r L.subgroup) :
    borelInflation h (borelEulerClass L χ hχ) =
      borelEulerClass K χ (characterAnnihilator_anti h hχ) := by
  simp [borelInflation, borelEulerClass]; rfl

/-- Every inflation homomorphism `R_L →ₐ[ℚ] R_K` for `K ≤ L` is injective. -/
theorem borelInflation_injective {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L) :
    Function.Injective (borelInflation h) := by
  have hle : quotientCharacterSpace L ≤ quotientCharacterSpace K := quotientCharacterSpace_anti h
  have hker : LinearMap.ker (Submodule.inclusion hle) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hle)
  obtain ⟨rMap, hr⟩ := (Submodule.inclusion hle).exists_leftInverse_of_injective hker
  have hcomp : (SymmetricAlgebra.lift
      ((SymmetricAlgebra.ι ℚ (quotientCharacterSpace L)).comp rMap)).comp
      (borelInflation h) = AlgHom.id ℚ (RationalBorelRing L) := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, LinearMap.coe_ofClass, AlgHom.coe_comp,
      Function.comp_apply, AlgHom.coe_id, id_eq, borelInflation,
      SymmetricAlgebra.lift_ι_apply, Submodule.inclusion_apply]
    congr 1
    exact LinearMap.congr_fun hr x
  exact Function.LeftInverse.injective fun x ↦ by
    simpa [AlgHom.comp_apply] using congrArg (fun f ↦ f x) hcomp

/-! ### Essential Characters and Multiplicative Euler-Class Sets `ℰ_K` -/

/-- A character `χ ∈ X^*(T^r)` is `K`-essential if `K ≰ ker χ` (i.e. `χ ∉ K^⊥`). -/
def IsEssentialCharacter {r : ℕ} (K : ClosedTorusSubgroup r) (χ : CharacterLattice r) : Prop :=
  χ ∉ characterAnnihilator r K.subgroup

theorem isEssentialCharacter_def {r : ℕ} (K : ClosedTorusSubgroup r) (χ : CharacterLattice r) :
    IsEssentialCharacter K χ = (χ ∉ characterAnnihilator r K.subgroup) := by rfl

theorem isEssentialCharacter_iff_exists_ne_zero {r : ℕ} {K : ClosedTorusSubgroup r}
    {χ : CharacterLattice r} :
    IsEssentialCharacter K χ ↔ ∃ t ∈ K.subgroup, torusCharacterPairing r χ t ≠ 0 := by
  rw [isEssentialCharacter_def, mem_characterAnnihilator_iff]; push Not; rfl

theorem isEssentialCharacter_ne_zero {r : ℕ} {K : ClosedTorusSubgroup r} {χ : CharacterLattice r}
    (h : IsEssentialCharacter K χ) : χ ≠ 0 := by
  rintro rfl; exact h (characterAnnihilator r K.subgroup).zero_mem

theorem isEssentialCharacter_mono {r : ℕ} {K₁ K₂ : ClosedTorusSubgroup r} (hle : K₁ ≤ K₂)
    {χ : CharacterLattice r} (h : IsEssentialCharacter K₁ χ) : IsEssentialCharacter K₂ χ :=
  fun hmem ↦ h (characterAnnihilator_anti hle hmem)

/-- Greenlees's multiplicatively closed set `ℰ_K ⊆ R_⊥ = H^*(BT^r; ℚ)` generated by the Euler
classes `c(χ)` of all `K`-essential characters `χ ∉ K^⊥`. -/
def essentialEulerSubmonoid {r : ℕ} (K : ClosedTorusSubgroup r) :
    Submonoid (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) :=
  Submonoid.closure { x | ∃ χ : CharacterLattice r,
    IsEssentialCharacter K χ ∧ x = borelEulerClassBot χ }

theorem essentialEulerSubmonoid_def {r : ℕ} (K : ClosedTorusSubgroup r) :
    essentialEulerSubmonoid K = Submonoid.closure { x | ∃ χ : CharacterLattice r,
      IsEssentialCharacter K χ ∧ x = borelEulerClassBot χ } := by rfl

theorem borelEulerClassBot_mem_essentialEulerSubmonoid {r : ℕ} {K : ClosedTorusSubgroup r}
    {χ : CharacterLattice r} (hχ : IsEssentialCharacter K χ) :
    borelEulerClassBot χ ∈ essentialEulerSubmonoid K :=
  Submonoid.subset_closure ⟨χ, hχ, rfl⟩

/-- Relative Euler-class submonoid `ℰ_{L/K} ⊆ R_K = H^*(B(T^r/K); ℚ)` for `K ≤ L`, generated by
Euler classes `c(χ)` of characters `χ ∈ K^⊥` that are `L`-essential (`χ ∉ L^⊥`). -/
def relativeEulerSubmonoid {r : ℕ} {K L : ClosedTorusSubgroup r} (_ : K ≤ L) :
    Submonoid (RationalBorelRing K) :=
  Submonoid.closure { x | ∃ (χ : CharacterLattice r) (hχ : χ ∈ characterAnnihilator r K.subgroup),
    IsEssentialCharacter L χ ∧ x = borelEulerClass K χ hχ }

theorem zero_notMem_relativeEulerSubmonoid {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L) :
    (0 : RationalBorelRing K) ∉ relativeEulerSubmonoid h := by
  have hle : relativeEulerSubmonoid h ≤ nonZeroDivisors (RationalBorelRing K) := by
    rw [relativeEulerSubmonoid, Submonoid.closure_le]
    rintro _ ⟨χ, hχ, hess, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero]
    exact borelEulerClass_ne_zero K hχ (isEssentialCharacter_ne_zero hess)
  intro h0
  exact (mem_nonZeroDivisors_iff_ne_zero.mp (hle h0)) rfl

/-- **Characterization of the `K`-essential multiplicative Euler set `ℰ_K`**:
For every closed subgroup `K ≤ T^r`, `ℰ_K ⊆ R_⊥` avoids `0`, contains the Euler class `c(χ)` of
every character nontrivial on `K`, is monotone in `K`, and collapses to `{1}` for `K = ⊥`. -/
theorem multiplicativeEulerSet_essentialForK {r : ℕ} (K : ClosedTorusSubgroup r) :
    (0 : RationalBorelRing (⊥ : ClosedTorusSubgroup r)) ∉ essentialEulerSubmonoid K ∧
    (∀ χ : CharacterLattice r, (∃ t ∈ K.subgroup, torusCharacterPairing r χ t ≠ 0) →
      borelEulerClassBot χ ∈ essentialEulerSubmonoid K) ∧
    (∀ K' : ClosedTorusSubgroup r, K ≤ K' →
      essentialEulerSubmonoid K ≤ essentialEulerSubmonoid K') ∧
    (K = ⊥ → essentialEulerSubmonoid K = ⊥) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : essentialEulerSubmonoid K ≤
        nonZeroDivisors (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) := by
      rw [essentialEulerSubmonoid, Submonoid.closure_le]
      rintro _ ⟨χ, hess, rfl⟩
      rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero]
      exact borelEulerClass_ne_zero ⊥ (by simp) (isEssentialCharacter_ne_zero hess)
    intro h0; exact (mem_nonZeroDivisors_iff_ne_zero.mp (hle h0)) rfl
  · intro χ hχ
    exact Submonoid.subset_closure ⟨χ, isEssentialCharacter_iff_exists_ne_zero.mpr hχ, rfl⟩
  · intro K' hle
    exact Submonoid.closure_mono fun _ ⟨χ, hess, hEq⟩ ↦
      ⟨χ, isEssentialCharacter_mono hle hess, hEq⟩
  · rintro rfl
    rw [essentialEulerSubmonoid, eq_bot_iff, Submonoid.closure_le]
    rintro _ ⟨χ, hess, rfl⟩
    exact absurd (by simp : χ ∈ characterAnnihilator r (⊥ : ClosedTorusSubgroup r).subgroup) hess

/-- Inflation maps `R_{K₁} →ₐ[ℚ] R_{K₂}` carry relative Euler sets `ℰ_{L₁/K₁}` into `ℰ_{L₂/K₂}`
whenever `K₂ ≤ K₁ ≤ L₁ ≤ L₂`. -/
theorem borelInflation_maps_relativeEulerSubmonoid {r : ℕ}
    {K₂ K₁ L₁ L₂ : ClosedTorusSubgroup r}
    (hK : K₂ ≤ K₁) (h₁ : K₁ ≤ L₁) (hL : L₁ ≤ L₂) (h₂ : K₂ ≤ L₂) :
    (relativeEulerSubmonoid h₁).map (borelInflation hK).toMonoidHom ≤
      relativeEulerSubmonoid h₂ := by
  rw [Submonoid.map_le_iff_le_comap, relativeEulerSubmonoid, Submonoid.closure_le]
  rintro _ ⟨χ, hχ, hess, rfl⟩
  change borelInflation hK (borelEulerClass K₁ χ hχ) ∈ relativeEulerSubmonoid h₂
  rw [borelInflation_eulerClass]
  exact Submonoid.subset_closure ⟨χ, characterAnnihilator_anti hK hχ,
    isEssentialCharacter_mono hL hess, rfl⟩

/-! ### Finite-Subgroup Borel Product Ring `𝒪_ℱ` and Connected-Component Products `𝒪_{ℱ/H}` -/

/-- The subtype of finite (dimension-`0`) closed subgroups of `T^r`. -/
abbrev FiniteTorusSubgroup (r : ℕ) : Type :=
  { K : ClosedTorusSubgroup r // K.dim = 0 }

/-- The full Borel product ring `𝒪_ℱ = ∏_{dim K = 0} H^*(B(T^r / K); ℚ)` over finite closed
subgroups of `T^r`. -/
abbrev FiniteSubgroupBorelProduct (r : ℕ) : Type :=
  ∀ K : FiniteTorusSubgroup r, RationalBorelRing K.1

/-- For a connected closed subgroup `H ∈ 𝒞(T^r)`, the product ring
`𝒪_{ℱ/H} = ∏_{K⁰ = H} H^*(B(T^r / K); ℚ)` over closed subgroups with identity component `H`. -/
abbrev ConnectedComponentBorelProduct {r : ℕ} (H : ConnectedTorusSubgroup r) : Type :=
  ∀ K : { K : ClosedTorusSubgroup r // K.identityComponent = H.1 }, RationalBorelRing K.1

/-- For `H₁ ≤ H₂` connected, inflation maps `R_{K ⊔ H₂} →ₐ[ℚ] R_K` assemble into a `ℚ`-algebra
homomorphism `𝒪_{ℱ/H₂} →ₐ[ℚ] 𝒪_{ℱ/H₁}`. -/
def borelProductInflation {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1) :
    ConnectedComponentBorelProduct H₂ →ₐ[ℚ] ConnectedComponentBorelProduct H₁ :=
  AlgHom.pi fun K ↦
    let KH₂ : { M : ClosedTorusSubgroup r // M.identityComponent = H₂.1 } :=
      ⟨K.1 ⊔ H₂.1, by
        rw [ClosedTorusSubgroup.identityComponent_sup, K.2,
          (ClosedTorusSubgroup.isConnected_def H₂.1).mp H₂.2, sup_eq_right.mpr h]⟩
    (borelInflation (le_sup_left : K.1 ≤ K.1 ⊔ H₂.1)).comp
      (Pi.evalAlgHom ℚ (fun M : { M : ClosedTorusSubgroup r // M.identityComponent = H₂.1 } ↦
        RationalBorelRing M.1) KH₂)

theorem borelProductInflation_apply {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1)
    (f : ConnectedComponentBorelProduct H₂)
    (K : { K : ClosedTorusSubgroup r // K.identityComponent = H₁.1 }) :
    borelProductInflation h f K =
      borelInflation (le_sup_left : K.1 ≤ K.1 ⊔ H₂.1)
        (f ⟨K.1 ⊔ H₂.1, by
          rw [ClosedTorusSubgroup.identityComponent_sup, K.2,
            (ClosedTorusSubgroup.isConnected_def H₂.1).mp H₂.2, sup_eq_right.mpr h]⟩) := by
  rfl

/-- Explicit rank-`1` Borel product ring `𝒪_ℱ = ∏_{n ≥ 1} ℚ[c_n]`. -/
abbrev CircleBorelProduct : Type := ∀ _ : ℕ+, Polynomial ℚ

/-- Canonical `ℚ`-algebra isomorphism identifying the abstract rank-`1` finite-subgroup Borel
product `∏_{dim K = 0} R_K` with the explicit polynomial product `∏_{n ≥ 1} ℚ[c_n]`. -/
noncomputable def finiteSubgroupBorelProductOneEquiv :
    FiniteSubgroupBorelProduct 1 ≃ₐ[ℚ] CircleBorelProduct :=
  let eIdx : ℕ+ ≃ FiniteTorusSubgroup 1 :=
    { toFun := fun n ↦ ⟨circleCyclicSubgroup n.1, circleCyclicSubgroup_dim_zero n.2⟩
      invFun := fun K ↦ (existsUnique_circleCyclicSubgroup_of_dim_zero K.2).choose
      left_inv := fun n ↦ by
        have hspec := (existsUnique_circleCyclicSubgroup_of_dim_zero
          (circleCyclicSubgroup_dim_zero n.2)).choose_spec
        exact Subtype.ext (circleCyclicSubgroup_injective hspec.1.symm)
      right_inv := fun K ↦ Subtype.ext
        ((existsUnique_circleCyclicSubgroup_of_dim_zero K.2).choose_spec.1.symm) }
  { toFun := fun f n ↦
      rationalBorelRingDimZeroOneEquivPoly (eIdx n).1 (eIdx n).2 (f (eIdx n))
    invFun := fun g K ↦
      (rationalBorelRingDimZeroOneEquivPoly K.1 K.2).symm (g (eIdx.symm K))
    left_inv := fun f ↦ by
      funext K
      have hK : eIdx (eIdx.symm K) = K := eIdx.apply_symm_apply K
      dsimp only
      generalize eIdx (eIdx.symm K) = K' at hK ⊢
      subst hK
      simp
    right_inv := fun g ↦ by
      funext n
      simp
    map_mul' := fun f₁ f₂ ↦ by funext n; simp
    map_add' := fun f₁ f₂ ↦ by funext n; simp
    commutes' := fun q ↦ by funext n; simp }

/-! ### Rank-`1` Euler Multiplicative Set, Localized Tate Ring `t_ℱ`, and Restricted Product -/

/-- The central idempotent `e_n ∈ 𝒪_ℱ = ∏_{m ≥ 1} ℚ[c_m]` supported at the cyclic subgroup `C_n`. -/
noncomputable def circleIdempotent (n : ℕ+) : CircleBorelProduct :=
  fun m ↦ if m = n then 1 else 0

@[simp] theorem circleIdempotent_self (n : ℕ+) : circleIdempotent n n = 1 := by
  simp [circleIdempotent]

@[simp] theorem circleIdempotent_ne {n m : ℕ+} (h : m ≠ n) : circleIdempotent n m = 0 := by
  simp [circleIdempotent, h]

@[simp] theorem circleIdempotent_mul_self (n : ℕ+) :
    circleIdempotent n * circleIdempotent n = circleIdempotent n := by
  funext m; by_cases h : m = n <;> simp [circleIdempotent, h]

theorem circleIdempotent_mul_of_ne {n₁ n₂ : ℕ+} (h : n₁ ≠ n₂) :
    circleIdempotent n₁ * circleIdempotent n₂ = 0 := by
  funext m; by_cases hm : m = n₁
  · subst hm; simp [circleIdempotent, h]
  · simp [circleIdempotent, hm]

/-- Euler class `e(V_m) ∈ 𝒪_ℱ = ∏_{n ≥ 1} ℚ[c_n]` of the `1`-dimensional complex `S¹`-representation
with character `m ∈ ℕ+`: its `n`-th coordinate is `c_n = X` when `n ∣ m` and `1` otherwise. -/
noncomputable def circleRepEulerClass (m : ℕ+) : CircleBorelProduct :=
  fun n ↦ if n.1 ∣ m.1 then Polynomial.X else 1

@[simp] theorem circleRepEulerClass_apply (m n : ℕ+) :
    circleRepEulerClass m n = if n.1 ∣ m.1 then Polynomial.X else 1 := by rfl

/-- Greenlees's rank-`1` multiplicative Euler set `ℰ_1 ⊆ 𝒪_ℱ = ∏_{n ≥ 1} ℚ[c_n]` generated by the
representation Euler classes `e(V_m)` for `m : ℕ+`. -/
noncomputable def circleEulerSubmonoid : Submonoid CircleBorelProduct :=
  Submonoid.closure (Set.range circleRepEulerClass)

theorem circleRepEulerClass_mem_circleEulerSubmonoid (m : ℕ+) :
    circleRepEulerClass m ∈ circleEulerSubmonoid :=
  Submonoid.subset_closure ⟨m, rfl⟩

/-- Every element `s ∈ ℰ_1` has `n`-th coordinate equal to a power `X^{v(n)}`, equals `1` at all
but finitely many `n`, and is a non-zero-divisor in `𝒪_ℱ`. -/
theorem circleEulerSubmonoid_monomial_and_finiteSupport {s : CircleBorelProduct}
    (hs : s ∈ circleEulerSubmonoid) :
    (∀ n : ℕ+, ∃ k : ℕ, s n = Polynomial.X ^ k) ∧
    ({ n : ℕ+ | s n ≠ 1 }).Finite ∧
    s ∈ nonZeroDivisors CircleBorelProduct := by
  have hprop : ∀ x ∈ circleEulerSubmonoid,
      (∀ n : ℕ+, ∃ k : ℕ, x n = Polynomial.X ^ k) ∧ ({ n : ℕ+ | x n ≠ 1 }).Finite := by
    intro x hx
    refine Submonoid.closure_induction ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩
      refine ⟨fun n ↦ ?_, ?_⟩
      · by_cases hd : n.1 ∣ m.1
        · exact ⟨1, by simp [circleRepEulerClass, hd]⟩
        · exact ⟨0, by simp [circleRepEulerClass, hd]⟩
      · have hfin : ((Subtype.val : ℕ+ → ℕ) ⁻¹' (m.1.divisors : Set ℕ)).Finite :=
          (Finset.finite_toSet m.1.divisors).preimage (Subtype.val_injective.injOn)
        refine hfin.subset fun n hn ↦ ?_
        simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
        refine ⟨?_, Nat.ne_of_gt m.2⟩
        by_contra hnd; exact hn (by simp [circleRepEulerClass, hnd])
    · exact ⟨fun _ ↦ ⟨0, by simp⟩, by simp⟩
    · rintro x y _ _ ⟨hxk, hxfin⟩ ⟨hyk, hyfin⟩
      refine ⟨fun n ↦ ?_, (hxfin.union hyfin).subset fun n hn ↦ ?_⟩
      · obtain ⟨a, ha⟩ := hxk n; obtain ⟨b, hb⟩ := hyk n
        exact ⟨a + b, by simp [Pi.mul_apply, ha, hb, pow_add]⟩
      · by_contra hnot
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hnot
        exact hn (by simp [Pi.mul_apply, hnot.1, hnot.2])
  obtain ⟨hk, hfin⟩ := hprop s hs
  refine ⟨hk, hfin, ?_⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  funext n
  have han : s n * a n = 0 := congr_fun ha n
  obtain ⟨k, hsk⟩ := hk n
  rw [hsk] at han
  exact (mul_eq_zero.mp han).resolve_left (pow_ne_zero k Polynomial.X_ne_zero)

/-- Every finitely supported `X`-monomial divides an element of `circleEulerSubmonoid`. -/
theorem exists_mem_circleEulerSubmonoid_dvd_single (n : ℕ+) (k : ℕ) :
    ∃ s ∈ circleEulerSubmonoid,
      (fun m : ℕ+ ↦ if m = n then Polynomial.X ^ k else (1 : Polynomial ℚ)) ∣ s := by
  refine ⟨circleRepEulerClass n ^ k,
    circleEulerSubmonoid.pow_mem (Submonoid.subset_closure ⟨n, rfl⟩) k,
    fun m ↦ if m = n then 1 else if m.1 ∣ n.1 then Polynomial.X ^ k else 1, ?_⟩
  funext m
  by_cases hm : m = n
  · subst hm; simp [circleRepEulerClass]
  · by_cases hd : m.1 ∣ n.1 <;> simp [circleRepEulerClass, hm, hd]

/-- Greenlees's localized Tate ring `t_ℱ = ℰ_1⁻¹ 𝒪_ℱ` in rank `1`. -/
abbrev CircleTateRing : Type := Localization circleEulerSubmonoid

/-- The canonical `ℚ`-algebra localization map `𝒪_ℱ →ₐ[ℚ] t_ℱ`. -/
noncomputable def circleBorelToTate : CircleBorelProduct →ₐ[ℚ] CircleTateRing :=
  IsScalarTower.toAlgHom ℚ CircleBorelProduct CircleTateRing

@[simp] theorem circleBorelToTate_apply (x : CircleBorelProduct) :
    circleBorelToTate x = algebraMap CircleBorelProduct CircleTateRing x := by rfl

/-- The localization map `𝒪_ℱ → t_ℱ` is injective. -/
theorem circleBorelToTate_injective : Function.Injective circleBorelToTate :=
  IsLocalization.injective CircleTateRing fun _ hs ↦
    (circleEulerSubmonoid_monomial_and_finiteSupport hs).2.2

/-- The `n`-th coordinate evaluation map `t_ℱ →ₐ[ℚ] ℚ[c_n, c_n⁻¹]` into the Laurent polynomial
ring `Localization.Away Polynomial.X`. -/
noncomputable def circleTateComponentEval (n : ℕ+) :
    CircleTateRing →ₐ[ℚ] Localization.Away (Polynomial.X : Polynomial ℚ) :=
  IsLocalization.liftAlgHom
    (f := (IsScalarTower.toAlgHom ℚ (Polynomial ℚ)
      (Localization.Away (Polynomial.X : Polynomial ℚ))).comp
      (Pi.evalAlgHom ℚ (fun _ : ℕ+ ↦ Polynomial ℚ) n))
    fun y ↦ by
      obtain ⟨k, hk⟩ := (circleEulerSubmonoid_monomial_and_finiteSupport y.2).1 n
      change IsUnit (algebraMap (Polynomial ℚ) (Localization.Away Polynomial.X) (y.1 n))
      rw [hk, map_pow]
      exact IsLocalization.Away.algebraMap_pow_isUnit (R := Polynomial ℚ)
        (S := Localization.Away (Polynomial.X : Polynomial ℚ)) Polynomial.X k

/-- **Restricted-product (finite-pole) property of `t_ℱ`**: every element `x ∈ t_ℱ = ℰ_1⁻¹ 𝒪_ℱ`
has polynomial (pole-free) `n`-th component for all but finitely many `n : ℕ+`. -/
theorem circleTate_component_eventually_regular (x : CircleTateRing) :
    ({ n : ℕ+ | circleTateComponentEval n x ∉
      Set.range (algebraMap (Polynomial ℚ)
        (Localization.Away (Polynomial.X : Polynomial ℚ))) }).Finite := by
  induction x using Localization.induction_on with
  | H a =>
    rcases a with ⟨f, s⟩
    refine (circleEulerSubmonoid_monomial_and_finiteSupport s.2).2.1.subset fun n hn ↦ ?_
    intro hs1
    apply hn
    refine ⟨f n, ?_⟩
    rw [eq_comm, Localization.mk_eq_mk'_apply, circleTateComponentEval,
      IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk'_spec]
    simp [hs1]

/-- The torsion quotient `t_ℱ / 𝒪_ℱ` (as a `ℚ`-vector space). -/
abbrev CircleTateQuotient : Type :=
  CircleTateRing ⧸ (LinearMap.range circleBorelToTate.toLinearMap)

/-- The canonical element `1 / e(V_1) ∈ t_ℱ` does not lie in the image of `𝒪_ℱ`, witnessing
nontriviality of `t_ℱ / 𝒪_ℱ`. -/
theorem nontrivial_circleTateQuotient : Nontrivial CircleTateQuotient := by
  let s₁ : circleEulerSubmonoid := ⟨circleRepEulerClass 1, Submonoid.subset_closure ⟨1, rfl⟩⟩
  let u : CircleTateRing := Localization.mk 1 s₁
  have hu_notMem : u ∉ LinearMap.range circleBorelToTate.toLinearMap := by
    rintro ⟨f, hf⟩
    have hmul : circleBorelToTate (s₁.1 * f) = 1 := by
      rw [map_mul, show circleBorelToTate f = u from hf]
      change algebraMap CircleBorelProduct CircleTateRing s₁.1 * u = 1
      rw [show u = IsLocalization.mk' CircleTateRing 1 s₁ from
          Localization.mk_eq_mk'_apply 1 s₁,
        IsLocalization.mk'_spec', map_one]
    have h1 : s₁.1 * f = 1 := circleBorelToTate_injective (by simpa [map_one] using hmul)
    have h1_at1 : Polynomial.X * f 1 = 1 := by
      simpa [s₁, circleRepEulerClass] using congr_fun h1 1
    have hdeg := congrArg (Polynomial.eval (0 : ℚ)) h1_at1
    simp at hdeg
  exact ⟨⟨Submodule.Quotient.mk u, 0, fun h0 ↦ hu_notMem ((Submodule.Quotient.mk_eq_zero _).mp h0)⟩⟩

/-! ### The Hasse–Tate Pullback Fracture Square -/

/-- The Hasse–Tate pullback `P(N, V, β) = {(x, v) ∈ N × V | β(x) = 1 ⊗ v}` reconstructing a
rational `T^1`-object from its Borel module `N` and geometric fixed-point space `V` glued over
`t_ℱ ⊗_ℚ V`. -/
def HasseTatePullback {N : Type*} [AddCommGroup N] [Module ℚ N]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (β : N →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V)) : Submodule ℚ (N × V) where
  carrier := { p : N × V | β p.1 = (1 : CircleTateRing) ⊗ₜ[ℚ] p.2 }
  add_mem' {p q} hp hq := by
    change β (p.1 + q.1) = (1 : CircleTateRing) ⊗ₜ[ℚ] (p.2 + q.2)
    rw [map_add, hp, hq, TensorProduct.tmul_add]
  zero_mem' := by change β 0 = (1 : CircleTateRing) ⊗ₜ[ℚ] (0 : V); simp
  smul_mem' c {p} hp := by
    change β (c • p.1) = (1 : CircleTateRing) ⊗ₜ[ℚ] (c • p.2)
    rw [map_smul, hp, TensorProduct.tmul_smul]

@[simp] theorem mem_hasseTatePullback_iff {N : Type*} [AddCommGroup N] [Module ℚ N]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {β : N →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V)} {p : N × V} :
    p ∈ HasseTatePullback β ↔ β p.1 = (1 : CircleTateRing) ⊗ₜ[ℚ] p.2 := by rfl

/-- The difference map `δ(x, v) = β(x) - 1 ⊗ v : N × V → t_ℱ ⊗_ℚ V` of the Hasse–Tate fracture
square. -/
noncomputable def hasseTateDifferenceMap {N : Type*} [AddCommGroup N] [Module ℚ N]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (β : N →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V)) : (N × V) →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V) where
  toFun p := β p.1 - (1 : CircleTateRing) ⊗ₜ[ℚ] p.2
  map_add' p q := by simp [TensorProduct.tmul_add]; abel
  map_smul' c p := by simp [TensorProduct.tmul_smul, smul_sub]

@[simp] theorem hasseTateDifferenceMap_apply {N : Type*} [AddCommGroup N] [Module ℚ N]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (β : N →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V)) (p : N × V) :
    hasseTateDifferenceMap β p = β p.1 - (1 : CircleTateRing) ⊗ₜ[ℚ] p.2 := by rfl

/-- **Universal pullback property of the Hasse–Tate fracture square**:
For any `ℚ`-vector space `W` and linear maps `f : W → N`, `g : W → V` commuting over `t_ℱ ⊗_ℚ V`,
there is a unique lift `h : W → HasseTatePullback β` recovering `f` and `g`. -/
theorem hasseTatePullback_universal {N : Type*} [AddCommGroup N] [Module ℚ N]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (β : N →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V))
    (f : W →ₗ[ℚ] N) (g : W →ₗ[ℚ] V)
    (hcomm : ∀ w : W, β (f w) = (1 : CircleTateRing) ⊗ₜ[ℚ] g w) :
    ∃! h : W →ₗ[ℚ] HasseTatePullback β,
      (∀ w : W, (h w).1.1 = f w) ∧ (∀ w : W, (h w).1.2 = g w) := by
  let lift : W →ₗ[ℚ] HasseTatePullback β :=
    { toFun := fun w ↦ ⟨(f w, g w), hcomm w⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (Prod.ext (map_add f w₁ w₂) (map_add g w₁ w₂))
      map_smul' := fun c w ↦ Subtype.ext (Prod.ext (map_smul f c w) (map_smul g c w)) }
  refine ⟨lift, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun h' ⟨hf', hg'⟩ ↦ ?_⟩
  ext w : 1
  exact Subtype.ext (Prod.ext (hf' w) (hg' w))

/-- **Mayer–Vietoris exactness of the Hasse–Tate fracture square**:
`HasseTatePullback β` is precisely the kernel of the difference map `δ : N × V → t_ℱ ⊗_ℚ V`. -/
theorem hasseTate_mayerVietoris_exact {N : Type*} [AddCommGroup N] [Module ℚ N]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (β : N →ₗ[ℚ] (CircleTateRing ⊗[ℚ] V)) :
    LinearMap.ker (hasseTateDifferenceMap β) = HasseTatePullback β := by
  ext p
  simp [LinearMap.mem_ker, hasseTateDifferenceMap_apply, sub_eq_zero]

/-- The sphere splicing map `β_{S⁰} : 𝒪_ℱ → t_ℱ ⊗_ℚ ℚ` sending `f ↦ ι(f) ⊗ 1`. -/
noncomputable def circleSphereSplicingMap :
    CircleBorelProduct →ₗ[ℚ] (CircleTateRing ⊗[ℚ] ℚ) :=
  (TensorProduct.rid ℚ CircleTateRing).symm.toLinearMap.comp circleBorelToTate.toLinearMap

/-- **Sphere `S⁰` Hasse–Tate fracture reconstruction**:
For the rank-`1` sphere `(𝒪_ℱ, ℚ, β_{S⁰})`, the Hasse–Tate pullback `𝒪_ℱ ×_{t_ℱ} ℚ` is canonically
isomorphic to `ℚ`, while the fracture cokernel is isomorphic to the nontrivial torsion space
`t_ℱ / 𝒪_ℱ`. -/
noncomputable def hasseTatePullbackSphereEquivRat :
    HasseTatePullback circleSphereSplicingMap ≃ₗ[ℚ] ℚ where
  toFun p := p.1.2
  invFun q := ⟨(algebraMap ℚ CircleBorelProduct q, q), by
    change circleSphereSplicingMap (algebraMap ℚ CircleBorelProduct q) =
      (1 : CircleTateRing) ⊗ₜ[ℚ] q
    rw [circleSphereSplicingMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_symm_apply, TensorProduct.smul_tmul, smul_eq_mul, mul_one]⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    have hp : circleSphereSplicingMap p.1.1 = (1 : CircleTateRing) ⊗ₜ[ℚ] p.1.2 := p.2
    have hrid := congrArg (TensorProduct.rid ℚ CircleTateRing) hp
    simp only [circleSphereSplicingMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul] at hrid
    have hmap : circleBorelToTate p.1.1 =
        circleBorelToTate (algebraMap ℚ CircleBorelProduct p.1.2) := by
      simpa [Algebra.algebraMap_eq_smul_one] using hrid
    exact (circleBorelToTate_injective hmap).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Concrete Non-Vacuity Witnesses -/

example :
    Nonempty (FiniteSubgroupBorelProduct 1 ≃ₐ[ℚ] CircleBorelProduct) ∧
    Function.Injective circleBorelToTate ∧
    Nontrivial CircleTateQuotient ∧
    Nonempty (HasseTatePullback circleSphereSplicingMap ≃ₗ[ℚ] ℚ) :=
  ⟨⟨finiteSubgroupBorelProductOneEquiv⟩, circleBorelToTate_injective,
    nontrivial_circleTateQuotient, ⟨hasseTatePullbackSphereEquivRat⟩⟩

example :
    let H₁ := (coordinateSubtorus 2 1).1
    Nonempty (RationalBorelRing H₁ ≃ₐ[ℚ] MvPolynomial (Fin H₁.codim) ℚ) ∧
    Function.Injective (borelInflation (bot_le : (⊥ : ClosedTorusSubgroup 2) ≤ H₁)) ∧
    borelEulerClassBot (Pi.single (0 : Fin 2) (1 : ℤ)) ∈ essentialEulerSubmonoid H₁ ∧
    borelEulerClassBot (Pi.single (0 : Fin 2) (1 : ℤ)) ≠ 0 := by
  intro H₁
  have hess : IsEssentialCharacter H₁ (Pi.single (0 : Fin 2) (1 : ℤ)) := by
    rw [isEssentialCharacter_def, mem_characterAnnihilator_coordinateSubtorus_iff]
    intro hmem
    have h0 := hmem (0 : Fin 2) (by decide)
    simp at h0
  refine ⟨⟨rationalBorelRingEquivMvPolynomial H₁⟩, borelInflation_injective bot_le,
    Submonoid.subset_closure ⟨_, hess, rfl⟩,
    borelEulerClass_ne_zero (⊥ : ClosedTorusSubgroup 2) (by
      rw [ClosedTorusSubgroup.bot_subgroup, characterAnnihilator_bot]; trivial)
      (isEssentialCharacter_ne_zero hess)⟩

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
