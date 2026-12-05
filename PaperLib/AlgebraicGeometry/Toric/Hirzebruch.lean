module

public import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.Geometry.Toric.PlanarFan
public import PaperLib.Geometry.Toric.SemiFanoBlowup
public import PaperLib.RingTheory.Frobenius.HilbertKunz.FacetCone
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Hirzebruch Surface Fans, Ample Support Functions, and Graded Section Monoids

Constructs the canonical Hirzebruch surface fan `AlgebraicGeometry.Toric.hirzebruchFan a`
(`a : ℕ`) directly from the smooth cyclic planar ray system `TauCeti.Toric.hirzebruchRays (a : ℤ)`
on the standard rank-two integral lattice `intCastVec : (Fin 2 → ℤ) →+ (Fin 2 → ℝ)` inside
`TauCeti.Toric.Fan`, establishes its divisor-class relations, Picard group, ampleness criteria,
and section polytope, and analyzes the graded section submonoid
`AlgebraicGeometry.Toric.hirzebruchSectionSubmonoid a c d`, its $F$-signature polytope, and its
torus-point localizations.

## Main declarations

- **Fan & scheme** (`AlgebraicGeometry.Toric`): `hirzebruchFan`, `hirzebruchMaxCone`,
  `isRegular_hirzebruchFan`, `isComplete_hirzebruchFan`, `hirzebruchRay`,
  `rayGenerator_hirzebruchRay`, `hirzebruchScheme`, `smooth_hirzebruchSchemeStructureMap`.
- **Divisors, Picard/Class group & ampleness** (`AlgebraicGeometry.Toric`):
  `hirzebruchPrimeDivisor`, `hirzebruchDivisor`,
  `toToricClassGroup_hirzebruchPrimeDivisor_zero_eq_two`,
  `toToricClassGroup_hirzebruchPrimeDivisor_one_add_smul_two`,
  `toToricClassGroup_hirzebruch_linear_equiv`, `hirzebruchClassGroupEquiv`,
  `hirzebruchPicardGroupEquiv`, `hirzebruchConeChar`, `hirzebruchSupportFunction`,
  `isUpperConvex_hirzebruchSupportFunction_iff`,
  `isStrictlyUpperConvexOnMaximal_hirzebruchSupportFunction_iff`,
  `isStrictlyUpperConvex_hirzebruchSupportFunction_iff`,
  `exists_pos_nsmul_isStrictlyUpperConvex_hirzebruchSupportFunction_iff`,
  `mem_sectionPolytope_hirzebruchDivisor_iff`.
- **Graded section submonoid** (`AlgebraicGeometry.Toric`): `hirzebruchSectionSubmonoid`,
  `hirzebruchDegreeOneGen`, `hirzebruchSectionDegreeEquiv`,
  `subsingleton_addUnits_hirzebruchSectionSubmonoid`, `closure_hirzebruchDegreeOneGen_eq`,
  `fg_hirzebruchSectionSubmonoid`, `mem_realCone_hirzebruchSectionSubmonoid_iff`,
  `sat_hirzebruchSectionSubmonoid`, `exists_add_nsmul_mem_hirzebruchSectionSubmonoid`,
  `full_hirzebruchSectionSubmonoid`, `fSignaturePolytope_hirzebruchSectionSubmonoid`.
- **Torus-point localization** (`AddMonoidAlgebra`, `MvPolynomial`, `AlgebraicGeometry.Toric`):
  `AddMonoidAlgebra.torusAugmentationAlgHom`, `AddMonoidAlgebra.torusPointIdeal`,
  `AddMonoidAlgebra.torusPointIdealOver`, `MvPolynomial.mvPolyPointIdeal`,
  `AddMonoidAlgebra.tensorTorusPointIdeal`,
  `AddMonoidAlgebra.localizationAwayInteriorEquivLaurent`,
  `AddMonoidAlgebra.localizationAtPrimeTorusEquivMvPoly`,
  `AlgebraicGeometry.Toric.hirzebruchTorusPointIdeal`,
  `AlgebraicGeometry.Toric.isRegularLocalRing_localization_hirzebruchTorusPointIdeal`,
  `AlgebraicGeometry.Toric.ringKrullDim_localization_hirzebruchTorusPointIdeal`,
  `AlgebraicGeometry.Toric.hirzebruchTensorTorusLocAlgEquiv`.
- **Witnesses** (`AlgebraicGeometry.Toric`): `hirzebruchFan_two_regular_complete`,
  `hirzebruchSupportFunction_two_convexity_witnesses`,
  `hirzebruchSectionSubmonoid_two_three_one_witness`.
-/

public section

open AlgebraicGeometry TauCeti.Toric
open scoped TensorProduct

namespace AlgebraicGeometry.Toric

/-! ### 1. The Hirzebruch Surface Fan `Σ_a` and Scheme `ℋ_a` -/

@[local simp] private lemma cyclicNext_fin4_zero : cyclicNext (0 : Fin 4) = 1 :=
  Fin.ext (by simp [cyclicNext_val])

@[local simp] private lemma cyclicNext_fin4_one : cyclicNext (1 : Fin 4) = 2 :=
  Fin.ext (by simp [cyclicNext_val])

@[local simp] private lemma cyclicNext_fin4_two : cyclicNext (2 : Fin 4) = 3 :=
  Fin.ext (by simp [cyclicNext_val])

@[local simp] private lemma cyclicNext_fin4_three : cyclicNext (3 : Fin 4) = 0 :=
  Fin.ext (by simp [cyclicNext_val])

section HirzebruchFan

/-- The canonical complete regular fan `Σ_a` of the Hirzebruch surface `ℋ_a` (`a : ℕ`), built
directly on `TauCeti.Toric.hirzebruchRays (a : ℤ)`. -/
@[expose] noncomputable def hirzebruchFan (a : ℕ) : Fan (intCastVec (d := 2)) :=
  planarCyclicFan (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1

theorem hirzebruchFan_def (a : ℕ) :
    hirzebruchFan a = planarCyclicFan (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1 := rfl

/-- The `i`-th maximal two-dimensional cone of `hirzebruchFan a`. -/
@[expose] noncomputable def hirzebruchMaxCone (a : ℕ) (i : Fin 4) : PointedCone ℝ (Fin 2 → ℝ) :=
  planarCyclicMaxCone (hirzebruchRays (a : ℤ)) i

theorem hirzebruchMaxCone_def (a : ℕ) (i : Fin 4) :
    hirzebruchMaxCone a i = planarCyclicMaxCone (hirzebruchRays (a : ℤ)) i := rfl

theorem hirzebruchMaxCone_mem_cones (a : ℕ) (i : Fin 4) :
    hirzebruchMaxCone a i ∈ (hirzebruchFan a).cones :=
  planarCyclicMaxCone_mem_planarCyclicFan (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1 i

/-- `hirzebruchFan a` is regular (smooth). -/
theorem isRegular_hirzebruchFan (a : ℕ) : (hirzebruchFan a).IsRegular :=
  (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).isRegular_planarCyclicFan

/-- `hirzebruchFan a` is complete. -/
theorem isComplete_hirzebruchFan (a : ℕ) : (hirzebruchFan a).IsComplete :=
  isComplete_planarCyclicFan (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1

/-- `hirzebruchFan a` is simplicial. -/
theorem isSimplicial_hirzebruchFan (a : ℕ) : (hirzebruchFan a).IsSimplicial :=
  isSimplicial_planarCyclicFan (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1

/-- Canonical bijection `Fin 4 ≃ (hirzebruchFan a).Ray` indexing the four rays `ρ₁, ρ₂, ρ₃, ρ₄`. -/
@[expose] noncomputable def hirzebruchRay (a : ℕ) : Fin 4 ≃ (hirzebruchFan a).Ray :=
  planarCyclicFanRayEquiv (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1

theorem hirzebruchRay_def (a : ℕ) :
    hirzebruchRay a = planarCyclicFanRayEquiv (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1 :=
  rfl

@[simp, grind =] theorem toCone_hirzebruchRay (a : ℕ) (j : Fin 4) :
    (hirzebruchRay a j).toCone.1 = PointedCone.hull ℝ {intCastVec (hirzebruchRays (a : ℤ) j)} :=
  rfl

@[simp, grind =] theorem rayGenerator_hirzebruchRay (a : ℕ) (j : Fin 4) :
    (hirzebruchFan a).rayGenerator (hirzebruchRay a j) = hirzebruchRays (a : ℤ) j :=
  rayGenerator_planarCyclicFanRayEquiv (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1 j

@[simp] theorem card_ray_hirzebruchFan (a : ℕ) : Nat.card (hirzebruchFan a).Ray = 4 :=
  card_ray_planarCyclicFan (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1

/-- The toric scheme `ℋ_a` associated with `hirzebruchFan a` over `Spec ℂ`. -/
@[expose] noncomputable def hirzebruchScheme (a : ℕ) : Scheme :=
  (hirzebruchFan a).algebraicRealization

theorem hirzebruchScheme_def (a : ℕ) :
    hirzebruchScheme a = (hirzebruchFan a).algebraicRealization := rfl

theorem isNormalScheme_hirzebruchScheme (a : ℕ) :
    TauCeti.AlgebraicGeometry.IsNormalScheme (hirzebruchScheme a) :=
  (hirzebruchFan a).instIsNormalSchemeAlgebraicRealization

theorem isSeparated_hirzebruchScheme (a : ℕ) : (hirzebruchScheme a).IsSeparated :=
  (hirzebruchFan a).instIsSeparatedSchemeAlgebraicRealization

theorem isIntegral_hirzebruchScheme (a : ℕ) : IsIntegral (hirzebruchScheme a) :=
  (hirzebruchFan a).isIntegral_algebraicRealization
    ⟨⟨hirzebruchMaxCone a 0, hirzebruchMaxCone_mem_cones a 0⟩⟩

/-- The structure morphism `hirzebruchScheme a → Spec ℂ` is smooth. -/
theorem smooth_hirzebruchSchemeStructureMap (a : ℕ) :
    Smooth (hirzebruchFan a).algebraicRealizationStructureMap :=
  (isRegular_hirzebruchFan a).smooth_algebraicRealizationStructureMap
end HirzebruchFan

/-! ### 2. Divisors, Picard/Class Group, Ampleness, and Section Polytope -/

section DivisorsAndAmpleness

/-- The `j`-th prime torus-invariant Weil divisor `D_{j+1}` on `hirzebruchFan a`. -/
@[expose] noncomputable def hirzebruchPrimeDivisor (a : ℕ) (j : Fin 4) :
    (hirzebruchFan a).Ray →₀ ℤ := (hirzebruchFan a).primeDivisor (hirzebruchRay a j)

theorem hirzebruchPrimeDivisor_def (a : ℕ) (j : Fin 4) :
    hirzebruchPrimeDivisor a j = (hirzebruchFan a).primeDivisor (hirzebruchRay a j) := rfl

@[simp, grind =] theorem hirzebruchPrimeDivisor_apply_ray (a : ℕ) (j k : Fin 4) :
    hirzebruchPrimeDivisor a j (hirzebruchRay a k) = if j = k then 1 else 0 := by
  classical
  rw [hirzebruchPrimeDivisor_def, Fan.primeDivisor_def, Finsupp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, (hirzebruchRay a).injective.ne hjk]

/-- The canonical representative `c • D₁ + d • D₄` of a divisor class `(c, d)` on `ℋ_a`. -/
@[expose] noncomputable def hirzebruchDivisor (a : ℕ) (c d : ℤ) : (hirzebruchFan a).Ray →₀ ℤ :=
  c • hirzebruchPrimeDivisor a 0 + d • hirzebruchPrimeDivisor a 3

theorem hirzebruchDivisor_def (a : ℕ) (c d : ℤ) :
    hirzebruchDivisor a c d = c • hirzebruchPrimeDivisor a 0 + d • hirzebruchPrimeDivisor a 3 :=
  rfl

@[simp, grind =] theorem hirzebruchDivisor_apply_zero (a : ℕ) (c d : ℤ) :
    hirzebruchDivisor a c d (hirzebruchRay a 0) = c := by simp [hirzebruchDivisor_def]

@[simp, grind =] theorem hirzebruchDivisor_apply_one (a : ℕ) (c d : ℤ) :
    hirzebruchDivisor a c d (hirzebruchRay a 1) = 0 := by simp [hirzebruchDivisor_def]

@[simp, grind =] theorem hirzebruchDivisor_apply_two (a : ℕ) (c d : ℤ) :
    hirzebruchDivisor a c d (hirzebruchRay a 2) = 0 := by simp [hirzebruchDivisor_def]

@[simp, grind =] theorem hirzebruchDivisor_apply_three (a : ℕ) (c d : ℤ) :
    hirzebruchDivisor a c d (hirzebruchRay a 3) = d := by simp [hirzebruchDivisor_def]

/-- Principal divisor of `e₁*`: `div(χ^{e₁*}) = D₁ - D₃`. -/
theorem principalDivisorHom_fin2Char_one_zero (a : ℕ) :
    (hirzebruchFan a).principalDivisorHom (fin2Char 1 0) =
      hirzebruchPrimeDivisor a 0 - hirzebruchPrimeDivisor a 2 := by
  ext ρ; obtain ⟨k, rfl⟩ := (hirzebruchRay a).surjective ρ
  rw [Fan.principalDivisorHom_apply, rayGenerator_hirzebruchRay]; fin_cases k <;> simp

/-- Principal divisor of `e₂*`: `div(χ^{e₂*}) = D₂ + a D₃ - D₄`. -/
theorem principalDivisorHom_fin2Char_zero_one (a : ℕ) :
    (hirzebruchFan a).principalDivisorHom (fin2Char 0 1) =
      hirzebruchPrimeDivisor a 1 + (a : ℤ) • hirzebruchPrimeDivisor a 2 -
        hirzebruchPrimeDivisor a 3 := by
  ext ρ; obtain ⟨k, rfl⟩ := (hirzebruchRay a).surjective ρ
  rw [Fan.principalDivisorHom_apply, rayGenerator_hirzebruchRay]; fin_cases k <;> simp

/-- Linear equivalence `[D₁] = [D₃]` in `Cl(ℋ_a)`. -/
theorem toToricClassGroup_hirzebruchPrimeDivisor_zero_eq_two (a : ℕ) :
    (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 0) =
      (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 2) := by
  rw [← sub_eq_zero, ← map_sub, ← principalDivisorHom_fin2Char_one_zero]
  exact (hirzebruchFan a).toToricClassGroup_principalDivisorHom _

/-- Linear equivalence `[D₂] + a • [D₃] = [D₄]` in `Cl(ℋ_a)`. -/
theorem toToricClassGroup_hirzebruchPrimeDivisor_one_add_smul_two (a : ℕ) :
    (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 1) +
      (a : ℤ) • (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 2) =
      (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 3) := by
  rw [← sub_eq_zero, ← map_zsmul, ← map_add, ← map_sub, ← principalDivisorHom_fin2Char_zero_one]
  exact (hirzebruchFan a).toToricClassGroup_principalDivisorHom _

/-- Any divisor `b₁ D₁ + b₂ D₂ + b₃ D₃ + b₄ D₄` on `ℋ_a` is linearly equivalent to
`(b₁ - a b₂ + b₃) D₁ + (b₂ + b₄) D₄`. -/
theorem toToricClassGroup_hirzebruch_linear_equiv (a : ℕ) (b₁ b₂ b₃ b₄ : ℤ) :
    (hirzebruchFan a).toToricClassGroup
        (b₁ • hirzebruchPrimeDivisor a 0 + b₂ • hirzebruchPrimeDivisor a 1 +
          b₃ • hirzebruchPrimeDivisor a 2 + b₄ • hirzebruchPrimeDivisor a 3) =
      (hirzebruchFan a).toToricClassGroup
        (hirzebruchDivisor a (b₁ - (a : ℤ) * b₂ + b₃) (b₂ + b₄)) := by
  have h13 := toToricClassGroup_hirzebruchPrimeDivisor_zero_eq_two a
  have h24 : (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 1) =
      (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 3) -
        (a : ℤ) • (hirzebruchFan a).toToricClassGroup (hirzebruchPrimeDivisor a 0) :=
    eq_sub_of_add_eq (h13 ▸ toToricClassGroup_hirzebruchPrimeDivisor_one_add_smul_two a)
  simp only [hirzebruchDivisor_def, map_add, map_zsmul, ← h13, h24]; module

private noncomputable def hirzebruchClassCoordHom (a : ℕ) :
    ((hirzebruchFan a).Ray →₀ ℤ) →+ (ℤ × ℤ) where
  toFun D := (D (hirzebruchRay a 0) - (a : ℤ) * D (hirzebruchRay a 1) + D (hirzebruchRay a 2),
      D (hirzebruchRay a 1) + D (hirzebruchRay a 3))
  map_zero' := by simp
  map_add' D₁ D₂ := by ext <;> simp <;> ring

private lemma hirzebruchClassCoordHom_principalDivisorHom (a : ℕ) (m : (Fin 2 → ℤ) →+ ℤ) :
    hirzebruchClassCoordHom a ((hirzebruchFan a).principalDivisorHom m) = 0 := by
  rw [eq_fin2Char m]; ext <;> simp [hirzebruchClassCoordHom]; ring

/-- Canonical additive isomorphism `(hirzebruchFan a).ToricClassGroup ≃+ (ℤ × ℤ)`. -/
noncomputable def hirzebruchClassGroupEquiv (a : ℕ) :
    (hirzebruchFan a).ToricClassGroup ≃+ (ℤ × ℤ) where
  toFun := (hirzebruchFan a).liftToricClassGroup (hirzebruchClassCoordHom a)
    (hirzebruchClassCoordHom_principalDivisorHom a)
  invFun p := (hirzebruchFan a).toToricClassGroup (hirzebruchDivisor a p.1 p.2)
  left_inv c := by
    obtain ⟨D, rfl⟩ := (hirzebruchFan a).toToricClassGroup_surjective c
    rw [Fan.liftToricClassGroup_toToricClassGroup]; symm; rw [Fan.toToricClassGroup_eq_iff]
    refine ⟨fin2Char ((a : ℤ) * D (hirzebruchRay a 1) - D (hirzebruchRay a 2))
        (D (hirzebruchRay a 1)), ?_⟩
    ext ρ; obtain ⟨k, rfl⟩ := (hirzebruchRay a).surjective ρ
    rw [Fan.principalDivisorHom_apply, rayGenerator_hirzebruchRay, Finsupp.sub_apply]
    fin_cases k <;> simp [hirzebruchClassCoordHom] <;> ring
  right_inv p := by
    rw [Fan.liftToricClassGroup_toToricClassGroup]; ext <;> simp [hirzebruchClassCoordHom]
  map_add' := map_add _

@[simp, grind =] theorem hirzebruchClassGroupEquiv_hirzebruchDivisor (a : ℕ) (c d : ℤ) :
    hirzebruchClassGroupEquiv a ((hirzebruchFan a).toToricClassGroup (hirzebruchDivisor a c d)) =
      (c, d) := by ext <;> simp [hirzebruchClassGroupEquiv, hirzebruchClassCoordHom]

@[simp, grind =] theorem hirzebruchClassGroupEquiv_symm_apply (a : ℕ) (p : ℤ × ℤ) :
    (hirzebruchClassGroupEquiv a).symm p =
      (hirzebruchFan a).toToricClassGroup (hirzebruchDivisor a p.1 p.2) := by
  apply (hirzebruchClassGroupEquiv a).injective
  rw [(hirzebruchClassGroupEquiv a).apply_symm_apply, hirzebruchClassGroupEquiv_hirzebruchDivisor]

/-- Canonical additive isomorphism `(hirzebruchFan a).ToricPicardGroup ≃+ (ℤ × ℤ)`. -/
noncomputable def hirzebruchPicardGroupEquiv (a : ℕ) :
    (hirzebruchFan a).ToricPicardGroup ≃+ (ℤ × ℤ) :=
  ((hirzebruchFan a).toricPicardEquivClassGroup (isRegular_hirzebruchFan a)).trans
    (hirzebruchClassGroupEquiv a)

/-- Integral characters of `hirzebruchSupportFunction a c d` on the four maximal cones. -/
@[expose] def hirzebruchConeChar (a : ℕ) (c d : ℤ) : Fin 4 → ((Fin 2 → ℤ) →+ ℤ)
  | 0 => fin2Char (-c) 0 | 1 => fin2Char 0 0 | 2 => fin2Char ((a : ℤ) * d) d | 3 => fin2Char (-c) d

@[simp, grind =] theorem hirzebruchConeChar_zero (a : ℕ) (c d : ℤ) :
    hirzebruchConeChar a c d 0 = fin2Char (-c) 0 := rfl

@[simp, grind =] theorem hirzebruchConeChar_one (a : ℕ) (c d : ℤ) :
    hirzebruchConeChar a c d 1 = fin2Char 0 0 := rfl

@[simp, grind =] theorem hirzebruchConeChar_two (a : ℕ) (c d : ℤ) :
    hirzebruchConeChar a c d 2 = fin2Char ((a : ℤ) * d) d := rfl

@[simp, grind =] theorem hirzebruchConeChar_three (a : ℕ) (c d : ℤ) :
    hirzebruchConeChar a c d 3 = fin2Char (-c) d := rfl

private lemma realCharacter_fin2Char (p q : ℤ) (x : Fin 2 → ℝ) :
    (isIntegralLattice_intCastVec 2).realCharacter (fin2Char p q) x =
      (p : ℝ) * x 0 + (q : ℝ) * x 1 := by
  let φ : Module.Dual ℝ (Fin 2 → ℝ) :=
    (p : ℝ) • LinearMap.proj (R := ℝ) (0 : Fin 2) + (q : ℝ) • LinearMap.proj (R := ℝ) (1 : Fin 2)
  rw [← (isIntegralLattice_intCastVec 2).eq_realCharacter (φ := φ) fun n ↦ by
    simp [φ, intCastVec_apply]]
  simp [φ]

/-- Integral support function on `hirzebruchFan a` with Cartier divisor `c • D₁ + d • D₄`. -/
@[expose] noncomputable def hirzebruchSupportFunction (a : ℕ) (c d : ℤ) :
    (hirzebruchFan a).SupportFunction :=
  ((hirzebruchFan a).supportFunctionEquivDivisor (isRegular_hirzebruchFan a)).symm
    (hirzebruchDivisor a c d)

theorem hirzebruchSupportFunction_def (a : ℕ) (c d : ℤ) :
    hirzebruchSupportFunction a c d =
      ((hirzebruchFan a).supportFunctionEquivDivisor (isRegular_hirzebruchFan a)).symm
        (hirzebruchDivisor a c d) := rfl

@[simp, grind =] theorem divisorOfSupportFunction_hirzebruchSupportFunction (a : ℕ) (c d : ℤ) :
    (hirzebruchFan a).divisorOfSupportFunction (hirzebruchSupportFunction a c d) =
      hirzebruchDivisor a c d :=
  (hirzebruchFan a).divisorOfSupportFunction_supportFunctionEquivDivisor_symm
    (isRegular_hirzebruchFan a) (hirzebruchDivisor a c d)

/-- Evaluation of `hirzebruchSupportFunction a c d` on the `j`-th primitive ray generator. -/
theorem hirzebruchSupportFunction_apply_ray (a : ℕ) (c d : ℤ) (j : Fin 4)
    (hmem : intCastVec (hirzebruchRays (a : ℤ) j) ∈ (hirzebruchFan a).support) :
    hirzebruchSupportFunction a c d ⟨intCastVec (hirzebruchRays (a : ℤ) j), hmem⟩ =
      -(hirzebruchDivisor a c d (hirzebruchRay a j) : ℝ) := by
  rw [show (⟨intCastVec (hirzebruchRays (a : ℤ) j), hmem⟩ : (hirzebruchFan a).support) =
      ⟨intCastVec ((hirzebruchFan a).rayGenerator (hirzebruchRay a j)),
        (hirzebruchFan a).rayGenerator_mem_support (hirzebruchRay a j)⟩
    from Subtype.ext (congrArg intCastVec (rayGenerator_hirzebruchRay a j).symm)]
  exact (hirzebruchFan a).supportFunctionEquivDivisor_symm_apply_rayGenerator
    (isRegular_hirzebruchFan a) (hirzebruchDivisor a c d) (hirzebruchRay a j)

/-- On the `i`-th maximal cone, `hirzebruchSupportFunction a c d` equals `hirzebruchConeChar`. -/
theorem hirzebruchSupportFunction_eq_on_maxCone (a : ℕ) (c d : ℤ) (i : Fin 4)
    {x : Fin 2 → ℝ} (hx : x ∈ hirzebruchMaxCone a i) :
    hirzebruchSupportFunction a c d
        ⟨x, (hirzebruchFan a).subset_support (hirzebruchMaxCone_mem_cones a i) hx⟩ =
      (hirzebruchFan a).lattice.realCharacter (hirzebruchConeChar a c d i) x := by
  obtain ⟨m, hm⟩ := (hirzebruchSupportFunction a c d).exists_character
    (hirzebruchMaxCone a i) (hirzebruchMaxCone_mem_cones a i)
  have h1 : m (hirzebruchRays (a : ℤ) i) =
      hirzebruchConeChar a c d i (hirzebruchRays (a : ℤ) i) := by
    have hv := hm (intCastVec (hirzebruchRays (a : ℤ) i)) (fst_mem_planarTwoRayCone _ _)
    rw [Fan.SupportFunction.toFun_eq_coe, hirzebruchSupportFunction_apply_ray,
      IsIntegralLattice.realCharacter_apply] at hv
    rw [← (show -(hirzebruchDivisor a c d (hirzebruchRay a i)) = m (hirzebruchRays (a : ℤ) i)
      by exact_mod_cast hv)]
    fin_cases i <;> simp; ring
  have h2 : m (hirzebruchRays (a : ℤ) (cyclicNext i)) =
      hirzebruchConeChar a c d i (hirzebruchRays (a : ℤ) (cyclicNext i)) := by
    have hv := hm (intCastVec (hirzebruchRays (a : ℤ) (cyclicNext i)))
      (snd_mem_planarTwoRayCone _ _)
    rw [Fan.SupportFunction.toFun_eq_coe, hirzebruchSupportFunction_apply_ray,
      IsIntegralLattice.realCharacter_apply] at hv
    rw [← (show -(hirzebruchDivisor a c d (hirzebruchRay a (cyclicNext i))) =
      m (hirzebruchRays (a : ℤ) (cyclicNext i)) by exact_mod_cast hv)]
    fin_cases i <;> simp
  have hmeq : m = hirzebruchConeChar a c d i := AddMonoidHom.ext fun n ↦ by
    have hcr := finTwoDet_smul_eq (hirzebruchRays (a : ℤ) i)
      (hirzebruchRays (a : ℤ) (cyclicNext i)) n
    rw [(isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).2 i, one_smul] at hcr
    conv_lhs => rw [hcr]
    conv_rhs => rw [hcr]
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, h2]
  have hmx := hm x hx; rw [Fan.SupportFunction.toFun_eq_coe] at hmx; rw [hmx, hmeq]

private lemma hirzebruchSupportFunction_eval_comb (a : ℕ) (c d : ℤ) (i : Fin 4)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {y : (hirzebruchFan a).support}
    (hy : y.1 = α • intCastVec (hirzebruchRays (a : ℤ) i) +
      β • intCastVec (hirzebruchRays (a : ℤ) (cyclicNext i))) :
    hirzebruchSupportFunction a c d y =
      α * (-(hirzebruchDivisor a c d (hirzebruchRay a i) : ℝ)) +
        β * (-(hirzebruchDivisor a c d (hirzebruchRay a (cyclicNext i)) : ℝ)) := by
  have hmem : y.1 ∈ hirzebruchMaxCone a i :=
    (mem_planarTwoRayCone_iff_exists (u := _) (v := _) (x := y.1)).2 ⟨α, β, hα, hβ, hy⟩
  rw [show y = ⟨y.1, (hirzebruchFan a).subset_support (hirzebruchMaxCone_mem_cones a i) hmem⟩
      from rfl, hirzebruchSupportFunction_eq_on_maxCone a c d i hmem, hy, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := hirzebruchSupportFunction_eq_on_maxCone a c d i (fst_mem_planarTwoRayCone _ _)
  have h2 := hirzebruchSupportFunction_eq_on_maxCone a c d i (snd_mem_planarTwoRayCone _ _)
  rw [hirzebruchSupportFunction_apply_ray] at h1 h2; rw [← h1, ← h2]

private lemma hirzebruch_cone_bound_of_ray_ineqs (a : ℕ) (c d : ℤ)
    {τ : PointedCone ℝ (Fin 2 → ℝ)} (hτ : τ ∈ (hirzebruchFan a).cones) (m : (Fin 2 → ℤ) →+ ℤ)
    (heq : ∀ k : Fin 4, intCastVec (hirzebruchRays (a : ℤ) k) ∈ τ →
      -(hirzebruchDivisor a c d (hirzebruchRay a k)) = m (hirzebruchRays (a : ℤ) k))
    (hle : ∀ k : Fin 4,
      -(hirzebruchDivisor a c d (hirzebruchRay a k)) ≤ m (hirzebruchRays (a : ℤ) k))
    (hlt : ∀ k : Fin 4, intCastVec (hirzebruchRays (a : ℤ) k) ∉ τ →
      -(hirzebruchDivisor a c d (hirzebruchRay a k)) < m (hirzebruchRays (a : ℤ) k)) :
    (∀ (x : Fin 2 → ℝ) (hx : x ∈ τ),
        hirzebruchSupportFunction a c d ⟨x, (hirzebruchFan a).subset_support hτ hx⟩ =
          (hirzebruchFan a).lattice.realCharacter m x) ∧
      (∀ y : (hirzebruchFan a).support, y.1 ∉ τ →
        hirzebruchSupportFunction a c d y < (hirzebruchFan a).lattice.realCharacter m y.1) := by
  have hcyc := (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases hcyc).1 hτ with rfl | ⟨k, rfl⟩ | ⟨i, rfl⟩
    · obtain rfl : x = 0 := hx; rw [(hirzebruchSupportFunction a c d).map_zero _, map_zero]
    · obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.1 hx
      have hψ := (hirzebruchSupportFunction a c d).map_nonneg_smul ht
        ⟨intCastVec (hirzebruchRays (a : ℤ) k), (hirzebruchFan a).subset_support
          (hirzebruchMaxCone_mem_cones a k) (fst_mem_planarTwoRayCone _ _)⟩
      rw [hirzebruchSupportFunction_apply_ray] at hψ
      rw [hψ, map_smul, smul_eq_mul, IsIntegralLattice.realCharacter_apply]
      congr 1; exact_mod_cast heq k (PointedCone.subset_hull (Set.mem_singleton _))
    · obtain ⟨α, β, hα, hβ, hx_eq⟩ :=
        (mem_planarTwoRayCone_iff_exists (u := _) (v := _) (x := x)).1 hx
      rw [hirzebruchSupportFunction_eval_comb a c d i hα hβ hx_eq, hx_eq, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, IsIntegralLattice.realCharacter_apply,
        IsIntegralLattice.realCharacter_apply,
        show -(hirzebruchDivisor a c d (hirzebruchRay a i) : ℝ) = (m (hirzebruchRays (a : ℤ) i) : ℝ)
          by exact_mod_cast heq i (fst_mem_planarTwoRayCone _ _),
        show -(hirzebruchDivisor a c d (hirzebruchRay a (cyclicNext i)) : ℝ) =
            (m (hirzebruchRays (a : ℤ) (cyclicNext i)) : ℝ)
          by exact_mod_cast heq (cyclicNext i) (snd_mem_planarTwoRayCone _ _)]
  · obtain ⟨j, hj⟩ := hcyc.2.2.2.2.1 y.1
    obtain ⟨α, β, hα, hβ, hy_eq⟩ :=
      (mem_planarTwoRayCone_iff_exists (u := _) (v := _) (x := y.1)).1 hj
    rw [hirzebruchSupportFunction_eval_comb a c d j hα hβ hy_eq, hy_eq, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, IsIntegralLattice.realCharacter_apply,
      IsIntegralLattice.realCharacter_apply]
    have hleR (k : Fin 4) : -(hirzebruchDivisor a c d (hirzebruchRay a k) : ℝ) ≤
        (m (hirzebruchRays (a : ℤ) k) : ℝ) := by exact_mod_cast hle k
    by_cases hA : 0 < α ∧ intCastVec (hirzebruchRays (a : ℤ) j) ∉ τ
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by exact_mod_cast hlt j hA.2) hA.1)
        (mul_le_mul_of_nonneg_left (hleR (cyclicNext j)) hβ)
    · by_cases hB : 0 < β ∧ intCastVec (hirzebruchRays (a : ℤ) (cyclicNext j)) ∉ τ
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hleR j) hα)
          (mul_lt_mul_of_pos_left (by exact_mod_cast hlt (cyclicNext j) hB.2) hB.1)
      · exfalso; apply hy; rw [hy_eq]
        exact τ.add_mem (hα.eq_or_lt.elim (fun h ↦ by simp [← h]) fun hp ↦
            τ.smul_mem hα (by by_contra hn; exact hA ⟨hp, hn⟩))
          (hβ.eq_or_lt.elim (fun h ↦ by simp [← h]) fun hp ↦
            τ.smul_mem hβ (by by_contra hn; exact hB ⟨hp, hn⟩))

private lemma maximal_hirzebruchMaxCone (a : ℕ) (i : Fin 4) :
    Maximal (· ∈ (hirzebruchFan a).cones) (hirzebruchMaxCone a i) := by
  have hsm := isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)
  refine ⟨hirzebruchMaxCone_mem_cones a i, fun τ hτ hle ↦ ?_⟩
  rcases (mem_planarCyclicFan_cones_iff_cases hsm.1).1 hτ with rfl | ⟨k, rfl⟩ | ⟨j, rfl⟩
  · have h0 := hle (fst_mem_planarTwoRayCone _ _)
    rw [Submodule.mem_bot, intCastVec_eq_zero_iff] at h0
    exact ((hsm.1.2.2.1 i).ne_zero h0).elim
  · obtain ⟨t₁, _, ht₁⟩ := PointedCone.mem_hull_singleton.1 (hle (fst_mem_planarTwoRayCone _ _))
    obtain ⟨t₂, _, ht₂⟩ := PointedCone.mem_hull_singleton.1 (hle (snd_mem_planarTwoRayCone _ _))
    have hdet : finTwoDet (intCastVec (hirzebruchRays (a : ℤ) i))
        (intCastVec (hirzebruchRays (a : ℤ) (cyclicNext i))) = 0 := by
      rw [← ht₁, ← ht₂, finTwoDet_smul_left, finTwoDet_smul_right, finTwoDet_self, mul_zero,
        mul_zero]
    rw [finTwoDet_intCastVec, hsm.2 i] at hdet; norm_num at hdet
  · by_cases hij : i = j
    · subst hij; exact le_rfl
    · exfalso
      have hnot := fun h1 h2 ↦ hsm.1.notMem_cone_of_ne
        (i := j) (k := i) h1 h2 (hle (fst_mem_planarTwoRayCone _ _))
      have hnot2 := fun h1 h2 ↦ hsm.1.notMem_cone_of_ne
        (i := j) (k := cyclicNext i) h1 h2 (hle (snd_mem_planarTwoRayCone _ _))
      fin_cases i <;> fin_cases j <;> simp at hij hnot hnot2

private lemma maximal_hirzebruchFan_iff (a : ℕ) {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    Maximal (· ∈ (hirzebruchFan a).cones) σ ↔ ∃ i : Fin 4, σ = hirzebruchMaxCone a i := by
  have hsm := isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)
  refine ⟨fun hσ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ maximal_hirzebruchMaxCone a i⟩
  rcases (mem_planarCyclicFan_cones_iff_cases hsm.1).1 hσ.prop with rfl | ⟨k, rfl⟩ | ⟨i, rfl⟩
  · have h0 := hσ.2 (hirzebruchMaxCone_mem_cones a 0) bot_le (fst_mem_planarTwoRayCone _ _)
    rw [Submodule.mem_bot, intCastVec_eq_zero_iff] at h0
    exact ((hsm.1.2.2.1 0).ne_zero h0).elim
  · have hface : PointedCone.hull ℝ {intCastVec (hirzebruchRays (a : ℤ) k)} ≤
        hirzebruchMaxCone a k :=
      (hull_singleton_fst_isFaceOf_planarTwoRayCone (by
        rw [finTwoDet_intCastVec, hsm.2 k]; norm_num)).le
    obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.1
      (hσ.2 (hirzebruchMaxCone_mem_cones a k) hface (snd_mem_planarTwoRayCone _ _))
    have hdet : finTwoDet (intCastVec (hirzebruchRays (a : ℤ) k))
        (intCastVec (hirzebruchRays (a : ℤ) (cyclicNext k))) = 0 := by
      rw [← ht, finTwoDet_smul_right, finTwoDet_self, mul_zero]
    rw [finTwoDet_intCastVec, hsm.2 k] at hdet; norm_num at hdet
  · exact ⟨i, rfl⟩

private noncomputable def raySupportPt (a : ℕ) (j : Fin 4) : (hirzebruchFan a).support :=
  ⟨intCastVec (hirzebruchRays (a : ℤ) j), (hirzebruchFan a).subset_support
    (hirzebruchMaxCone_mem_cones a j) (fst_mem_planarTwoRayCone _ _)⟩

private lemma eq_fin2Char_of_eq_on_maxCone_zero (a : ℕ) (c d : ℤ) (m : (Fin 2 → ℤ) →+ ℤ)
    (hmeq : ∀ (x : Fin 2 → ℝ) (hx : x ∈ hirzebruchMaxCone a 0),
      hirzebruchSupportFunction a c d
        ⟨x, (hirzebruchFan a).subset_support (hirzebruchMaxCone_mem_cones a 0) hx⟩ =
        (hirzebruchFan a).lattice.realCharacter m x) :
    m = fin2Char (-c) 0 := by
  have h0 : m (hirzebruchRays (a : ℤ) 0) = -c := by
    have h := hmeq (intCastVec (hirzebruchRays (a : ℤ) 0)) (fst_mem_planarTwoRayCone _ _)
    rw [hirzebruchSupportFunction_apply_ray, hirzebruchDivisor_apply_zero,
      IsIntegralLattice.realCharacter_apply] at h; exact_mod_cast h.symm
  have h1 : m (hirzebruchRays (a : ℤ) 1) = 0 := by
    have h := hmeq (intCastVec (hirzebruchRays (a : ℤ) 1)) (snd_mem_planarTwoRayCone _ _)
    rw [hirzebruchSupportFunction_apply_ray, hirzebruchDivisor_apply_one, Int.cast_zero, neg_zero,
      IsIntegralLattice.realCharacter_apply] at h; exact_mod_cast h.symm
  rw [eq_fin2Char m, show (Pi.single 0 1 : Fin 2 → ℤ) = hirzebruchRays (a : ℤ) 0 by
      ext j; fin_cases j <;> rfl,
    show (Pi.single 1 1 : Fin 2 → ℤ) = hirzebruchRays (a : ℤ) 1 by
      ext j; fin_cases j <;> rfl, h0, h1]

/-- **Nef criterion on `ℋ_a`**: `hirzebruchSupportFunction a c d` is upper convex iff
`0 ≤ c ∧ 0 ≤ d`. -/
theorem isUpperConvex_hirzebruchSupportFunction_iff (a : ℕ) (c d : ℤ) :
    (hirzebruchSupportFunction a c d).IsUpperConvex ↔ 0 ≤ c ∧ 0 ≤ d := by
  constructor
  · intro huc
    obtain ⟨m, hmeq, hmle⟩ := (Fan.SupportFunction.isUpperConvex_iff.1 huc)
      (hirzebruchMaxCone a 0) (hirzebruchMaxCone_mem_cones a 0)
    have h2 := hmle (raySupportPt a 2); have h3 := hmle (raySupportPt a 3)
    rw [raySupportPt, hirzebruchSupportFunction_apply_ray, IsIntegralLattice.realCharacter_apply,
      eq_fin2Char_of_eq_on_maxCone_zero a c d m hmeq] at h2 h3
    simp only [hirzebruchDivisor_apply_two, hirzebruchDivisor_apply_three, Int.cast_zero, neg_zero,
      fin2Char_apply, hirzebruchRays_two, hirzebruchRays_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, neg_neg, zero_mul, add_zero] at h2 h3
    exact ⟨by exact_mod_cast h2, by exact_mod_cast (by linarith : (0 : ℝ) ≤ (d : ℝ))⟩
  · rintro ⟨hc, hd⟩
    rw [Fan.SupportFunction.isUpperConvex_iff_forall_maximal]
    intro σ hσ; obtain ⟨i, rfl⟩ := (maximal_hirzebruchFan_iff a).1 hσ
    refine ⟨hirzebruchConeChar a c d i,
      fun x hx ↦ hirzebruchSupportFunction_eq_on_maxCone a c d i hx, fun y ↦ ?_⟩
    obtain ⟨j, hj⟩ := (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1.2.2.2.2.1 y.1
    obtain ⟨α, β, hα, hβ, hy_eq⟩ :=
      (mem_planarTwoRayCone_iff_exists (u := _) (v := _) (x := y.1)).1 hj
    rw [hirzebruchSupportFunction_eval_comb a c d j hα hβ hy_eq, hy_eq, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, IsIntegralLattice.realCharacter_apply,
      IsIntegralLattice.realCharacter_apply]
    have hle (k : Fin 4) : -(hirzebruchDivisor a c d (hirzebruchRay a k) : ℝ) ≤
        (hirzebruchConeChar a c d i (hirzebruchRays (a : ℤ) k) : ℝ) := by
      exact_mod_cast (show -(hirzebruchDivisor a c d (hirzebruchRay a k)) ≤
        hirzebruchConeChar a c d i (hirzebruchRays (a : ℤ) k) by
        fin_cases i <;> fin_cases k <;> simp <;> nlinarith)
    exact add_le_add (mul_le_mul_of_nonneg_left (hle j) hα)
      (mul_le_mul_of_nonneg_left (hle (cyclicNext j)) hβ)

/-- **Ampleness criterion on `ℋ_a`**: `hirzebruchSupportFunction a c d` is strictly upper convex
across maximal cones iff `0 < c ∧ 0 < d`. -/
theorem isStrictlyUpperConvexOnMaximal_hirzebruchSupportFunction_iff (a : ℕ) (c d : ℤ) :
    (hirzebruchSupportFunction a c d).IsStrictlyUpperConvexOnMaximal ↔ 0 < c ∧ 0 < d := by
  have hcyc := (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1
  rw [Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff]; constructor
  · rintro ⟨_, hmax⟩
    obtain ⟨m, hmeq, hmlt⟩ := hmax (hirzebruchMaxCone a 0) (maximal_hirzebruchMaxCone a 0)
    have h2 := hmlt (raySupportPt a 2) (hcyc.notMem_cone_of_ne (by decide) (by decide))
    have h3 := hmlt (raySupportPt a 3) (hcyc.notMem_cone_of_ne (by decide) (by decide))
    rw [raySupportPt, hirzebruchSupportFunction_apply_ray, IsIntegralLattice.realCharacter_apply,
      eq_fin2Char_of_eq_on_maxCone_zero a c d m hmeq] at h2 h3
    simp only [hirzebruchDivisor_apply_two, hirzebruchDivisor_apply_three, Int.cast_zero, neg_zero,
      fin2Char_apply, hirzebruchRays_two, hirzebruchRays_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, neg_neg, zero_mul, add_zero] at h2 h3
    exact ⟨by exact_mod_cast h2, by exact_mod_cast (by linarith : (0 : ℝ) < (d : ℝ))⟩
  · rintro ⟨hc, hd⟩
    refine ⟨(isUpperConvex_hirzebruchSupportFunction_iff a c d).2 ⟨hc.le, hd.le⟩, fun σ hσ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (maximal_hirzebruchFan_iff a).1 hσ
    refine ⟨hirzebruchConeChar a c d i, hirzebruch_cone_bound_of_ray_ineqs a c d
      (hirzebruchMaxCone_mem_cones a i) (hirzebruchConeChar a c d i) ?_ ?_ ?_⟩
    · intro k hk
      rcases (by by_contra h; push Not at h; exact hcyc.notMem_cone_of_ne h.1 h.2 hk
        : k = i ∨ k = cyclicNext i) with rfl | rfl
      · fin_cases k <;> simp; ring
      · fin_cases i <;> simp
    · intro k; fin_cases i <;> fin_cases k <;> simp <;> nlinarith
    · intro k hknot
      have hne1 : k ≠ i := fun h ↦ hknot (h ▸ fst_mem_planarTwoRayCone _ _)
      have hne2 : k ≠ cyclicNext i := fun h ↦ hknot (h ▸ snd_mem_planarTwoRayCone _ _)
      fin_cases i <;> fin_cases k <;> simp at hne1 hne2 ⊢ <;> nlinarith

/-- Strict upper convexity across *every* cone of `hirzebruchFan a` (including `{0}` and rays)
holds iff `2 ≤ c ∧ 2 ≤ d`. -/
theorem isStrictlyUpperConvex_hirzebruchSupportFunction_iff (a : ℕ) (c d : ℤ) :
    (hirzebruchSupportFunction a c d).IsStrictlyUpperConvex ↔ 2 ≤ c ∧ 2 ≤ d := by
  have hcyc := (isSmoothPlanarFanRays_hirzebruchRays (a : ℤ)).1
  rw [Fan.SupportFunction.isStrictlyUpperConvex_iff]; constructor
  · intro hsc
    obtain ⟨m, -, hmlt⟩ := hsc ⊥ ((hirzebruchFan a).bot_mem (hirzebruchMaxCone_mem_cones a 0))
    have hray (k : Fin 4) : -(hirzebruchDivisor a c d (hirzebruchRay a k)) <
        m (hirzebruchRays (a : ℤ) k) := by
      have h := hmlt (raySupportPt a k) (by
        rw [raySupportPt, Submodule.mem_bot, intCastVec_eq_zero_iff]
        exact (hcyc.2.2.1 k).ne_zero)
      rw [raySupportPt, hirzebruchSupportFunction_apply_ray,
        IsIntegralLattice.realCharacter_apply] at h; exact_mod_cast h
    have h1 := hray 1; have h3 := hray 3; rw [eq_fin2Char m] at h1 h3
    simp only [hirzebruchDivisor_apply_one, hirzebruchDivisor_apply_three, neg_zero,
      fin2Char_apply, hirzebruchRays_one, hirzebruchRays_three, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h3
    obtain ⟨m', hm'eq, hm'lt⟩ := hsc _ (hull_ray_mem_planarCyclicFan hcyc 1)
    have h1' : m' (hirzebruchRays (a : ℤ) 1) = 0 := by
      have h := hm'eq (intCastVec (hirzebruchRays (a : ℤ) 1))
        (PointedCone.subset_hull (Set.mem_singleton _))
      rw [hirzebruchSupportFunction_apply_ray, hirzebruchDivisor_apply_one, Int.cast_zero, neg_zero,
        IsIntegralLattice.realCharacter_apply] at h; exact_mod_cast h.symm
    have hnot (j : Fin 4) (hj : (hirzebruchRays (a : ℤ) j 0 : ℝ) ≠ 0) :
        intCastVec (hirzebruchRays (a : ℤ) j) ∉
          PointedCone.hull ℝ {intCastVec (hirzebruchRays (a : ℤ) 1)} := fun hmem ↦ by
      obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.1 hmem
      have h00 := congrFun ht 0; simp at h00; exact hj h00.symm
    have hm0 := hm'lt (raySupportPt a 0) (hnot 0 (by simp))
    have hm2 := hm'lt (raySupportPt a 2) (hnot 2 (by simp))
    rw [raySupportPt, hirzebruchSupportFunction_apply_ray, hirzebruchDivisor_apply_zero,
      IsIntegralLattice.realCharacter_apply] at hm0
    rw [raySupportPt, hirzebruchSupportFunction_apply_ray, hirzebruchDivisor_apply_two,
      Int.cast_zero, neg_zero, IsIntegralLattice.realCharacter_apply] at hm2
    have hm0Z : -c < m' (hirzebruchRays (a : ℤ) 0) := by exact_mod_cast hm0
    have hm2Z : 0 < m' (hirzebruchRays (a : ℤ) 2) := by exact_mod_cast hm2
    rw [eq_fin2Char m'] at h1' hm0Z hm2Z
    simp only [fin2Char_apply, hirzebruchRays_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, mul_one] at h1'
    simp only [fin2Char_apply, hirzebruchRays_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero] at hm0Z
    simp only [fin2Char_apply, hirzebruchRays_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      h1', zero_mul, add_zero] at hm2Z
    omega
  · rintro ⟨hc, hd⟩ σ hσ
    rcases (mem_planarCyclicFan_cones_iff_cases hcyc).1 hσ with rfl | ⟨k, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨fin2Char (-1) 1,
        hirzebruch_cone_bound_of_ray_ineqs a c d hσ (fin2Char (-1) 1) ?_ ?_ ?_⟩
      · intro j hj; rw [Submodule.mem_bot, intCastVec_eq_zero_iff] at hj
        exact ((hcyc.2.2.1 j).ne_zero hj).elim
      · intro j; fin_cases j <;> simp <;> omega
      · intro j _; fin_cases j <;> simp <;> omega
    · let m : (Fin 2 → ℤ) →+ ℤ := match k with
        | 0 => fin2Char (-c) 1 | 1 => fin2Char (-1) 0
        | 2 => fin2Char (a : ℤ) 1 | 3 => fin2Char (-1) d
      have hmem_iff (j : Fin 4) :
          intCastVec (hirzebruchRays (a : ℤ) j) ∈
            PointedCone.hull ℝ {intCastVec (hirzebruchRays (a : ℤ) k)} ↔ j = k := by
        refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ PointedCone.subset_hull (Set.mem_singleton _)⟩
        by_contra hne; obtain ⟨t, ht, hteq⟩ := PointedCone.mem_hull_singleton.1 hj
        have h0 := congrFun hteq 0; have h1 := congrFun hteq 1
        fin_cases k <;> fin_cases j <;> simp at hne h0 h1 <;> nlinarith
      refine ⟨m, hirzebruch_cone_bound_of_ray_ineqs a c d hσ m ?_ ?_ ?_⟩
      · intro j hj; obtain rfl : j = k := (hmem_iff j).1 hj; fin_cases j <;> simp [m]
      · intro j; fin_cases k <;> fin_cases j <;> simp [m] <;> nlinarith
      · intro j hj
        have hne : j ≠ k := fun h ↦ hj ((hmem_iff j).2 h)
        fin_cases k <;> fin_cases j <;> simp [m] at hne ⊢ <;> nlinarith
    · exact ((Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff.1
        ((isStrictlyUpperConvexOnMaximal_hirzebruchSupportFunction_iff a c d).2
          ⟨by omega, by omega⟩)).2 (hirzebruchMaxCone a i) (maximal_hirzebruchMaxCone a i))

/-- A support function `hirzebruchSupportFunction a c d` has a positive natural multiple strictly
upper convex across all cones iff `0 < c ∧ 0 < d`. -/
theorem exists_pos_nsmul_isStrictlyUpperConvex_hirzebruchSupportFunction_iff (a : ℕ) (c d : ℤ) :
    (∃ k : ℕ, 0 < k ∧ (k • hirzebruchSupportFunction a c d).IsStrictlyUpperConvex) ↔
      0 < c ∧ 0 < d := by
  have hmul (k : ℕ) : k • hirzebruchSupportFunction a c d =
      hirzebruchSupportFunction a ((k : ℤ) * c) ((k : ℤ) * d) := by
    apply (hirzebruchFan a).divisorOfSupportFunction_injective
    rw [map_nsmul, divisorOfSupportFunction_hirzebruchSupportFunction,
      divisorOfSupportFunction_hirzebruchSupportFunction]
    simp [hirzebruchDivisor_def, smul_add, mul_smul]
  refine ⟨fun ⟨k, hk, hsc⟩ ↦ ?_, fun ⟨hc, hd⟩ ↦ ⟨2, by omega, ?_⟩⟩
  · rw [hmul k, isStrictlyUpperConvex_hirzebruchSupportFunction_iff] at hsc
    have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [hmul 2, isStrictlyUpperConvex_hirzebruchSupportFunction_iff]; omega

/-- Explicit inequality characterization of the section polytope `P_{c D₁ + d D₄}` on `ℋ_a`. -/
theorem mem_sectionPolytope_hirzebruchDivisor_iff (a : ℕ) (c d : ℤ)
    (φ : Module.Dual ℝ (Fin 2 → ℝ)) :
    φ ∈ (hirzebruchFan a).sectionPolytope (hirzebruchDivisor a c d) ↔
      -(c : ℝ) ≤ φ (Pi.single 0 1) ∧ 0 ≤ φ (Pi.single 1 1) ∧
        φ (Pi.single 0 1) ≤ (a : ℝ) * φ (Pi.single 1 1) ∧ φ (Pi.single 1 1) ≤ (d : ℝ) := by
  rw [Fan.mem_sectionPolytope_iff]
  have hv (v : Fin 2 → ℤ) :
      intCastVec v = (v 0 : ℝ) • Pi.single 0 1 + (v 1 : ℝ) • Pi.single 1 1 := by
    ext j; fin_cases j <;> simp
  rw [show (∀ ρ : (hirzebruchFan a).Ray,
      -(hirzebruchDivisor a c d ρ : ℝ) ≤ φ (intCastVec ((hirzebruchFan a).rayGenerator ρ))) ↔
      ∀ j : Fin 4, -(hirzebruchDivisor a c d (hirzebruchRay a j) : ℝ) ≤
        φ (intCastVec (hirzebruchRays (a : ℤ) j)) from
    ⟨fun h j ↦ by simpa only [rayGenerator_hirzebruchRay] using h (hirzebruchRay a j),
      fun h ρ ↦ by obtain ⟨j, rfl⟩ := (hirzebruchRay a).surjective ρ
                   simpa only [rayGenerator_hirzebruchRay] using h j⟩]
  have h0 : (-(hirzebruchDivisor a c d (hirzebruchRay a 0) : ℝ) ≤
      φ (intCastVec (hirzebruchRays (a : ℤ) 0))) ↔ -(c : ℝ) ≤ φ (Pi.single 0 1) := by simp [hv]
  have h1 : (-(hirzebruchDivisor a c d (hirzebruchRay a 1) : ℝ) ≤
      φ (intCastVec (hirzebruchRays (a : ℤ) 1))) ↔ 0 ≤ φ (Pi.single 1 1) := by simp [hv]
  have h2 : (-(hirzebruchDivisor a c d (hirzebruchRay a 2) : ℝ) ≤
      φ (intCastVec (hirzebruchRays (a : ℤ) 2))) ↔
      φ (Pi.single 0 1) ≤ (a : ℝ) * φ (Pi.single 1 1) := by
    rw [hv, hirzebruchDivisor_apply_two, hirzebruchRays_two]
    simp only [Int.cast_zero, neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, neg_smul, one_smul, map_add, map_neg, map_smul, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h3 : (-(hirzebruchDivisor a c d (hirzebruchRay a 3) : ℝ) ≤
      φ (intCastVec (hirzebruchRays (a : ℤ) 3))) ↔ φ (Pi.single 1 1) ≤ (d : ℝ) := by
    rw [hv, hirzebruchDivisor_apply_three, hirzebruchRays_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_neg, Int.cast_one,
      zero_smul, zero_add, neg_smul, one_smul, map_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun h ↦ ⟨h0.1 (h 0), h1.1 (h 1), h2.1 (h 2), h3.1 (h 3)⟩,
    fun ⟨p0, p1, p2, p3⟩ j ↦ by
      fin_cases j <;> [exact h0.2 p0; exact h1.2 p1; exact h2.2 p2; exact h3.2 p3]⟩

end DivisorsAndAmpleness

/-! ### 3. The Graded Section Submonoid `S_{a,c,d}` and $F$-Signature Polytope -/

section SectionSubmonoid

/-- The cone submonoid `S_{a,c,d} ⊆ ℤ³` of the graded section ring `S_{\mathcal{L}}` for
`\mathcal{L} = c D₁ + d D₄` on `ℋ_a`. -/
@[expose] def hirzebruchSectionSubmonoid (a c d : ℕ) : AddSubmonoid (Fin 3 → ℤ) where
  carrier := {u : Fin 3 → ℤ | 0 ≤ u 0 + (c : ℤ) * u 2 ∧ 0 ≤ u 1 ∧
      0 ≤ -u 0 + (a : ℤ) * u 1 ∧ 0 ≤ -u 1 + (d : ℤ) * u 2}
  zero_mem' := by simp
  add_mem' {u v} hu hv :=
    ⟨by simp only [Pi.add_apply]; linarith [hu.1, hv.1],
      by simp only [Pi.add_apply]; linarith [hu.2.1, hv.2.1],
      by simp only [Pi.add_apply]; linarith [hu.2.2.1, hv.2.2.1],
      by simp only [Pi.add_apply]; linarith [hu.2.2.2, hv.2.2.2]⟩

theorem hirzebruchSectionSubmonoid_def (a c d : ℕ) :
    (hirzebruchSectionSubmonoid a c d : Set (Fin 3 → ℤ)) =
      {u : Fin 3 → ℤ | 0 ≤ u 0 + (c : ℤ) * u 2 ∧ 0 ≤ u 1 ∧
          0 ≤ -u 0 + (a : ℤ) * u 1 ∧ 0 ≤ -u 1 + (d : ℤ) * u 2} := rfl

@[simp, grind =] theorem mem_hirzebruchSectionSubmonoid_iff (a c d : ℕ) {u : Fin 3 → ℤ} :
    u ∈ hirzebruchSectionSubmonoid a c d ↔
      0 ≤ u 0 + (c : ℤ) * u 2 ∧ 0 ≤ u 1 ∧
        0 ≤ -u 0 + (a : ℤ) * u 1 ∧ 0 ≤ -u 1 + (d : ℤ) * u 2 := Iff.rfl

/-- Degree-`n` lattice points `(x, y, n) ∈ S_{a,c,d}` correspond to characters in
`P_{n(c D₁ + d D₄)}`. -/
theorem vecCons_mem_hirzebruchSectionSubmonoid_iff (a c d n : ℕ) (x y : ℤ) :
    ![x, y, (n : ℤ)] ∈ hirzebruchSectionSubmonoid a c d ↔
      (hirzebruchFan a).lattice.realCharacter (fin2Char x y) ∈
        (hirzebruchFan a).sectionPolytope
          (hirzebruchDivisor a ((n : ℤ) * c) ((n : ℤ) * d)) := by
  rw [mem_hirzebruchSectionSubmonoid_iff, mem_sectionPolytope_hirzebruchDivisor_iff]
  have he0 : (hirzebruchFan a).lattice.realCharacter (fin2Char x y) (Pi.single 0 1) = (x : ℝ) := by
    change (isIntegralLattice_intCastVec 2).realCharacter (fin2Char x y) (Pi.single 0 1) = _
    rw [realCharacter_fin2Char]; simp
  have he1 : (hirzebruchFan a).lattice.realCharacter (fin2Char x y) (Pi.single 1 1) = (y : ℝ) := by
    change (isIntegralLattice_intCastVec 2).realCharacter (fin2Char x y) (Pi.single 1 1) = _
    rw [realCharacter_fin2Char]; simp
  rw [he0, he1]; constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1R : (0 : ℝ) ≤ (x : ℝ) + (c : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h2R : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast h2
    have h3R : (0 : ℝ) ≤ -(x : ℝ) + (a : ℝ) * (y : ℝ) := by exact_mod_cast h3
    have h4R : (0 : ℝ) ≤ -(y : ℝ) + (d : ℝ) * (n : ℝ) := by exact_mod_cast h4
    push_cast; exact ⟨by linarith, h2R, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; push_cast at h1 h4
    exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ (x : ℝ) + (c : ℝ) * (n : ℝ)),
      by exact_mod_cast h2,
      by exact_mod_cast (by linarith : (0 : ℝ) ≤ -(x : ℝ) + (a : ℝ) * (y : ℝ)),
      by exact_mod_cast (by linarith : (0 : ℝ) ≤ -(y : ℝ) + (d : ℝ) * (n : ℝ))⟩

/-- Explicit bijection between degree-`n` elements of `S_{a,c,d}` and lattice points of
`P_{n(c D₁ + d D₄)}`. -/
noncomputable def hirzebruchSectionDegreeEquiv (a c d n : ℕ) :
    {u : Fin 3 → ℤ // u ∈ hirzebruchSectionSubmonoid a c d ∧ u 2 = (n : ℤ)} ≃
      {m : (Fin 2 → ℤ) →+ ℤ //
        (hirzebruchFan a).lattice.realCharacter m ∈
          (hirzebruchFan a).sectionPolytope
            (hirzebruchDivisor a ((n : ℤ) * c) ((n : ℤ) * d))} where
  toFun u :=
    ⟨fin2Char (u.1 0) (u.1 1),
      (vecCons_mem_hirzebruchSectionSubmonoid_iff a c d n (u.1 0) (u.1 1)).1 (by
        rw [show ![u.1 0, u.1 1, (n : ℤ)] = u.1 by ext i; fin_cases i <;> simp [u.2.2]]
        exact u.2.1)⟩
  invFun m :=
    ⟨![m.1 (Pi.single 0 1), m.1 (Pi.single 1 1), (n : ℤ)],
      ⟨(vecCons_mem_hirzebruchSectionSubmonoid_iff a c d n _ _).2 (by
          rw [← eq_fin2Char m.1]; exact m.2), rfl⟩⟩
  left_inv u := by ext i; fin_cases i <;> simp [u.2.2]
  right_inv m := Subtype.ext (eq_fin2Char m.1).symm

/-- When `0 < d`, every element of `hirzebruchSectionSubmonoid a c d` has nonnegative degree. -/
theorem hirzebruchSectionSubmonoid_deg_nonneg {a c d : ℕ} (hd : 0 < d) {u : Fin 3 → ℤ}
    (hu : u ∈ hirzebruchSectionSubmonoid a c d) : 0 ≤ u 2 := by
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  nlinarith [hu.2.1, hu.2.2.2]

private lemma hirzebruchSectionSubmonoid_eq_zero_of_deg_zero {a c d : ℕ} {u : Fin 3 → ℤ}
    (hu : u ∈ hirzebruchSectionSubmonoid a c d) (h2 : u 2 = 0) : u = 0 := by
  obtain ⟨h1, hy0, h3, h4⟩ := hu; rw [h2, mul_zero, add_zero] at h1 h4
  have hy : u 1 = 0 := by omega
  rw [hy, mul_zero, add_zero] at h3; have hx : u 0 = 0 := by omega
  ext i; fin_cases i <;> assumption

/-- `hirzebruchSectionSubmonoid a c d` is pointed (`Subsingleton (AddUnits _)`) when `0 < d`. -/
theorem subsingleton_addUnits_hirzebruchSectionSubmonoid (a c : ℕ) {d : ℕ} (hd : 0 < d) :
    Subsingleton (AddUnits (hirzebruchSectionSubmonoid a c d)) := by
  rw [AddCommMonoid.subsingleton_addUnits_iff]; intro u v huv
  have hsum : u.1 + v.1 = 0 := congrArg Subtype.val huv
  have hu2 := hirzebruchSectionSubmonoid_deg_nonneg hd u.2
  have hv2 := hirzebruchSectionSubmonoid_deg_nonneg hd v.2
  have h2 : u.1 2 = 0 := by
    have h0 := congrFun hsum 2; simp only [Pi.add_apply, Pi.zero_apply] at h0; omega
  exact Subtype.ext (hirzebruchSectionSubmonoid_eq_zero_of_deg_zero u.2 h2)

/-- The finite set of degree-`1` lattice points `{(x, y, 1) | 0 ≤ y ≤ d ∧ -c ≤ x ≤ a * y}`. -/
@[expose] def hirzebruchDegreeOneGen (a c d : ℕ) : Finset (Fin 3 → ℤ) :=
  (((Finset.Icc (-(c : ℤ)) ((a : ℤ) * d)) ×ˢ Finset.Icc (0 : ℤ) d).filter
    (fun p ↦ p.1 ≤ (a : ℤ) * p.2)).image (fun p ↦ ![p.1, p.2, 1])

@[simp, grind =] theorem mem_hirzebruchDegreeOneGen_iff (a c d : ℕ) {u : Fin 3 → ℤ} :
    u ∈ hirzebruchDegreeOneGen a c d ↔ u ∈ hirzebruchSectionSubmonoid a c d ∧ u 2 = 1 := by
  simp only [hirzebruchDegreeOneGen, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, mem_hirzebruchSectionSubmonoid_iff]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx1, _⟩, ⟨hy1, hy2⟩⟩, hxy⟩, rfl⟩
    exact ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hdeg⟩; rw [hdeg, mul_one] at h1 h4
    refine ⟨(u 0, u 1), ⟨⟨⟨by omega, by nlinarith⟩, ⟨h2, by omega⟩⟩, by dsimp; omega⟩, ?_⟩
    ext i; fin_cases i <;> simp [hdeg]

/-- The degree-`1` lattice points generate `hirzebruchSectionSubmonoid a c d` when `0 < d`. -/
theorem closure_hirzebruchDegreeOneGen_eq (a c : ℕ) {d : ℕ} (hd : 0 < d) :
    AddSubmonoid.closure (hirzebruchDegreeOneGen a c d : Set (Fin 3 → ℤ)) =
      hirzebruchSectionSubmonoid a c d := by
  refine le_antisymm (AddSubmonoid.closure_le.2 fun u hu ↦
    ((mem_hirzebruchDegreeOneGen_iff a c d).1 (Finset.mem_coe.1 hu)).1) fun u hu ↦ ?_
  have hdeg : 0 ≤ u 2 := hirzebruchSectionSubmonoid_deg_nonneg hd hu
  suffices h : ∀ n : ℕ, ∀ v : Fin 3 → ℤ,
      v ∈ hirzebruchSectionSubmonoid a c d → v 2 = (n : ℤ) →
      v ∈ AddSubmonoid.closure (hirzebruchDegreeOneGen a c d : Set (Fin 3 → ℤ)) by
    exact h (u 2).toNat u hu (Int.toNat_of_nonneg hdeg).symm
  intro n; induction n with
  | zero =>
    intro v hv hv0
    rw [hirzebruchSectionSubmonoid_eq_zero_of_deg_zero hv (by simpa using hv0)]; exact zero_mem _
  | succ n ih =>
    intro v hv hvn
    let y₁ : ℤ := min (d : ℤ) (v 1); let x₁ : ℤ := min ((a : ℤ) * y₁) (v 0 + (n : ℤ) * c)
    let g : Fin 3 → ℤ := ![x₁, y₁, 1]; let r : Fin 3 → ℤ := ![v 0 - x₁, v 1 - y₁, (n : ℤ)]
    have hy₁_ge : 0 ≤ y₁ := le_min (by omega) hv.2.1
    have hy₁_le : y₁ ≤ (d : ℤ) := min_le_left _ _
    have hy₂_ge : 0 ≤ v 1 - y₁ := sub_nonneg.2 (min_le_right _ _)
    have hy₂_le : v 1 - y₁ ≤ (d : ℤ) * n := by
      have hvn' : v 1 ≤ (d : ℤ) * ((n : ℤ) + 1) := by
        have := hv.2.2.2; rw [hvn, Nat.cast_succ] at this; linarith
      rcases min_cases (d : ℤ) (v 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [show y₁ = (d : ℤ) from hmin]; linarith
      · rw [show y₁ = v 1 from hmin]; nlinarith
    have hx₁_ge : -(c : ℤ) ≤ x₁ :=
      le_min (by nlinarith) (by have := hv.1; rw [hvn, Nat.cast_succ] at this; linarith)
    have hx₁_le : x₁ ≤ (a : ℤ) * y₁ := min_le_left _ _
    have hx₂_ge : -(c : ℤ) * n ≤ v 0 - x₁ := by
      have : x₁ ≤ v 0 + (n : ℤ) * c := min_le_right _ _; linarith
    have hx₂_le : v 0 - x₁ ≤ (a : ℤ) * (v 1 - y₁) := by
      rcases min_cases ((a : ℤ) * y₁) (v 0 + (n : ℤ) * c) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [show x₁ = (a : ℤ) * y₁ from hmin]; linarith [hv.2.2.1]
      · rw [show x₁ = v 0 + (n : ℤ) * c from hmin]; nlinarith
    have hg : g ∈ AddSubmonoid.closure (hirzebruchDegreeOneGen a c d : Set (Fin 3 → ℤ)) :=
      AddSubmonoid.subset_closure (Finset.mem_coe.2 ((mem_hirzebruchDegreeOneGen_iff a c d).2
        ⟨⟨by simp [g]; linarith, by simp [g]; linarith,
          by simp [g]; linarith, by simp [g]; linarith⟩, rfl⟩))
    have hr : r ∈ AddSubmonoid.closure (hirzebruchDegreeOneGen a c d : Set (Fin 3 → ℤ)) :=
      ih r ⟨by simp [r]; linarith, by simp [r]; linarith,
        by simp [r]; linarith, by simp [r]; linarith⟩ rfl
    rw [show v = g + r by
      ext i; fin_cases i <;> [simp [g, r]; simp [g, r]; (simp [g, r, hvn]; ring)]]
    exact add_mem hg hr

/-- `hirzebruchSectionSubmonoid a c d` is finitely generated whenever `0 < d`. -/
theorem fg_hirzebruchSectionSubmonoid (a c : ℕ) {d : ℕ} (hd : 0 < d) :
    (hirzebruchSectionSubmonoid a c d).FG :=
  AddSubmonoid.isAddFG_iff.2
    ⟨hirzebruchDegreeOneGen a c d, closure_hirzebruchDegreeOneGen_eq a c hd⟩

/-- Exact facet-inequality presentation of `realCone (hirzebruchSectionSubmonoid a c d)`. -/
theorem mem_realCone_hirzebruchSectionSubmonoid_iff (a : ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    {x : Fin 3 → ℝ} :
    x ∈ PaperLib.AddMonoidAlgebra.realCone (hirzebruchSectionSubmonoid a c d) ↔
      0 ≤ x 0 + (c : ℝ) * x 2 ∧ 0 ≤ x 1 ∧
        0 ≤ -x 0 + (a : ℝ) * x 1 ∧ 0 ≤ -x 1 + (d : ℝ) * x 2 := by
  let S := hirzebruchSectionSubmonoid a c d; constructor
  · intro hx
    let K : PointedCone ℝ (Fin 3 → ℝ) :=
      { carrier := {y : Fin 3 → ℝ | 0 ≤ y 0 + (c : ℝ) * y 2 ∧ 0 ≤ y 1 ∧
          0 ≤ -y 0 + (a : ℝ) * y 1 ∧ 0 ≤ -y 1 + (d : ℝ) * y 2}
        add_mem' := fun {u v} hu hv ↦
          ⟨by simp; linarith [hu.1, hv.1], by simp; linarith [hu.2.1, hv.2.1],
            by simp; linarith [hu.2.2.1, hv.2.2.1], by simp; linarith [hu.2.2.2, hv.2.2.2]⟩
        zero_mem' := by simp
        smul_mem' := fun r _ hy ↦
          ⟨by change 0 ≤ (r : ℝ) * _ + (c : ℝ) * ((r : ℝ) * _); nlinarith [r.2, hy.1],
            by change 0 ≤ (r : ℝ) * _; nlinarith [r.2, hy.2.1],
            by change 0 ≤ -((r : ℝ) * _) + (a : ℝ) * ((r : ℝ) * _); nlinarith [r.2, hy.2.2.1],
            by change 0 ≤ -((r : ℝ) * _) + (d : ℝ) * ((r : ℝ) * _); nlinarith [r.2, hy.2.2.2]⟩ }
    exact (show PaperLib.AddMonoidAlgebra.realCone S ≤ K by
      rw [PaperLib.AddMonoidAlgebra.realCone_def, Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
      exact ⟨show (0 : ℝ) ≤ (u 0 : ℝ) + (c : ℝ) * (u 2 : ℝ) by exact_mod_cast hu.1,
        show (0 : ℝ) ≤ (u 1 : ℝ) by exact_mod_cast hu.2.1,
        show (0 : ℝ) ≤ -(u 0 : ℝ) + (a : ℝ) * (u 1 : ℝ) by exact_mod_cast hu.2.2.1,
        show (0 : ℝ) ≤ -(u 1 : ℝ) + (d : ℝ) * (u 2 : ℝ) by exact_mod_cast hu.2.2.2⟩) hx
  · rintro ⟨h1, h2, h3, h4⟩
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    rcases (show 0 ≤ x 2 by nlinarith).eq_or_lt with hx2_eq | hx2_pos
    · have hy0 : x 1 = 0 := by nlinarith
      have hx0 : x 0 = 0 := by nlinarith
      rw [show x = 0 by ext i; fin_cases i <;> [exact hx0; exact hy0; exact hx2_eq.symm]]
      exact zero_mem _
    · have hr₁ : (![-(c : ℤ), 0, 1] : Fin 3 → ℤ) ∈ S := by simp [S]
      have hr₂ : (![0, 0, 1] : Fin 3 → ℤ) ∈ S := by simp [S]
      have hr₃ : (![-(c : ℤ), (d : ℤ), 1] : Fin 3 → ℤ) ∈ S :=
        ⟨by simp, by simp,
          by simp only [Matrix.cons_val_zero, neg_neg, Matrix.cons_val_one]; positivity, by simp⟩
      have hr₄ : (![(a : ℤ) * d, (d : ℤ), 1] : Fin 3 → ℤ) ∈ S :=
        ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val, mul_one]; positivity,
          by simp, by simp, by simp⟩
      have hlam_ge : 0 ≤ x 2 - x 1 / (d : ℝ) := by
        have : x 1 / (d : ℝ) ≤ x 2 := (div_le_iff₀ hdR).2 (by linarith); linarith
      have hlam2_ge : 0 ≤ x 1 / (d : ℝ) := div_nonneg h2 hdR.le
      let pL : Fin 3 → ℝ :=
        (x 2 - x 1 / (d : ℝ)) • (fun i ↦ ((![-(c : ℤ), 0, 1] : Fin 3 → ℤ) i : ℝ)) +
          (x 1 / (d : ℝ)) • (fun i ↦ ((![-(c : ℤ), (d : ℤ), 1] : Fin 3 → ℤ) i : ℝ))
      let pR : Fin 3 → ℝ :=
        (x 2 - x 1 / (d : ℝ)) • (fun i ↦ ((![0, 0, 1] : Fin 3 → ℤ) i : ℝ)) +
          (x 1 / (d : ℝ)) • (fun i ↦ ((![(a : ℤ) * d, (d : ℤ), 1] : Fin 3 → ℤ) i : ℝ))
      have hpL : pL ∈ PaperLib.AddMonoidAlgebra.realCone S :=
        (PaperLib.AddMonoidAlgebra.realCone S).add_mem
          (Submodule.smul_mem _ ⟨_, hlam_ge⟩ (PaperLib.AddMonoidAlgebra.intCast_mem_realCone hr₁))
          (Submodule.smul_mem _ ⟨_, hlam2_ge⟩ (PaperLib.AddMonoidAlgebra.intCast_mem_realCone hr₃))
      have hpR : pR ∈ PaperLib.AddMonoidAlgebra.realCone S :=
        (PaperLib.AddMonoidAlgebra.realCone S).add_mem
          (Submodule.smul_mem _ ⟨_, hlam_ge⟩ (PaperLib.AddMonoidAlgebra.intCast_mem_realCone hr₂))
          (Submodule.smul_mem _ ⟨_, hlam2_ge⟩ (PaperLib.AddMonoidAlgebra.intCast_mem_realCone hr₄))
      have hden : 0 < (c : ℝ) * x 2 + (a : ℝ) * x 1 := by positivity
      let μ : ℝ := (x 0 + (c : ℝ) * x 2) / ((c : ℝ) * x 2 + (a : ℝ) * x 1)
      have hμ0 : 0 ≤ μ := div_nonneg h1 hden.le
      have hμ1 : 0 ≤ 1 - μ := by
        have hle1 : μ ≤ 1 := (div_le_one hden).2 (by linarith); linarith
      rw [show x = (1 - μ) • pL + μ • pR by
        ext i; fin_cases i <;>
          [change x 0 = (1 - μ) * pL 0 + μ * pR 0;
           change x 1 = (1 - μ) * pL 1 + μ * pR 1;
           change x 2 = (1 - μ) * pL 2 + μ * pR 2] <;>
          (simp only [pL, pR, μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_natCast, Int.cast_zero,
            Int.cast_one, Int.cast_mul]; field_simp [hdR.ne', hden.ne']; ring)]
      exact (PaperLib.AddMonoidAlgebra.realCone S).add_mem
        (Submodule.smul_mem _ ⟨1 - μ, hμ1⟩ hpL) (Submodule.smul_mem _ ⟨μ, hμ0⟩ hpR)

/-- `hirzebruchSectionSubmonoid a c d` is saturated in `ℤ³` for all `a : ℕ`, `0 < c`, `0 < d`. -/
theorem sat_hirzebruchSectionSubmonoid (a : ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (u : Fin 3 → ℤ)
    (hu : (fun i ↦ (u i : ℝ)) ∈
      PaperLib.AddMonoidAlgebra.realCone (hirzebruchSectionSubmonoid a c d)) :
    u ∈ hirzebruchSectionSubmonoid a c d := by
  obtain ⟨h1, h2, h3, h4⟩ := (mem_realCone_hirzebruchSectionSubmonoid_iff a hc hd).1 hu
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2,
    by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- The interior vector `(-1, 1, 2)` belongs to `hirzebruchSectionSubmonoid a c d`. -/
theorem interiorVec_mem_hirzebruchSectionSubmonoid (a : ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    (![-1, 1, 2] : Fin 3 → ℤ) ∈ hirzebruchSectionSubmonoid a c d := by
  simp only [mem_hirzebruchSectionSubmonoid_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; omega

/-- Every `w : Fin 3 → ℤ` can be shifted into `hirzebruchSectionSubmonoid a c d` by a natural
multiple of `(-1, 1, 2)`. -/
theorem exists_add_nsmul_mem_hirzebruchSectionSubmonoid (a : ℕ) {c d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (w : Fin 3 → ℤ) :
    ∃ n : ℕ, w + n • (![-1, 1, 2] : Fin 3 → ℤ) ∈ hirzebruchSectionSubmonoid a c d := by
  let M : ℤ := |w 0| + (c : ℤ) * |w 2| + |w 1| + (a : ℤ) * |w 1| + (d : ℤ) * |w 2|
  have hM : 0 ≤ M := by positivity
  refine ⟨M.toNat, ?_⟩
  have hn : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM
  have hw0 := abs_le.1 (le_refl |w 0|); have hw1 := abs_le.1 (le_refl |w 1|)
  have hw2 := abs_le.1 (le_refl |w 2|)
  have h0 : (w + M.toNat • (![-1, 1, 2] : Fin 3 → ℤ)) 0 = w 0 - M := by simp [hn]; ring
  have h1 : (w + M.toNat • (![-1, 1, 2] : Fin 3 → ℤ)) 1 = w 1 + M := by simp [hn]
  have h2 : (w + M.toNat • (![-1, 1, 2] : Fin 3 → ℤ)) 2 = w 2 + 2 * M := by simp [hn]; ring
  rw [mem_hirzebruchSectionSubmonoid_iff, h0, h1, h2]
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have ha0 : (0 : ℤ) ≤ a := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `hirzebruchSectionSubmonoid a c d` has full rank (`S - S = ℤ³`) for all `0 < c`, `0 < d`. -/
theorem full_hirzebruchSectionSubmonoid (a : ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∀ w : Fin 3 → ℤ, ∃ s ∈ hirzebruchSectionSubmonoid a c d,
      w + s ∈ hirzebruchSectionSubmonoid a c d := fun w ↦ by
  obtain ⟨n, hn⟩ := exists_add_nsmul_mem_hirzebruchSectionSubmonoid a hc hd w
  exact ⟨n • (![-1, 1, 2] : Fin 3 → ℤ),
    nsmul_mem (interiorVec_mem_hirzebruchSectionSubmonoid a hc hd) n, hn⟩

/-- **Exact $F$-signature polytope of `hirzebruchSectionSubmonoid a c d`**. -/
theorem fSignaturePolytope_hirzebruchSectionSubmonoid (a : ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    PaperLib.AddMonoidAlgebra.fSignaturePolytope (hirzebruchSectionSubmonoid a c d) =
      {p : Fin 3 → ℝ |
        (0 ≤ p 0 + (c : ℝ) * p 2 ∧ p 0 + (c : ℝ) * p 2 < 1) ∧
        (0 ≤ p 1 ∧ p 1 < 1) ∧
        (0 ≤ -p 0 + (a : ℝ) * p 1 ∧ -p 0 + (a : ℝ) * p 1 < 1) ∧
        (0 ≤ -p 1 + (d : ℝ) * p 2 ∧ -p 1 + (d : ℝ) * p 2 < 1)} := by
  ext p
  simp only [PaperLib.AddMonoidAlgebra.mem_fSignaturePolytope_iff,
    mem_realCone_hirzebruchSectionSubmonoid_iff a hc hd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hw⟩
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have ha0 : (0 : ℝ) ≤ a := by positivity
    refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩, ⟨h4, ?_⟩⟩
    · by_contra hge; push Not at hge
      have hm := hw ![-1, 0, 0] (by
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_neg, Int.cast_one, Int.cast_zero]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
      simp at hm
    · by_contra hge; push Not at hge
      have hm := hw ![-(a : ℤ), -1, (a : ℤ)] (by
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_neg, Int.cast_natCast, Int.cast_one]
        exact ⟨by nlinarith, by linarith, by linarith, by nlinarith⟩)
      simp at hm
    · by_contra hge; push Not at hge
      have hm := hw ![1, 0, 0] (by
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_one, Int.cast_zero]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
      simp at hm
    · by_contra hge; push Not at hge
      have hm := hw ![0, 1, 0] (by
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, Int.cast_one]
        exact ⟨by linarith, by linarith, by nlinarith, by linarith⟩)
      simp at hm
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩
    refine ⟨⟨h1a, h2a, h3a, h4a⟩, fun w ⟨hw1, hw2, hw3, hw4⟩ ↦ ?_⟩
    simp only [Pi.add_apply] at hw1 hw2 hw3 hw4
    have hi1 : (-1 : ℤ) < w 0 + (c : ℤ) * w 2 := by
      exact_mod_cast (by linarith : (-1 : ℝ) < (w 0 : ℝ) + (c : ℝ) * (w 2 : ℝ))
    have hi2 : (-1 : ℤ) < w 1 := by exact_mod_cast (by linarith : (-1 : ℝ) < (w 1 : ℝ))
    have hi3 : (-1 : ℤ) < -w 0 + (a : ℤ) * w 1 := by
      exact_mod_cast (by linarith : (-1 : ℝ) < -(w 0 : ℝ) + (a : ℝ) * (w 1 : ℝ))
    have hi4 : (-1 : ℤ) < -w 1 + (d : ℤ) * w 2 := by
      exact_mod_cast (by linarith : (-1 : ℝ) < -(w 1 : ℝ) + (d : ℝ) * (w 2 : ℝ))
    exact ⟨by omega, by omega, by omega, by omega⟩
end SectionSubmonoid
end AlgebraicGeometry.Toric

/-! ### 4. Torus-Point Localization and Regularity -/

namespace MvPolynomial

/-- The prime ideal `q[X] + (X₀, …, X_{d-1})` of `MvPolynomial (Fin d) R`. -/
@[expose] noncomputable def mvPolyPointIdeal (R : Type*) [CommRing R] (d : ℕ) (q : Ideal R) :
    Ideal (MvPolynomial (Fin d) R) :=
  q.map C ⊔ Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) R))

theorem mvPolyPointIdeal_def (R : Type*) [CommRing R] (d : ℕ) (q : Ideal R) :
    mvPolyPointIdeal R d q =
      q.map C ⊔ Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) R)) := rfl

private noncomputable def shiftMvPolyEquiv (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial (Fin d) R ≃ₐ[R] MvPolynomial (Fin d) R :=
  AlgEquiv.ofAlgHom (aeval fun i : Fin d ↦ X i - 1) (aeval fun i : Fin d ↦ X i + 1)
    (by apply algHom_ext; intro i; simp) (by apply algHom_ext; intro i; simp)

private lemma ker_evalZero_eq_mvPolyPointIdeal (R : Type*) [CommRing R] (d : ℕ) (q : Ideal R) :
    RingHom.ker (eval₂Hom (Ideal.Quotient.mk q) (fun _ : Fin d ↦ (0 : R ⧸ q))) =
      mvPolyPointIdeal R d q := by
  classical
  rw [mvPolyPointIdeal_def]; ext p; rw [RingHom.mem_ker]
  have heval : eval₂Hom (Ideal.Quotient.mk q) (fun _ : Fin d ↦ (0 : R ⧸ q)) p =
      Ideal.Quotient.mk q (p.coeff 0) := by
    induction p using induction_on' with
    | monomial e r =>
      rw [eval₂Hom_monomial, coeff_monomial]
      by_cases he : e = 0
      · subst he; simp
      · obtain ⟨i, hi⟩ : ∃ i : Fin d, e i ≠ 0 := by by_contra! hall; exact he (Finsupp.ext hall)
        rw [show e.prod (fun _ k ↦ (0 : R ⧸ q) ^ k) = 0 from
            Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (zero_pow hi),
          mul_zero, ite_eq_right he, map_zero]
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, h₁, h₂, _root_.AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  rw [heval, Ideal.Quotient.eq_zero_iff_mem]; constructor
  · intro hp0
    rw [show p = C (p.coeff 0) + (p - C (p.coeff 0)) by ring]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp0))
      (Ideal.mem_sup_right ?_)
    set r := p - C (p.coeff 0)
    have hr0 : r.coeff 0 = 0 := by simp [r, _root_.AddMonoidAlgebra.coeff_sub, coeff_C]
    rw [r.as_sum]; refine Ideal.sum_mem _ fun e he ↦ ?_
    have he0 : e ≠ 0 := fun h ↦ by rw [mem_support_iff, h, hr0] at he; exact he rfl
    obtain ⟨i, hi⟩ : ∃ i : Fin d, e i ≠ 0 := by by_contra! hall; exact he0 (Finsupp.ext hall)
    have hexp : e = e - Finsupp.single i 1 + Finsupp.single i 1 := by
      ext j; by_cases hji : j = i
      · subst hji; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hji]
    rw [show monomial e (r.coeff e) = monomial (e - Finsupp.single i 1) (r.coeff e) * X i by
      rw [X, monomial_mul_monomial, mul_one, ← hexp]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro hp
    have hle : q.map C ⊔ Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) R)) ≤
        RingHom.ker (eval₂Hom (Ideal.Quotient.mk q) (fun _ : Fin d ↦ (0 : R ⧸ q))) :=
      sup_le (Ideal.map_le_iff_le_comap.2 fun r hr ↦ by
        simp [Ideal.Quotient.eq_zero_iff_mem.2 hr])
        (Ideal.span_le.2 fun _ ⟨i, hi⟩ ↦ by subst hi; simp)
    have hmem := hle hp
    rwa [RingHom.mem_ker, heval, Ideal.Quotient.eq_zero_iff_mem] at hmem

instance isPrime_mvPolyPointIdeal (R : Type*) [CommRing R] (d : ℕ) (q : Ideal R) [q.IsPrime] :
    (mvPolyPointIdeal R d q).IsPrime := by
  rw [← ker_evalZero_eq_mvPolyPointIdeal]
  let _ : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q; exact RingHom.ker_isPrime _
end MvPolynomial

namespace AddMonoidAlgebra
section TorusLocalization

/-- The torus-point evaluation homomorphism `R[M] →ₐ[R] R` sending `single m r ↦ r`. -/
@[expose] noncomputable def torusAugmentationAlgHom (R : Type*) [CommRing R] (M : Type*)
    [AddCommMonoid M] : AddMonoidAlgebra R M →ₐ[R] R := lift R R M 1

theorem torusAugmentationAlgHom_def (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] :
    torusAugmentationAlgHom R M = lift R R M 1 := rfl

@[simp, grind =] theorem torusAugmentationAlgHom_single (R : Type*) [CommRing R] (M : Type*)
    [AddCommMonoid M] (m : M) (r : R) : torusAugmentationAlgHom R M (single m r) = r := by
  simp [torusAugmentationAlgHom_def]

theorem torusAugmentationAlgHom_surjective (R : Type*) [CommRing R] (M : Type*)
    [AddCommMonoid M] : Function.Surjective (torusAugmentationAlgHom R M) :=
  fun r ↦ ⟨single 0 r, torusAugmentationAlgHom_single R M 0 r⟩

/-- The torus-point ideal `ker (ev₁ : R[M] → R)` of an additive monoid algebra. -/
@[expose] noncomputable def torusPointIdeal (R : Type*) [CommRing R] (M : Type*)
    [AddCommMonoid M] : Ideal (AddMonoidAlgebra R M) :=
  RingHom.ker (torusAugmentationAlgHom R M).toRingHom

theorem torusPointIdeal_def (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] :
    torusPointIdeal R M = RingHom.ker (torusAugmentationAlgHom R M).toRingHom := rfl

theorem isMaximal_torusPointIdeal (k : Type*) [Field k] (M : Type*) [AddCommMonoid M] :
    (torusPointIdeal k M).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (torusAugmentationAlgHom_surjective k M)

/-- The prime ideal `ker (R[M] → R → R/q)` of `R[M]` over a prime ideal `q : Ideal R`. -/
@[expose] noncomputable def torusPointIdealOver (R : Type*) [CommRing R] (M : Type*)
    [AddCommMonoid M] (q : Ideal R) : Ideal (AddMonoidAlgebra R M) :=
  RingHom.ker ((Ideal.Quotient.mk q).comp (torusAugmentationAlgHom R M).toRingHom)

theorem torusPointIdealOver_def (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M]
    (q : Ideal R) :
    torusPointIdealOver R M q =
      RingHom.ker ((Ideal.Quotient.mk q).comp (torusAugmentationAlgHom R M).toRingHom) := rfl

instance isPrime_torusPointIdealOver (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M]
    (q : Ideal R) [q.IsPrime] : (torusPointIdealOver R M q).IsPrime := by
  let _ : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q; exact RingHom.ker_isPrime _

/-- The prime ideal of `A ⊗[k] k[M]` corresponding to `q : Ideal A` paired with the torus point. -/
@[expose] noncomputable def tensorTorusPointIdeal (k A : Type*) [CommRing k] [CommRing A]
    [Algebra k A] (M : Type*) [AddCommMonoid M] (q : Ideal A) :
    Ideal (A ⊗[k] AddMonoidAlgebra k M) :=
  (torusPointIdealOver A M q).comap (scalarTensorEquiv k A (M := M)).toAlgHom.toRingHom

instance isPrime_tensorTorusPointIdeal (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    (M : Type*) [AddCommMonoid M] (q : Ideal A) [q.IsPrime] :
    (tensorTorusPointIdeal k A M q).IsPrime := Ideal.IsPrime.comap _

private lemma isLocalization_away_laurent_of_interior {R : Type*} [CommRing R] {d : ℕ}
    {S : AddSubmonoid (Fin d → ℤ)} {t : S}
    (ht : ∀ w : Fin d → ℤ, ∃ n : ℕ, w + n • (t : Fin d → ℤ) ∈ S) :
    let _ : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R (Fin d → ℤ)) :=
      (mapDomainAlgHom R R S.subtype).toRingHom.toAlgebra
    IsLocalization.Away (single t (1 : R)) (AddMonoidAlgebra R (Fin d → ℤ)) := by
  classical
  let ι : AddMonoidAlgebra R S →ₐ[R] AddMonoidAlgebra R (Fin d → ℤ) :=
    mapDomainAlgHom R R S.subtype
  let _ : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R (Fin d → ℤ)) := ι.toRingHom.toAlgebra
  refine IsLocalization.Away.mk (single t (1 : R)) ?_ ?_ ?_
  · refine isUnit_iff_exists_inv.2 ⟨single (-t.1) (1 : R), ?_⟩
    change ι (single t 1) * single (-t.1) 1 = 1; simp [ι, single_mul_single, one_def]
  · intro f
    let nOf (w : Fin d → ℤ) : ℕ := (ht w).choose; let N : ℕ := f.coeff.support.sup nOf
    have hmem : ∀ w ∈ f.coeff.support, w + N • t.1 ∈ S := fun w hw ↦ by
      rw [show w + N • t.1 = (w + nOf w • t.1) + (N - nOf w) • t.1 by
        rw [add_assoc, ← add_nsmul, Nat.add_sub_of_le (Finset.le_sup hw)]]
      exact S.add_mem (ht w).choose_spec (nsmul_mem t.2 _)
    refine ⟨N, ∑ w ∈ f.coeff.support.attach,
        single (⟨w.1 + N • t.1, hmem w.1 w.2⟩ : S) (f.coeff w.1), ?_⟩
    change f * (ι (single t 1)) ^ N = ι _
    rw [show (ι (single t (1 : R))) ^ N = single (N • t.1) (1 : R) by
      rw [← map_pow, single_pow, one_pow]; simp [ι], map_sum]
    conv_lhs => rw [← sum_coeff_single f, Finsupp.sum, Finset.sum_mul, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [ι, single_mul_single]
  · exact fun a b hab ↦ ⟨0, by simpa using mapDomain_injective Subtype.val_injective hab⟩

private def finsupNatToInt (d : ℕ) : (Fin d →₀ ℕ) →+ (Fin d → ℤ) where
  toFun e i := (e i : ℤ)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

private noncomputable def mvPolyToLaurent (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial (Fin d) R →ₐ[R] AddMonoidAlgebra R (Fin d → ℤ) :=
  mapDomainAlgHom R R (finsupNatToInt d)

private lemma mvPolyToLaurent_monomial (R : Type*) [CommRing R] (d : ℕ) (e : Fin d →₀ ℕ) (r : R) :
    mvPolyToLaurent R d (MvPolynomial.monomial e r) = single (fun i ↦ (e i : ℤ)) r :=
  mapDomain_single

private lemma mvPolyToLaurent_X (R : Type*) [CommRing R] (d : ℕ) (i : Fin d) :
    mvPolyToLaurent R d (MvPolynomial.X i) = single (Pi.single i (1 : ℤ)) (1 : R) := by
  rw [MvPolynomial.X, mvPolyToLaurent_monomial]; congr 1; ext j; by_cases h : j = i <;> simp [h]

private lemma mvPolyToLaurent_C (R : Type*) [CommRing R] (d : ℕ) (r : R) :
    mvPolyToLaurent R d (MvPolynomial.C r) = single 0 r := by
  change mvPolyToLaurent R d (MvPolynomial.monomial 0 r) = _; rw [mvPolyToLaurent_monomial]; congr 1

private lemma isLocalization_away_laurent_mvPolynomial (R : Type*) [CommRing R] (d : ℕ) :
    let _ : Algebra (MvPolynomial (Fin d) R) (AddMonoidAlgebra R (Fin d → ℤ)) :=
      (mvPolyToLaurent R d).toRingHom.toAlgebra
    IsLocalization.Away (∏ i : Fin d, MvPolynomial.X i : MvPolynomial (Fin d) R)
      (AddMonoidAlgebra R (Fin d → ℤ)) := by
  classical
  let φ := mvPolyToLaurent R d
  let _ : Algebra (MvPolynomial (Fin d) R) (AddMonoidAlgebra R (Fin d → ℤ)) := φ.toRingHom.toAlgebra
  have hprodX : φ (∏ i : Fin d, MvPolynomial.X i) = single (fun _ : Fin d ↦ (1 : ℤ)) (1 : R) := by
    rw [show (∏ i : Fin d, MvPolynomial.X i : MvPolynomial (Fin d) R) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) 1 by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod,
        show (Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ (1 : ℕ))).support = Finset.univ
          by ext i; simp]
      exact Finset.prod_congr rfl fun i _ ↦ by simp, mvPolyToLaurent_monomial]; congr 1
  refine IsLocalization.Away.mk (∏ i : Fin d, MvPolynomial.X i) ?_ ?_ ?_
  · refine isUnit_iff_exists_inv.2 ⟨single (fun _ : Fin d ↦ (-1 : ℤ)) (1 : R), ?_⟩
    change φ (∏ i : Fin d, MvPolynomial.X i) * single (fun _ : Fin d ↦ (-1 : ℤ)) 1 = 1
    rw [hprodX, single_mul_single, one_mul, one_def]; congr 1
  · intro f
    let N : ℕ := f.coeff.support.sup (fun w ↦ Finset.univ.sup (fun i : Fin d ↦ (-w i).toNat))
    have hnonneg : ∀ w ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ w i + (N : ℤ) := fun w hw i ↦ by
      have h1 : (-w i).toNat ≤ Finset.univ.sup (fun j : Fin d ↦ (-w j).toNat) :=
        Finset.le_sup (f := fun j : Fin d ↦ (-w j).toNat) (Finset.mem_univ i)
      have h2 := h1.trans (Finset.le_sup
        (f := fun w ↦ Finset.univ.sup fun j : Fin d ↦ (-w j).toNat) hw)
      omega
    refine ⟨N, ∑ w ∈ f.coeff.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i ↦ (w i + (N : ℤ)).toNat)) (f.coeff w), ?_⟩
    change f * (φ (∏ i : Fin d, MvPolynomial.X i)) ^ N = φ _
    rw [hprodX, single_pow, one_pow, map_sum]
    conv_lhs => rw [← sum_coeff_single f, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [mvPolyToLaurent_monomial, single_mul_single, mul_one]
    congr 1; ext i; simp [Int.toNat_of_nonneg (hnonneg w hw i)]
  · exact fun a b hab ↦ ⟨0, by
      simpa using mapDomain_injective (fun e₁ e₂ h ↦ by
        ext i; have hi : (e₁ i : ℤ) = (e₂ i : ℤ) := congrFun h i; exact_mod_cast hi) hab⟩

/-- Localizing `R[S]` away from an interior monomial `single t 1` yields `R[ℤᵈ]`. -/
noncomputable def localizationAwayInteriorEquivLaurent (R : Type*) [CommRing R] {d : ℕ}
    {S : AddSubmonoid (Fin d → ℤ)} {t : S}
    (ht : ∀ w : Fin d → ℤ, ∃ n : ℕ, w + n • (t : Fin d → ℤ) ∈ S) :
    Localization.Away (single t (1 : R)) ≃ₐ[R] AddMonoidAlgebra R (Fin d → ℤ) := by
  let ι : AddMonoidAlgebra R S →ₐ[R] AddMonoidAlgebra R (Fin d → ℤ) :=
    mapDomainAlgHom R R S.subtype
  let _ : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R (Fin d → ℤ)) := ι.toRingHom.toAlgebra
  have _ : IsScalarTower R (AddMonoidAlgebra R S) (AddMonoidAlgebra R (Fin d → ℤ)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have _ : IsLocalization.Away (single t (1 : R)) (AddMonoidAlgebra R (Fin d → ℤ)) :=
    isLocalization_away_laurent_of_interior ht
  exact (IsLocalization.algEquiv (Submonoid.powers (single t (1 : R)))
    (Localization.Away (single t (1 : R))) (AddMonoidAlgebra R (Fin d → ℤ))).restrictScalars R

private lemma map_primeCompl_eq_of_comap_eq {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {P : Ideal A} {Q : Ideal B} [P.IsPrime] [Q.IsPrime]
    (h : Q.comap e.toRingHom = P) : Submonoid.map e.toRingHom P.primeCompl = Q.primeCompl := by
  ext y; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ hy ↦ hx (by subst hxy; exact h ▸ hy), fun hy ↦ ⟨e.symm y, fun hx ↦ hy ?_,
    e.apply_symm_apply y⟩⟩
  have hx' : e.symm y ∈ Q.comap e.toRingHom := h.symm ▸ hx
  rw [Ideal.mem_comap] at hx'; simpa using hx'

private noncomputable def localizationAtPrimeEquivOfAway {R A B : Type*} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : A)
    (hloc : let _ : Algebra A B := f.toRingHom.toAlgebra; IsLocalization.Away x B)
    (Q : Ideal B) [Q.IsPrime] (P : Ideal A) [P.IsPrime] (hP : Q.comap f.toRingHom = P) :
    Localization.AtPrime P ≃ₐ[R] Localization.AtPrime Q := by
  let _ : Algebra A B := f.toRingHom.toAlgebra; have _ : IsLocalization.Away x B := hloc
  have _ : IsLocalization.AtPrime (Localization.AtPrime Q) P := by
    subst hP
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers x) (Localization.AtPrime Q) Q
  have _ : IsScalarTower R A (Localization.AtPrime Q) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q)]
      change algebraMap R (Localization.AtPrime Q) r =
        algebraMap B (Localization.AtPrime Q) (f (algebraMap R A r))
      rw [f.commutes, IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q)]
  exact (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime Q)).restrictScalars R

/-- **Torus-point localization equivalence**: localizing `R[S]` at `torusPointIdealOver R S q`
is `R`-algebra isomorphic to localizing `MvPolynomial (Fin d) R` at `mvPolyPointIdeal R d q`. -/
noncomputable def localizationAtPrimeTorusEquivMvPoly (R : Type*) [CommRing R] {d : ℕ}
    {S : AddSubmonoid (Fin d → ℤ)} {t : S}
    (ht : ∀ w : Fin d → ℤ, ∃ n : ℕ, w + n • (t : Fin d → ℤ) ∈ S)
    (q : Ideal R) [q.IsPrime] :
    Localization.AtPrime (torusPointIdealOver R S q) ≃ₐ[R]
      Localization.AtPrime (MvPolynomial.mvPolyPointIdeal R d q) := by
  let L := AddMonoidAlgebra R (Fin d → ℤ)
  let ι : AddMonoidAlgebra R S →ₐ[R] L := mapDomainAlgHom R R S.subtype
  let φ : MvPolynomial (Fin d) R →ₐ[R] L := mvPolyToLaurent R d
  let Q : Ideal L := torusPointIdealOver R (Fin d → ℤ) q
  let P : Ideal (AddMonoidAlgebra R S) := torusPointIdealOver R S q
  have hPeq : Q.comap ι.toRingHom = P := by
    ext f; simp only [Q, P, torusPointIdealOver_def, Ideal.mem_comap, RingHom.mem_ker,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hcomp : torusAugmentationAlgHom R (Fin d → ℤ) (ι f) = torusAugmentationAlgHom R S f := by
      induction f using induction with
      | zero => simp
      | single_add u r g _ _ ih =>
        rw [map_add, map_add, map_add, ih, torusAugmentationAlgHom_single]
        change torusAugmentationAlgHom R (Fin d → ℤ) (mapDomain S.subtype (single u r)) + _ = _
        rw [mapDomain_single, torusAugmentationAlgHom_single]
    rw [hcomp]
  let P₁ : Ideal (MvPolynomial (Fin d) R) := Q.comap φ.toRingHom
  have _ : P₁.IsPrime := Ideal.IsPrime.comap φ.toRingHom
  let e₁ := localizationAtPrimeEquivOfAway ι (single t (1 : R))
    (isLocalization_away_laurent_of_interior ht) Q P hPeq
  let e₂ := localizationAtPrimeEquivOfAway φ (∏ i : Fin d, MvPolynomial.X i)
    (isLocalization_away_laurent_mvPolynomial R d) Q P₁ rfl
  let M : Ideal (MvPolynomial (Fin d) R) := MvPolynomial.mvPolyPointIdeal R d q
  let sh := MvPolynomial.shiftMvPolyEquiv R d
  have hcomap : P₁.comap sh.toRingEquiv.toRingHom = M := by
    change P₁.comap sh.toAlgHom.toRingHom = MvPolynomial.mvPolyPointIdeal R d q
    rw [← MvPolynomial.ker_evalZero_eq_mvPolyPointIdeal]; ext p
    have hcomp :
        (((Ideal.Quotient.mk q).comp (torusAugmentationAlgHom R (Fin d → ℤ)).toRingHom).comp
          φ.toRingHom).comp sh.toAlgHom.toRingHom =
        MvPolynomial.eval₂Hom (Ideal.Quotient.mk q) (fun _ : Fin d ↦ (0 : R ⧸ q)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toAlgHom, MvPolynomial.eval₂Hom_C]
        rw [show sh (MvPolynomial.C r) = MvPolynomial.C r from sh.commutes r,
          mvPolyToLaurent_C, torusAugmentationAlgHom_single]
      · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toAlgHom, MvPolynomial.eval₂Hom_X']
        rw [show sh (MvPolynomial.X i) = MvPolynomial.X i - 1 by
            simp [sh, MvPolynomial.shiftMvPolyEquiv], map_sub, map_one, mvPolyToLaurent_X, map_sub,
          map_one, torusAugmentationAlgHom_single, sub_self, map_zero]
    simp only [P₁, Q, torusPointIdealOver_def, Ideal.mem_comap, RingHom.mem_ker,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hp := RingHom.congr_fun hcomp p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp; rw [hp]
  exact ((e₁.trans e₂.symm).trans (IsLocalization.algEquivOfAlgEquiv
    (Localization.AtPrime M) (Localization.AtPrime P₁) sh
    (map_primeCompl_eq_of_comap_eq sh.toRingEquiv hcomap)).symm)
end TorusLocalization
end AddMonoidAlgebra

namespace AlgebraicGeometry.Toric
section HirzebruchTorus
open AddMonoidAlgebra MvPolynomial

/-- The torus-point ideal `ker (ev₁ : k[S_{a,c,d}] → k)` of the Hirzebruch section ring. -/
@[expose] noncomputable def hirzebruchTorusPointIdeal (k : Type*) [CommRing k] (a c d : ℕ) :
    Ideal (AddMonoidAlgebra k (hirzebruchSectionSubmonoid a c d)) :=
  torusPointIdeal k (hirzebruchSectionSubmonoid a c d)

theorem hirzebruchTorusPointIdeal_def (k : Type*) [CommRing k] (a c d : ℕ) :
    hirzebruchTorusPointIdeal k a c d = torusPointIdeal k (hirzebruchSectionSubmonoid a c d) := rfl

theorem isMaximal_hirzebruchTorusPointIdeal (k : Type*) [Field k] (a c d : ℕ) :
    (hirzebruchTorusPointIdeal k a c d).IsMaximal :=
  isMaximal_torusPointIdeal k (hirzebruchSectionSubmonoid a c d)

instance isPrime_hirzebruchTorusPointIdeal (k : Type*) [Field k] (a c d : ℕ) :
    (hirzebruchTorusPointIdeal k a c d).IsPrime :=
  (isMaximal_hirzebruchTorusPointIdeal k a c d).isPrime

private noncomputable def hirzebruchTorusLocEquivMvPoly (k : Type*) [Field k] (a : ℕ)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    Localization.AtPrime (hirzebruchTorusPointIdeal k a c d) ≃ₐ[k]
      Localization.AtPrime (mvPolyPointIdeal k 3 (⊥ : Ideal k)) := by
  let t : hirzebruchSectionSubmonoid a c d :=
    ⟨![-1, 1, 2], interiorVec_mem_hirzebruchSectionSubmonoid a hc hd⟩
  have hbot : (torusPointIdealOver k (hirzebruchSectionSubmonoid a c d) (⊥ : Ideal k)).comap
      (RingEquiv.refl _).toRingHom = hirzebruchTorusPointIdeal k a c d := by
    ext f; simp [torusPointIdealOver_def, hirzebruchTorusPointIdeal_def, torusPointIdeal_def]
  exact (IsLocalization.algEquivOfAlgEquiv _ _ AlgEquiv.refl
    (AddMonoidAlgebra.map_primeCompl_eq_of_comap_eq (RingEquiv.refl _) hbot)).trans
    (localizationAtPrimeTorusEquivMvPoly k (t := t)
      (exists_add_nsmul_mem_hirzebruchSectionSubmonoid a hc hd) (⊥ : Ideal k))

/-- Localizing `k[S_{a,c,d}]` at `hirzebruchTorusPointIdeal k a c d` yields a regular local ring
over any field `k`, for all `a : ℕ`, `0 < c`, `0 < d`. -/
theorem isRegularLocalRing_localization_hirzebruchTorusPointIdeal (k : Type*) [Field k] (a : ℕ)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    IsRegularLocalRing (Localization.AtPrime (hirzebruchTorusPointIdeal k a c d)) :=
  IsRegularLocalRing.of_ringEquiv (hirzebruchTorusLocEquivMvPoly k a hc hd).symm.toRingEquiv

/-- The localization of `k[S_{a,c,d}]` at `hirzebruchTorusPointIdeal k a c d` has Krull dimension
`3` over any field `k`, for all `a : ℕ`, `0 < c`, `0 < d`. -/
theorem ringKrullDim_localization_hirzebruchTorusPointIdeal (k : Type*) [Field k] (a : ℕ)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ringKrullDim (Localization.AtPrime (hirzebruchTorusPointIdeal k a c d)) = 3 := by
  let M : Ideal (MvPolynomial (Fin 3) k) := mvPolyPointIdeal k 3 (⊥ : Ideal k)
  have _ : M.IsMaximal := by
    change (mvPolyPointIdeal k 3 (⊥ : Ideal k)).IsMaximal
    rw [← ker_evalZero_eq_mvPolyPointIdeal]
    let _ : Field (k ⧸ (⊥ : Ideal k)) := Ideal.Quotient.field ⊥
    refine RingHom.ker_isMaximal_of_surjective _ fun y ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨MvPolynomial.C r, by simp⟩
  rw [ringKrullDim_eq_of_ringEquiv (hirzebruchTorusLocEquivMvPoly k a hc hd).toRingEquiv,
    IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M),
    MvPolynomial.height_eq_natCard_of_isMaximal M]
  simp

/-- **Base-change torus-point localization**: localizing `A ⊗[k] k[S_{a,c,d}]` at
`tensorTorusPointIdeal k A S_{a,c,d} q` is `A`-algebra isomorphic to localizing
`MvPolynomial (Fin 3) A` at `mvPolyPointIdeal A 3 q`. -/
noncomputable def hirzebruchTensorTorusLocAlgEquiv (k A : Type*) [CommRing k] [CommRing A]
    [Algebra k A] (a : ℕ) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (q : Ideal A) [q.IsPrime] :
    Localization.AtPrime (tensorTorusPointIdeal k A (hirzebruchSectionSubmonoid a c d) q) ≃ₐ[A]
      Localization.AtPrime (mvPolyPointIdeal A 3 q) := by
  let S := hirzebruchSectionSubmonoid a c d
  let P : Ideal (AddMonoidAlgebra A S) := torusPointIdealOver A S q
  let eTensor := scalarTensorEquiv k A (M := S)
  have hcomap : P.comap eTensor.toRingEquiv.toRingHom = tensorTorusPointIdeal k A S q := rfl
  let e₁ : Localization.AtPrime (tensorTorusPointIdeal k A S q) ≃ₐ[A] Localization.AtPrime P :=
    IsLocalization.algEquivOfAlgEquiv (Localization.AtPrime (tensorTorusPointIdeal k A S q))
      (Localization.AtPrime P) eTensor
      (AddMonoidAlgebra.map_primeCompl_eq_of_comap_eq eTensor.toRingEquiv hcomap)
  let t : S := ⟨![-1, 1, 2], interiorVec_mem_hirzebruchSectionSubmonoid a hc hd⟩
  exact e₁.trans (localizationAtPrimeTorusEquivMvPoly A (t := t)
    (exists_add_nsmul_mem_hirzebruchSectionSubmonoid a hc hd) q)

end HirzebruchTorus

/-! ### 5. Concrete Witnesses on `ℋ₂` -/
section Witnesses
/-- `hirzebruchFan 2` is a nontrivial regular, complete fan with `4` rays and class group
`≃+ ℤ × ℤ`. -/
theorem hirzebruchFan_two_regular_complete :
    (hirzebruchFan 2).IsRegular ∧ (hirzebruchFan 2).IsComplete ∧
      Nat.card (hirzebruchFan 2).Ray = 4 ∧ Nontrivial (hirzebruchFan 2).ToricClassGroup :=
  ⟨isRegular_hirzebruchFan 2, isComplete_hirzebruchFan 2, card_ray_hirzebruchFan 2,
    (hirzebruchClassGroupEquiv 2).symm.injective.nontrivial⟩

/-- Concrete convexity separation witnesses on `ℋ₂`. -/
theorem hirzebruchSupportFunction_two_convexity_witnesses :
    ((hirzebruchSupportFunction 2 3 1).IsStrictlyUpperConvexOnMaximal ∧
      ¬ (hirzebruchSupportFunction 2 3 1).IsStrictlyUpperConvex) ∧
    (hirzebruchSupportFunction 2 3 2).IsStrictlyUpperConvex ∧
    ((hirzebruchSupportFunction 2 0 1).IsUpperConvex ∧
      ¬ (hirzebruchSupportFunction 2 0 1).IsStrictlyUpperConvexOnMaximal) ∧
    ¬ (hirzebruchSupportFunction 2 (-1) 1).IsUpperConvex := by
  refine ⟨⟨(isStrictlyUpperConvexOnMaximal_hirzebruchSupportFunction_iff 2 3 1).2 (by omega),
    by rw [isStrictlyUpperConvex_hirzebruchSupportFunction_iff]; omega⟩,
    (isStrictlyUpperConvex_hirzebruchSupportFunction_iff 2 3 2).2 (by omega),
    ⟨(isUpperConvex_hirzebruchSupportFunction_iff 2 0 1).2 (by omega),
      by rw [isStrictlyUpperConvexOnMaximal_hirzebruchSupportFunction_iff]; omega⟩,
    by rw [isUpperConvex_hirzebruchSupportFunction_iff]; omega⟩

/-- Concrete monoid and $F$-signature polytope witness on `hirzebruchSectionSubmonoid 2 3 1`. -/
theorem hirzebruchSectionSubmonoid_two_three_one_witness :
    Subsingleton (AddUnits (hirzebruchSectionSubmonoid 2 3 1)) ∧
    (hirzebruchSectionSubmonoid 2 3 1).FG ∧
    (![(0 : ℝ), 1 / 4, 1 / 4] : Fin 3 → ℝ) ∈
      PaperLib.AddMonoidAlgebra.fSignaturePolytope (hirzebruchSectionSubmonoid 2 3 1) ∧
    (![(0 : ℝ), 1, 1] : Fin 3 → ℝ) ∉
      PaperLib.AddMonoidAlgebra.fSignaturePolytope (hirzebruchSectionSubmonoid 2 3 1) := by
  refine ⟨subsingleton_addUnits_hirzebruchSectionSubmonoid 2 3 (by omega),
    fg_hirzebruchSectionSubmonoid 2 3 (by omega), ?_, ?_⟩
  · rw [fSignaturePolytope_hirzebruchSectionSubmonoid 2 (by omega) (by omega)]; norm_num
  · rw [fSignaturePolytope_hirzebruchSectionSubmonoid 2 (by omega) (by omega)]; norm_num
end Witnesses
end AlgebraicGeometry.Toric
