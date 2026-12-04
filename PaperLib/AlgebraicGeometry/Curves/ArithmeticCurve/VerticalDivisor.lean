module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.SpecialFiber.Divisor

import Mathlib.RingTheory.LaurentSeries
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Horizontal and Vertical Weil Divisors and Generic-Fiber Closure

For a morphism $f : X \to S$ onto an irreducible scheme $S$, codimension-one points of $X$ split
into *horizontal* prime divisors (mapping to the generic point of $S$, equivalently with dense
image closure) and *vertical* prime divisors. We construct the orthogonal idempotent
$\mathbb{Z}$-linear decomposition of $\mathrm{Div}(X)$ into horizontal and vertical submodules,
establish open-immersion Weil divisor pullback and Zariski-closure pushforward, and identify
generic-fiber divisor restriction and Zariski-closure splitting over a discrete valuation ring,
together with verticality of principal divisors of uniformizers and witnesses on
$\mathbb{P}^1_{F[[t]]}$.

## Main declarations

- `PaperLib.AlgebraicGeometry.Scheme.Hom.IsHorizontalPrime`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.IsVerticalPrime`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.horizontalPart`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.verticalPart`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.horizontalDivisors`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.verticalDivisors`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isCompl_horizontalDivisors_verticalDivisors`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.horizontalVerticalProdEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.nonneg_iff_horizontalPart_and_verticalPart`.
- `PaperLib.AlgebraicGeometry.codimensionOneEquivRange`,
  `PaperLib.AlgebraicGeometry.openImmersionDivisorPullback`,
  `PaperLib.AlgebraicGeometry.openImmersionDivisorPushforward`.
- `PaperLib.AlgebraicGeometry.range_genericFiberι_vertical_divisor`,
  `PaperLib.AlgebraicGeometry.genericFiberCodimensionOneEquivHorizontal`,
  `PaperLib.AlgebraicGeometry.genericFiberDivisorRestrict`,
  `PaperLib.AlgebraicGeometry.genericFiberDivisorClosure`,
  `PaperLib.AlgebraicGeometry.horizontalDivisorsLinearEquivGeneric`,
  `PaperLib.AlgebraicGeometry.quotientVerticalDivisorsLinearEquivGeneric`.
- `PaperLib.AlgebraicGeometry.Scheme.Hom.isVerticalPrime_iff_eq_closedPoint`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.finite_setOf_isVerticalPrime`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.principalDivisor_appTop_mem_verticalDivisors`.
- `PaperLib.AlgebraicGeometry.specialFiberProjectiveLinePowerSeriesIso`,
  `PaperLib.AlgebraicGeometry.specialFiberProjectiveLinePowerSeriesIso_hom_comp`,
  `PaperLib.AlgebraicGeometry.existsUnique_specialFiber_codimOne_projectiveLine_powerSeries`.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Scheme.Hom

section IrreducibleTarget

variable {X S : Scheme.{u}} (f : X ⟶ S) [IrreducibleSpace S]

/-- A codimension-one point `ξ` of `X` is horizontal over `S` if `f ξ = genericPoint S`. -/
def IsHorizontalPrime (ξ : CodimensionOnePoint X) : Prop := f ξ = genericPoint S

/-- Definitional equality for `IsHorizontalPrime`. -/
lemma isHorizontalPrime_def (ξ : CodimensionOnePoint X) :
    IsHorizontalPrime f ξ = (f ξ = genericPoint S) := by rfl

/-- A codimension-one point `ξ` of `X` is horizontal over `S` iff `f ξ = genericPoint S`. -/
@[simp, grind =] lemma isHorizontalPrime_iff (ξ : CodimensionOnePoint X) :
    IsHorizontalPrime f ξ ↔ f ξ = genericPoint S := Iff.rfl

/-- A codimension-one point `ξ` of `X` is vertical over `S` if `f ξ ≠ genericPoint S`. -/
def IsVerticalPrime (ξ : CodimensionOnePoint X) : Prop := f ξ ≠ genericPoint S

/-- Definitional equality for `IsVerticalPrime`. -/
lemma isVerticalPrime_def (ξ : CodimensionOnePoint X) :
    IsVerticalPrime f ξ = (f ξ ≠ genericPoint S) := by rfl

/-- A codimension-one point `ξ` of `X` is vertical over `S` iff `f ξ ≠ genericPoint S`. -/
@[simp, grind =] lemma isVerticalPrime_iff (ξ : CodimensionOnePoint X) :
    IsVerticalPrime f ξ ↔ f ξ ≠ genericPoint S := Iff.rfl

/-- Verticality of a codimension-one point over `S` is the negation of horizontality. -/
theorem isVerticalPrime_iff_not_isHorizontalPrime (ξ : CodimensionOnePoint X) :
    IsVerticalPrime f ξ ↔ ¬ IsHorizontalPrime f ξ := Iff.rfl

/-- Non-verticality of a codimension-one point over `S` is equivalent to horizontality. -/
lemma not_isVerticalPrime_iff (ξ : CodimensionOnePoint X) :
    ¬ IsVerticalPrime f ξ ↔ IsHorizontalPrime f ξ := not_not

/-- A codimension-one point `ξ` of `X` is horizontal over `S` iff `closure {f ξ} = Set.univ`. -/
theorem isHorizontalPrime_iff_closure_singleton_eq_univ (ξ : CodimensionOnePoint X) :
    IsHorizontalPrime f ξ ↔ closure ({f ξ} : Set S) = Set.univ :=
  ⟨fun h ↦ (isHorizontalPrime_iff f ξ).mp h ▸ genericPoint_closure S,
   fun h ↦ (isHorizontalPrime_iff f ξ).mpr ((isGenericPoint_def.mpr h).eq (genericPoint_spec S))⟩

/-- Dominance criterion: `ξ` is horizontal over `S` iff `f '' closure {ξ}` is dense in `S`. -/
theorem isHorizontalPrime_iff_dense_image_closure (ξ : CodimensionOnePoint X) :
    IsHorizontalPrime f ξ ↔ Dense (f '' closure ({(ξ : X)} : Set X)) := by
  rw [isHorizontalPrime_iff_closure_singleton_eq_univ, dense_iff_closure_eq,
    closure_image_closure f.continuous, Set.image_singleton]

private noncomputable def filterDivisorLinearMap (p : CodimensionOnePoint X → Prop) :
    SchemeWeilDivisor X →ₗ[ℤ] SchemeWeilDivisor X :=
  let _ : DecidablePred p := Classical.decPred p
  { toFun := Finsupp.filter p
    map_add' := fun _ _ ↦ Finsupp.filter_add
    map_smul' := fun n D ↦ Finsupp.ext fun ξ ↦ by
      change (Finsupp.filter p (n • D)) ξ = n * (Finsupp.filter p D) ξ
      rw [Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_ite, mul_zero] }

/-- The horizontal part `D_hor` of a Weil divisor `D` on `X` relative to `f : X ⟶ S`. -/
noncomputable def horizontalPart : SchemeWeilDivisor X →ₗ[ℤ] SchemeWeilDivisor X :=
  filterDivisorLinearMap (IsHorizontalPrime f)

/-- Definitional equality expressing `horizontalPart f D` as a `Finsupp.filter`. -/
lemma horizontalPart_def (D : SchemeWeilDivisor X) :
    horizontalPart f D = @Finsupp.filter _ _ _ (IsHorizontalPrime f) (Classical.decPred _) D := by
  rw [horizontalPart, filterDivisorLinearMap]; rfl

/-- The vertical part `D_vert` of a Weil divisor `D` on `X` relative to `f : X ⟶ S`. -/
noncomputable def verticalPart : SchemeWeilDivisor X →ₗ[ℤ] SchemeWeilDivisor X :=
  filterDivisorLinearMap (IsVerticalPrime f)

/-- Definitional equality expressing `verticalPart f D` as a `Finsupp.filter`. -/
lemma verticalPart_def (D : SchemeWeilDivisor X) :
    verticalPart f D = @Finsupp.filter _ _ _ (IsVerticalPrime f) (Classical.decPred _) D := by
  rw [verticalPart, filterDivisorLinearMap]; rfl

/-- At a horizontal codimension-one point `ξ`, `horizontalPart f D` has the same coefficient as
`D`. -/
@[grind =] lemma coeff_horizontalPart_of_isHorizontalPrime (D : SchemeWeilDivisor X)
    {ξ : CodimensionOnePoint X} (hξ : IsHorizontalPrime f ξ) :
    WeilDivisor.coeff (horizontalPart f D) ξ = WeilDivisor.coeff D ξ := by
  change (horizontalPart f D) ξ = D ξ; rw [horizontalPart_def]
  exact @Finsupp.filter_apply_pos _ _ _ (IsHorizontalPrime f) (Classical.decPred _) D ξ hξ

/-- At a vertical codimension-one point `ξ`, the coefficient of `horizontalPart f D` is `0`. -/
@[grind =] lemma coeff_horizontalPart_of_isVerticalPrime (D : SchemeWeilDivisor X)
    {ξ : CodimensionOnePoint X} (hξ : IsVerticalPrime f ξ) :
    WeilDivisor.coeff (horizontalPart f D) ξ = 0 := by
  change (horizontalPart f D) ξ = 0; rw [horizontalPart_def]
  exact @Finsupp.filter_apply_neg _ _ _ (IsHorizontalPrime f) (Classical.decPred _) D ξ hξ

/-- At a vertical codimension-one point `ξ`, `verticalPart f D` has the same coefficient as
`D`. -/
@[grind =] lemma coeff_verticalPart_of_isVerticalPrime (D : SchemeWeilDivisor X)
    {ξ : CodimensionOnePoint X} (hξ : IsVerticalPrime f ξ) :
    WeilDivisor.coeff (verticalPart f D) ξ = WeilDivisor.coeff D ξ := by
  change (verticalPart f D) ξ = D ξ; rw [verticalPart_def]
  exact @Finsupp.filter_apply_pos _ _ _ (IsVerticalPrime f) (Classical.decPred _) D ξ hξ

/-- At a horizontal codimension-one point `ξ`, the coefficient of `verticalPart f D` is `0`. -/
@[grind =] lemma coeff_verticalPart_of_isHorizontalPrime (D : SchemeWeilDivisor X)
    {ξ : CodimensionOnePoint X} (hξ : IsHorizontalPrime f ξ) :
    WeilDivisor.coeff (verticalPart f D) ξ = 0 := by
  change (verticalPart f D) ξ = 0; rw [verticalPart_def]
  exact @Finsupp.filter_apply_neg _ _ _ (IsVerticalPrime f) (Classical.decPred _) D ξ
    (not_not.mpr hξ)

/-- The horizontal part of a prime Weil divisor at a horizontal point `ξ` is itself. -/
lemma horizontalPart_ofPoint_of_isHorizontalPrime {ξ : CodimensionOnePoint X}
    (hξ : IsHorizontalPrime f ξ) :
    horizontalPart f (WeilDivisor.ofPoint ξ) = WeilDivisor.ofPoint ξ :=
  WeilDivisor.ext fun η ↦ by
    by_cases hhor : IsHorizontalPrime f η
    · exact coeff_horizontalPart_of_isHorizontalPrime f _ hhor
    · rw [coeff_horizontalPart_of_isVerticalPrime f _ hhor,
        WeilDivisor.coeff_ofPoint_of_ne fun h : η = ξ ↦ hhor (h.symm ▸ hξ)]

/-- The horizontal part of a prime Weil divisor at a vertical point `ξ` is `0`. -/
lemma horizontalPart_ofPoint_of_isVerticalPrime {ξ : CodimensionOnePoint X}
    (hξ : IsVerticalPrime f ξ) : horizontalPart f (WeilDivisor.ofPoint ξ) = 0 :=
  WeilDivisor.ext fun η ↦ by
    by_cases hhor : IsHorizontalPrime f η
    · rw [coeff_horizontalPart_of_isHorizontalPrime f _ hhor,
        WeilDivisor.coeff_ofPoint_of_ne fun h : η = ξ ↦ hξ (h ▸ hhor), WeilDivisor.coeff_zero]
    · rw [coeff_horizontalPart_of_isVerticalPrime f _ hhor, WeilDivisor.coeff_zero]

/-- The vertical part of a prime Weil divisor at a vertical point `ξ` is itself. -/
lemma verticalPart_ofPoint_of_isVerticalPrime {ξ : CodimensionOnePoint X}
    (hξ : IsVerticalPrime f ξ) :
    verticalPart f (WeilDivisor.ofPoint ξ) = WeilDivisor.ofPoint ξ :=
  WeilDivisor.ext fun η ↦ by
    by_cases hhor : IsHorizontalPrime f η
    · rw [coeff_verticalPart_of_isHorizontalPrime f _ hhor,
        WeilDivisor.coeff_ofPoint_of_ne fun h : η = ξ ↦ hξ (h ▸ hhor)]
    · exact coeff_verticalPart_of_isVerticalPrime f _ hhor

/-- The vertical part of a prime Weil divisor at a horizontal point `ξ` is `0`. -/
lemma verticalPart_ofPoint_of_isHorizontalPrime {ξ : CodimensionOnePoint X}
    (hξ : IsHorizontalPrime f ξ) : verticalPart f (WeilDivisor.ofPoint ξ) = 0 :=
  WeilDivisor.ext fun η ↦ by
    by_cases hhor : IsHorizontalPrime f η
    · rw [coeff_verticalPart_of_isHorizontalPrime f _ hhor, WeilDivisor.coeff_zero]
    · rw [coeff_verticalPart_of_isVerticalPrime f _ hhor,
        WeilDivisor.coeff_ofPoint_of_ne fun h : η = ξ ↦ hhor (h.symm ▸ hξ), WeilDivisor.coeff_zero]

/-- Every Weil divisor on `X` is the sum of its horizontal and vertical parts over `S`. -/
@[simp, grind =] theorem horizontalPart_add_verticalPart (D : SchemeWeilDivisor X) :
    horizontalPart f D + verticalPart f D = D :=
  WeilDivisor.ext fun ξ ↦ by
    rw [WeilDivisor.coeff_add]
    by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_horizontalPart_of_isHorizontalPrime f D hξ,
        coeff_verticalPart_of_isHorizontalPrime f D hξ, add_zero]
    · rw [coeff_horizontalPart_of_isVerticalPrime f D hξ,
        coeff_verticalPart_of_isVerticalPrime f D hξ, zero_add]

/-- The horizontal-part endomorphism of `SchemeWeilDivisor X` is idempotent. -/
@[simp, grind =] theorem horizontalPart_idem (D : SchemeWeilDivisor X) :
    horizontalPart f (horizontalPart f D) = horizontalPart f D :=
  WeilDivisor.ext fun ξ ↦ by
    by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_horizontalPart_of_isHorizontalPrime f _ hξ]
    · rw [coeff_horizontalPart_of_isVerticalPrime f _ hξ,
        coeff_horizontalPart_of_isVerticalPrime f _ hξ]

/-- The vertical-part endomorphism of `SchemeWeilDivisor X` is idempotent. -/
@[simp, grind =] theorem verticalPart_idem (D : SchemeWeilDivisor X) :
    verticalPart f (verticalPart f D) = verticalPart f D :=
  WeilDivisor.ext fun ξ ↦ by
    by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_verticalPart_of_isHorizontalPrime f _ hξ,
        coeff_verticalPart_of_isHorizontalPrime f _ hξ]
    · rw [coeff_verticalPart_of_isVerticalPrime f _ hξ]

/-- The horizontal part of any vertical part vanishes. -/
@[simp, grind =] theorem horizontalPart_verticalPart (D : SchemeWeilDivisor X) :
    horizontalPart f (verticalPart f D) = 0 :=
  WeilDivisor.ext fun ξ ↦ by
    by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_horizontalPart_of_isHorizontalPrime f _ hξ,
        coeff_verticalPart_of_isHorizontalPrime f _ hξ, WeilDivisor.coeff_zero]
    · rw [coeff_horizontalPart_of_isVerticalPrime f _ hξ, WeilDivisor.coeff_zero]

/-- The vertical part of any horizontal part vanishes. -/
@[simp, grind =] theorem verticalPart_horizontalPart (D : SchemeWeilDivisor X) :
    verticalPart f (horizontalPart f D) = 0 :=
  WeilDivisor.ext fun ξ ↦ by
    by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_verticalPart_of_isHorizontalPrime f _ hξ, WeilDivisor.coeff_zero]
    · rw [coeff_verticalPart_of_isVerticalPrime f _ hξ,
        coeff_horizontalPart_of_isVerticalPrime f _ hξ, WeilDivisor.coeff_zero]

/-- The `ℤ`-submodule of horizontal Weil divisors on `X` over `S` (`ker (verticalPart f)`). -/
noncomputable def horizontalDivisors : Submodule ℤ (SchemeWeilDivisor X) :=
  LinearMap.ker (verticalPart f)

/-- Definitional equality identifying `horizontalDivisors f` with `LinearMap.ker (verticalPart f)`.
-/
lemma horizontalDivisors_def : horizontalDivisors f = LinearMap.ker (verticalPart f) := by rfl

/-- A Weil divisor `D` lies in `horizontalDivisors f` iff `verticalPart f D = 0`. -/
@[simp, grind =] lemma mem_horizontalDivisors_iff {D : SchemeWeilDivisor X} :
    D ∈ horizontalDivisors f ↔ verticalPart f D = 0 := by
  rw [horizontalDivisors_def, LinearMap.mem_ker]

/-- A Weil divisor `D` is horizontal over `S` iff it equals its horizontal part. -/
lemma mem_horizontalDivisors_iff_horizontalPart_eq {D : SchemeWeilDivisor X} :
    D ∈ horizontalDivisors f ↔ horizontalPart f D = D :=
  ⟨fun h ↦ by
    have hsum := horizontalPart_add_verticalPart f D
    rwa [(mem_horizontalDivisors_iff f).mp h, add_zero] at hsum,
   fun h ↦ by rw [mem_horizontalDivisors_iff, ← h, verticalPart_horizontalPart]⟩

/-- A Weil divisor `D` is horizontal over `S` iff every point in `D.support` is horizontal. -/
lemma mem_horizontalDivisors_iff_support {D : SchemeWeilDivisor X} :
    D ∈ horizontalDivisors f ↔ ∀ ξ ∈ D.support, IsHorizontalPrime f ξ := by
  rw [mem_horizontalDivisors_iff]
  refine ⟨fun h ξ hξ ↦ not_not.mp fun hv ↦ (WeilDivisor.mem_support_iff.mp hξ) ?_,
    fun h ↦ WeilDivisor.ext fun ξ ↦ ?_⟩
  · rw [← coeff_verticalPart_of_isVerticalPrime f D hv, h, WeilDivisor.coeff_zero]
  · by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_verticalPart_of_isHorizontalPrime f D hξ, WeilDivisor.coeff_zero]
    · rw [coeff_verticalPart_of_isVerticalPrime f D hξ, WeilDivisor.coeff_zero]
      exact Decidable.byContradiction fun hne ↦ hξ (h ξ (WeilDivisor.mem_support_iff.mpr hne))

/-- The `ℤ`-submodule of vertical Weil divisors on `X` over `S` (`ker (horizontalPart f)`). -/
noncomputable def verticalDivisors : Submodule ℤ (SchemeWeilDivisor X) :=
  LinearMap.ker (horizontalPart f)

/-- Definitional equality identifying `verticalDivisors f` with `LinearMap.ker (horizontalPart f)`.
-/
lemma verticalDivisors_def : verticalDivisors f = LinearMap.ker (horizontalPart f) := by rfl

/-- A Weil divisor `D` lies in `verticalDivisors f` iff `horizontalPart f D = 0`. -/
@[simp, grind =] lemma mem_verticalDivisors_iff {D : SchemeWeilDivisor X} :
    D ∈ verticalDivisors f ↔ horizontalPart f D = 0 := by
  rw [verticalDivisors_def, LinearMap.mem_ker]

/-- A Weil divisor `D` is vertical over `S` iff it equals its vertical part. -/
lemma mem_verticalDivisors_iff_verticalPart_eq {D : SchemeWeilDivisor X} :
    D ∈ verticalDivisors f ↔ verticalPart f D = D :=
  ⟨fun h ↦ by
    have hsum := horizontalPart_add_verticalPart f D
    rwa [(mem_verticalDivisors_iff f).mp h, zero_add] at hsum,
   fun h ↦ by rw [mem_verticalDivisors_iff, ← h, horizontalPart_verticalPart]⟩

/-- A Weil divisor `D` is vertical over `S` iff every point in `D.support` is vertical. -/
lemma mem_verticalDivisors_iff_support {D : SchemeWeilDivisor X} :
    D ∈ verticalDivisors f ↔ ∀ ξ ∈ D.support, IsVerticalPrime f ξ := by
  rw [mem_verticalDivisors_iff]
  refine ⟨fun h ξ hξ hhor ↦ (WeilDivisor.mem_support_iff.mp hξ) ?_,
    fun h ↦ WeilDivisor.ext fun ξ ↦ ?_⟩
  · rw [← coeff_horizontalPart_of_isHorizontalPrime f D hhor, h, WeilDivisor.coeff_zero]
  · by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_horizontalPart_of_isHorizontalPrime f D hξ, WeilDivisor.coeff_zero]
      exact Decidable.byContradiction fun hne ↦ h ξ (WeilDivisor.mem_support_iff.mpr hne) hξ
    · rw [coeff_horizontalPart_of_isVerticalPrime f D hξ, WeilDivisor.coeff_zero]

/-- For any Weil divisor `D` on `X`, `horizontalPart f D` belongs to `horizontalDivisors f`. -/
lemma horizontalPart_mem_horizontalDivisors (D : SchemeWeilDivisor X) :
    horizontalPart f D ∈ horizontalDivisors f :=
  (mem_horizontalDivisors_iff f).mpr (verticalPart_horizontalPart f D)

/-- For any Weil divisor `D` on `X`, `verticalPart f D` belongs to `verticalDivisors f`. -/
lemma verticalPart_mem_verticalDivisors (D : SchemeWeilDivisor X) :
    verticalPart f D ∈ verticalDivisors f :=
  (mem_verticalDivisors_iff f).mpr (horizontalPart_verticalPart f D)

/-- Horizontal and vertical Weil divisors form complementary `ℤ`-submodules of
`SchemeWeilDivisor X`. -/
theorem isCompl_horizontalDivisors_verticalDivisors :
    IsCompl (horizontalDivisors f) (verticalDivisors f) :=
  IsCompl.of_eq
    (eq_bot_iff.mpr fun D ⟨hhor, hvert⟩ ↦ by
      rw [Submodule.mem_bot, ← horizontalPart_add_verticalPart f D,
        (mem_verticalDivisors_iff f).mp hvert, (mem_horizontalDivisors_iff f).mp hhor, add_zero])
    (eq_top_iff.mpr fun D _ ↦ by
      rw [← horizontalPart_add_verticalPart f D]
      exact Submodule.add_mem_sup (horizontalPart_mem_horizontalDivisors f D)
        (verticalPart_mem_verticalDivisors f D))

/-- Direct-sum `ℤ`-linear equivalence `Div_hor(X/S) × Div_vert(X/S) ≃ₗ[ℤ] Div(X)`. -/
noncomputable def horizontalVerticalProdEquiv :
    (horizontalDivisors f × verticalDivisors f) ≃ₗ[ℤ] SchemeWeilDivisor X :=
  LinearEquiv.ofLinearMap
    ((horizontalDivisors f).subtype.coprod (verticalDivisors f).subtype)
    (((horizontalPart f).codRestrict (horizontalDivisors f)
      (horizontalPart_mem_horizontalDivisors f)).prod
      ((verticalPart f).codRestrict (verticalDivisors f) (verticalPart_mem_verticalDivisors f)))
    (LinearMap.ext fun D ↦ horizontalPart_add_verticalPart f D)
    (LinearMap.ext fun p ↦ Prod.ext
      (Subtype.ext <| by
        simp [(mem_horizontalDivisors_iff_horizontalPart_eq f).mp p.1.2,
          (mem_verticalDivisors_iff f).mp p.2.2])
      (Subtype.ext <| by
        simp [(mem_horizontalDivisors_iff f).mp p.1.2,
          (mem_verticalDivisors_iff_verticalPart_eq f).mp p.2.2]))

/-- Evaluation formula for `horizontalVerticalProdEquiv f` as the sum of its two components. -/
@[simp, grind =]
lemma horizontalVerticalProdEquiv_apply (p : horizontalDivisors f × verticalDivisors f) :
    horizontalVerticalProdEquiv f p =
      (p.1 : SchemeWeilDivisor X) + (p.2 : SchemeWeilDivisor X) := by rfl

/-- The first component of `(horizontalVerticalProdEquiv f).symm D` is `horizontalPart f D`. -/
@[simp, grind =] lemma fst_horizontalVerticalProdEquiv_symm (D : SchemeWeilDivisor X) :
    (((horizontalVerticalProdEquiv f).symm D).1 : SchemeWeilDivisor X) = horizontalPart f D := by
  rfl

/-- The second component of `(horizontalVerticalProdEquiv f).symm D` is `verticalPart f D`. -/
@[simp, grind =] lemma snd_horizontalVerticalProdEquiv_symm (D : SchemeWeilDivisor X) :
    (((horizontalVerticalProdEquiv f).symm D).2 : SchemeWeilDivisor X) = verticalPart f D := by rfl

/-- Effectivity compatibility: `0 ≤ D` iff `0 ≤ horizontalPart f D` and `0 ≤ verticalPart f D`. -/
theorem nonneg_iff_horizontalPart_and_verticalPart (D : SchemeWeilDivisor X) :
    0 ≤ D ↔ 0 ≤ horizontalPart f D ∧ 0 ≤ verticalPart f D := by
  simp only [WeilDivisor.nonneg_iff]
  refine ⟨fun h ↦ ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩, fun ⟨hhor, hvert⟩ ξ ↦ ?_⟩
  · by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_horizontalPart_of_isHorizontalPrime f D hξ]; exact h ξ
    · rw [coeff_horizontalPart_of_isVerticalPrime f D hξ]
  · by_cases hξ : IsHorizontalPrime f ξ
    · rw [coeff_verticalPart_of_isHorizontalPrime f D hξ]
    · rw [coeff_verticalPart_of_isVerticalPrime f D hξ]; exact h ξ
  · by_cases hξ : IsHorizontalPrime f ξ
    · rw [← coeff_horizontalPart_of_isHorizontalPrime f D hξ]; exact hhor ξ
    · rw [← coeff_verticalPart_of_isVerticalPrime f D hξ]; exact hvert ξ

end IrreducibleTarget

end PaperLib.AlgebraicGeometry.Scheme.Hom

namespace PaperLib.AlgebraicGeometry

section OpenImmersion

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- An open immersion `j : U ⟶ X` identifies `U^(1)` with `{ξ : X^(1) // ξ ∈ Set.range j}`. -/
noncomputable def codimensionOneEquivRange :
    CodimensionOnePoint U ≃ {ξ : CodimensionOnePoint X // (ξ : X) ∈ Set.range j} where
  toFun u := ⟨⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩, ⟨u, rfl⟩⟩
  invFun ξ := ⟨ξ.2.choose, (coheight_eq_of_isOpenImmersion j).symm.trans <| by
    rw [ξ.2.choose_spec]; exact ξ.1.2⟩
  left_inv u := Subtype.ext (j.isOpenEmbedding.injective
    (Exists.choose_spec (⟨u, rfl⟩ : j u ∈ Set.range j)))
  right_inv ξ := Subtype.ext (Subtype.ext ξ.2.choose_spec)

/-- Underlying point in `X` of `codimensionOneEquivRange j u` is `j u`. -/
@[simp, grind =] lemma coe_codimensionOneEquivRange_apply (u : CodimensionOnePoint U) :
    (((codimensionOneEquivRange j u).1 : CodimensionOnePoint X) : X) = j u := by rfl

/-- Applying `j` to `(codimensionOneEquivRange j).symm ξ` recovers the underlying point `ξ` in
`X`. -/
@[simp, grind =] lemma coe_codimensionOneEquivRange_symm_apply
    (ξ : {ξ : CodimensionOnePoint X // (ξ : X) ∈ Set.range j}) :
    j ((codimensionOneEquivRange j).symm ξ : U) = (ξ.1 : X) := by
  rw [codimensionOneEquivRange]; exact ξ.2.choose_spec

/-- An open immersion `j : U ⟶ X` maps codimension-one points of `U` injectively into `X^(1)`. -/
lemma codimensionOneMap_injective :
    Function.Injective (fun u : CodimensionOnePoint U ↦
      (⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩ : CodimensionOnePoint X)) :=
  fun _ _ h ↦ Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))

/-- Restriction (pullback) `j^* : Div(X) →ₗ[ℤ] Div(U)` along an open immersion `j : U ⟶ X`. -/
noncomputable def openImmersionDivisorPullback :
    SchemeWeilDivisor X →ₗ[ℤ] SchemeWeilDivisor U where
  toFun := WeilDivisor.pullback (codimensionOneMap_injective j)
  map_add' := map_add _
  map_smul' n D := Finsupp.ext fun u ↦
    WeilDivisor.coeff_pullback (codimensionOneMap_injective j) (n • D) u

/-- Definitional equality expressing `openImmersionDivisorPullback j` via `WeilDivisor.pullback`. -/
lemma openImmersionDivisorPullback_def (D : SchemeWeilDivisor X) :
    openImmersionDivisorPullback j D =
      WeilDivisor.pullback (codimensionOneMap_injective j) D := by rfl

/-- Coefficient of `openImmersionDivisorPullback j D` at `u : CodimensionOnePoint U`. -/
@[simp, grind =]
lemma coeff_openImmersionDivisorPullback (D : SchemeWeilDivisor X) (u : CodimensionOnePoint U) :
    WeilDivisor.coeff (openImmersionDivisorPullback j D) u =
      WeilDivisor.coeff D ⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩ := by
  rw [openImmersionDivisorPullback_def, WeilDivisor.coeff_pullback]

/-- Pointwise value of `openImmersionDivisorPullback j D` at `u : CodimensionOnePoint U`. -/
@[simp, grind =]
lemma openImmersionDivisorPullback_apply (D : SchemeWeilDivisor X) (u : CodimensionOnePoint U) :
    openImmersionDivisorPullback j D u = D ⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩ :=
  coeff_openImmersionDivisorPullback j D u

/-- Zariski-closure extension (pushforward by zero) `j_* : Div(U) →ₗ[ℤ] Div(X)` along `j`. -/
noncomputable def openImmersionDivisorPushforward :
    SchemeWeilDivisor U →ₗ[ℤ] SchemeWeilDivisor X :=
  Finsupp.lmapDomain ℤ ℤ fun u : CodimensionOnePoint U ↦
    (⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩ : CodimensionOnePoint X)

/-- Definitional equality expressing `openImmersionDivisorPushforward j` via
`WeilDivisor.pushforward`. -/
lemma openImmersionDivisorPushforward_def (E : SchemeWeilDivisor U) :
    openImmersionDivisorPushforward j E = WeilDivisor.pushforward
      (fun u : CodimensionOnePoint U ↦ ⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩) E := by
  rw [openImmersionDivisorPushforward, WeilDivisor.pushforward_apply]; rfl

/-- `openImmersionDivisorPushforward j` sends the prime divisor at `u` to the prime divisor at
`j u`. -/
@[simp, grind =] lemma openImmersionDivisorPushforward_ofPoint (u : CodimensionOnePoint U) :
    openImmersionDivisorPushforward j (WeilDivisor.ofPoint u) =
      WeilDivisor.ofPoint ⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩ := by
  rw [openImmersionDivisorPushforward_def, WeilDivisor.pushforward_ofPoint]

/-- At `j u`, the coefficient of `openImmersionDivisorPushforward j E` equals the coefficient of
`E` at `u`. -/
@[simp, grind =]
lemma coeff_openImmersionDivisorPushforward_image (E : SchemeWeilDivisor U)
    (u : CodimensionOnePoint U) :
    WeilDivisor.coeff (openImmersionDivisorPushforward j E)
        ⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩ = WeilDivisor.coeff E u := by
  rw [openImmersionDivisorPushforward_def]
  have h := congrArg (fun D ↦ WeilDivisor.coeff D u)
    (WeilDivisor.pullback_pushforward (codimensionOneMap_injective j) E)
  rwa [WeilDivisor.coeff_pullback] at h

/-- Outside `Set.range j`, the coefficient of `openImmersionDivisorPushforward j E` is `0`. -/
@[simp, grind =]
lemma coeff_openImmersionDivisorPushforward_of_notMem_range (E : SchemeWeilDivisor U)
    {ξ : CodimensionOnePoint X} (hξ : (ξ : X) ∉ Set.range j) :
    WeilDivisor.coeff (openImmersionDivisorPushforward j E) ξ = 0 := by
  rw [openImmersionDivisorPushforward_def, WeilDivisor.pushforward_apply]
  exact Finsupp.mapDomain_of_notMem_range E ξ fun ⟨u, hu⟩ ↦ hξ ⟨u, congrArg Subtype.val hu⟩

/-- Restricting the Zariski-closure pushforward of any divisor on `U` along `j` recovers `E`. -/
@[simp, grind =]
theorem openImmersionDivisorPullback_pushforward (E : SchemeWeilDivisor U) :
    openImmersionDivisorPullback j (openImmersionDivisorPushforward j E) = E := by
  rw [openImmersionDivisorPullback_def, openImmersionDivisorPushforward_def,
    WeilDivisor.pullback_pushforward]

/-- Open-immersion Weil divisor pullback `j^* : Div(X) →ₗ[ℤ] Div(U)` is surjective. -/
theorem openImmersionDivisorPullback_surjective :
    Function.Surjective (openImmersionDivisorPullback j) :=
  Function.RightInverse.surjective (openImmersionDivisorPullback_pushforward j)

/-- Zariski-closure Weil divisor pushforward `j_* : Div(U) →ₗ[ℤ] Div(X)` is injective. -/
theorem openImmersionDivisorPushforward_injective :
    Function.Injective (openImmersionDivisorPushforward j) :=
  Function.LeftInverse.injective (openImmersionDivisorPullback_pushforward j)

/-- Open-immersion Weil divisor pullback preserves effectivity. -/
theorem openImmersionDivisorPullback_nonneg {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    0 ≤ openImmersionDivisorPullback j D := fun u ↦ by
  rw [openImmersionDivisorPullback_apply]; exact hD _

/-- Zariski-closure Weil divisor pushforward preserves and reflects effectivity. -/
@[simp, grind =]
theorem openImmersionDivisorPushforward_nonneg_iff (E : SchemeWeilDivisor U) :
    0 ≤ openImmersionDivisorPushforward j E ↔ 0 ≤ E :=
  ⟨fun h ↦ openImmersionDivisorPullback_pushforward j E ▸
    openImmersionDivisorPullback_nonneg j h,
   fun h ↦ openImmersionDivisorPushforward_def j E ▸ WeilDivisor.pushforward_nonneg h _⟩

/-- The kernel of `openImmersionDivisorPullback j` consists of divisors whose support in `X` is
disjoint from `Set.range j`. -/
theorem mem_ker_openImmersionDivisorPullback_iff (D : SchemeWeilDivisor X) :
    D ∈ LinearMap.ker (openImmersionDivisorPullback j) ↔
      Disjoint (Subtype.val '' (D.support : Set (CodimensionOnePoint X))) (Set.range j) := by
  rw [LinearMap.mem_ker, Set.disjoint_left]
  refine ⟨fun h ↦ ?_, fun h ↦ WeilDivisor.ext fun u ↦ ?_⟩
  · rintro _ ⟨ξ, hξ, rfl⟩ ⟨u, hu⟩
    let u' : CodimensionOnePoint U :=
      ⟨u, (coheight_eq_of_isOpenImmersion j).symm.trans (hu.symm ▸ ξ.2)⟩
    have hcoeff : WeilDivisor.coeff (openImmersionDivisorPullback j D) u' = 0 := by
      rw [h, WeilDivisor.coeff_zero]
    rw [coeff_openImmersionDivisorPullback] at hcoeff
    have hξeq :
        (⟨j u', (coheight_eq_of_isOpenImmersion j).trans u'.2⟩ : CodimensionOnePoint X) = ξ :=
      Subtype.ext hu
    exact (WeilDivisor.mem_support_iff.mp hξ) (hξeq ▸ hcoeff)
  · rw [coeff_openImmersionDivisorPullback, WeilDivisor.coeff_zero]
    by_contra hne
    exact h ⟨⟨j u, (coheight_eq_of_isOpenImmersion j).trans u.2⟩,
      WeilDivisor.mem_support_iff.mpr hne, rfl⟩ ⟨u, rfl⟩

end OpenImmersion

section GenericFiberRange

variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Over a domain `R` with fraction field `K`, `Set.range (genericFiberι R K f)` equals
`f ⁻¹' {genericPoint (Spec (.of R))}`. -/
theorem range_genericFiberι_vertical_divisor :
    Set.range (genericFiberι R K f) = f ⁻¹' {genericPoint (Spec (.of R))} :=
  calc Set.range (genericFiberι R K f)
      = Set.range (genericFiberι R K f ∘
          (genericFiberIsoFiberGenericPoint (R := .of R) (K := K) f).inv) :=
        ((genericFiberIsoFiberGenericPoint (R := .of R) (K := K) f).inv.surjective.range_comp
          _).symm
    _ = Set.range ((genericFiberIsoFiberGenericPoint (R := .of R) (K := K) f).inv ≫
          genericFiberι R K f) :=
        congrArg Set.range
          (funext fun x ↦ (_root_.AlgebraicGeometry.Scheme.Hom.comp_apply _ _ x).symm)
    _ = Set.range (f.fiberι (genericPoint (Spec (.of R)))) :=
        congrArg (fun g : f.fiber (genericPoint (Spec (.of R))) ⟶ X ↦ Set.range g)
          (genericFiberIsoFiberGenericPoint_inv_genericFiberι (R := .of R) (K := K) f)
    _ = f ⁻¹' {genericPoint (Spec (.of R))} :=
        _root_.AlgebraicGeometry.Scheme.Hom.range_fiberι f (genericPoint (Spec (.of R)))

end GenericFiberRange

section GenericFiberSplitting

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Codimension-one points of `(genericFiber R K f).left` correspond bijectively via
`genericFiberι R K f` to horizontal codimension-one points of `X` over `Spec R`. -/
noncomputable def genericFiberCodimensionOneEquivHorizontal :
    CodimensionOnePoint (genericFiber R K f).left ≃
      {ξ : CodimensionOnePoint X // Scheme.Hom.IsHorizontalPrime f ξ} :=
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  (codimensionOneEquivRange (genericFiberι R K f)).trans
    (Equiv.subtypeEquivRight fun ξ ↦ by
      rw [range_genericFiberι_vertical_divisor R K f, Set.mem_preimage, Set.mem_singleton_iff,
        Scheme.Hom.isHorizontalPrime_iff])

/-- Underlying point in `X` of `genericFiberCodimensionOneEquivHorizontal R K f u` is
`genericFiberι R K f u`. -/
@[grind =] lemma coe_genericFiberCodimensionOneEquivHorizontal_apply
    (u : CodimensionOnePoint (genericFiber R K f).left) :
    (((genericFiberCodimensionOneEquivHorizontal R K f u).1 : CodimensionOnePoint X) : X) =
      genericFiberι R K f u := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  rw [genericFiberCodimensionOneEquivHorizontal]
  exact coe_codimensionOneEquivRange_apply (genericFiberι R K f) u

/-- Applying `genericFiberι R K f` to `(genericFiberCodimensionOneEquivHorizontal R K f).symm ξ`
recovers the underlying point `ξ` in `X`. -/
@[grind =] lemma coe_genericFiberCodimensionOneEquivHorizontal_symm_apply
    (ξ : {ξ : CodimensionOnePoint X // Scheme.Hom.IsHorizontalPrime f ξ}) :
    genericFiberι R K f ((genericFiberCodimensionOneEquivHorizontal R K f).symm ξ :
        (genericFiber R K f).left) = (ξ.1 : X) := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  rw [genericFiberCodimensionOneEquivHorizontal]
  exact coe_codimensionOneEquivRange_symm_apply (genericFiberι R K f)
    ⟨ξ.1, (range_genericFiberι_vertical_divisor R K f).symm ▸ ξ.2⟩

/-- Restriction of Weil divisors from `X` to `(genericFiber R K f).left` over a DVR `R`. -/
noncomputable def genericFiberDivisorRestrict :
    SchemeWeilDivisor X →ₗ[ℤ] SchemeWeilDivisor (genericFiber R K f).left :=
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  openImmersionDivisorPullback (genericFiberι R K f)

/-- Definitional equality identifying `genericFiberDivisorRestrict R K f` with open-immersion
pullback along `genericFiberι R K f`. -/
lemma genericFiberDivisorRestrict_def :
    genericFiberDivisorRestrict R K f =
      @openImmersionDivisorPullback _ _ (genericFiberι R K f)
        (isOpenImmersion_genericFiberι R K f) := by rw [genericFiberDivisorRestrict]

/-- Coefficient of `genericFiberDivisorRestrict R K f D` at a generic-fiber codimension-one point
`u`. -/
@[grind =] lemma coeff_genericFiberDivisorRestrict (D : SchemeWeilDivisor X)
    (u : CodimensionOnePoint (genericFiber R K f).left) :
    WeilDivisor.coeff (genericFiberDivisorRestrict R K f D) u =
      WeilDivisor.coeff D (genericFiberCodimensionOneEquivHorizontal R K f u).1 := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  rw [genericFiberDivisorRestrict_def, coeff_openImmersionDivisorPullback]
  exact congrArg (WeilDivisor.coeff D)
    (Subtype.ext (coe_genericFiberCodimensionOneEquivHorizontal_apply R K f u).symm)

/-- Zariski-closure pushforward of Weil divisors from `(genericFiber R K f).left` to `X`. -/
noncomputable def genericFiberDivisorClosure :
    SchemeWeilDivisor (genericFiber R K f).left →ₗ[ℤ] SchemeWeilDivisor X :=
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  openImmersionDivisorPushforward (genericFiberι R K f)

/-- Definitional equality identifying `genericFiberDivisorClosure R K f` with open-immersion
pushforward along `genericFiberι R K f`. -/
lemma genericFiberDivisorClosure_def :
    genericFiberDivisorClosure R K f =
      @openImmersionDivisorPushforward _ _ (genericFiberι R K f)
        (isOpenImmersion_genericFiberι R K f) := by rw [genericFiberDivisorClosure]

/-- `genericFiberDivisorClosure R K f` sends the prime divisor at `u` to the prime divisor at its
horizontal image in `X`. -/
@[grind =]
lemma genericFiberDivisorClosure_ofPoint (u : CodimensionOnePoint (genericFiber R K f).left) :
    genericFiberDivisorClosure R K f (WeilDivisor.ofPoint u) =
      WeilDivisor.ofPoint (genericFiberCodimensionOneEquivHorizontal R K f u).1 := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  rw [genericFiberDivisorClosure_def, openImmersionDivisorPushforward_ofPoint]
  exact congrArg WeilDivisor.ofPoint
    (Subtype.ext (coe_genericFiberCodimensionOneEquivHorizontal_apply R K f u).symm)

/-- Restricting the Zariski-closure pushforward of a generic-fiber Weil divisor recovers it. -/
@[grind =]
theorem genericFiberDivisorRestrict_closure (E : SchemeWeilDivisor (genericFiber R K f).left) :
    genericFiberDivisorRestrict R K f (genericFiberDivisorClosure R K f E) = E := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  rw [genericFiberDivisorRestrict_def, genericFiberDivisorClosure_def,
    openImmersionDivisorPullback_pushforward]

/-- Generic-fiber Weil divisor restriction is surjective, split by Zariski-closure extension. -/
theorem genericFiberDivisorRestrict_surjective :
    Function.Surjective (genericFiberDivisorRestrict R K f) :=
  Function.RightInverse.surjective (genericFiberDivisorRestrict_closure R K f)

/-- Zariski closure of the generic-fiber restriction of `D` equals `Scheme.Hom.horizontalPart f D`.
-/
@[grind =]
lemma genericFiberDivisorClosure_restrict (D : SchemeWeilDivisor X) :
    genericFiberDivisorClosure R K f (genericFiberDivisorRestrict R K f D) =
      Scheme.Hom.horizontalPart f D := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  refine WeilDivisor.ext fun ξ ↦ ?_
  by_cases hξ : Scheme.Hom.IsHorizontalPrime f ξ
  · set u := (genericFiberCodimensionOneEquivHorizontal R K f).symm ⟨ξ, hξ⟩
    have hu : genericFiberι R K f (u : (genericFiber R K f).left) = (ξ : X) :=
      coe_genericFiberCodimensionOneEquivHorizontal_symm_apply R K f ⟨ξ, hξ⟩
    have hξeq : (⟨genericFiberι R K f u,
        (coheight_eq_of_isOpenImmersion (genericFiberι R K f)).trans u.2⟩ :
        CodimensionOnePoint X) = ξ := Subtype.ext hu
    rw [Scheme.Hom.coeff_horizontalPart_of_isHorizontalPrime f D hξ, ← hξeq,
      genericFiberDivisorClosure_def,
      coeff_openImmersionDivisorPushforward_image (genericFiberι R K f),
      coeff_genericFiberDivisorRestrict]
    exact congrArg (WeilDivisor.coeff D)
      (Subtype.ext (coe_genericFiberCodimensionOneEquivHorizontal_apply R K f u))
  · have hnot : (ξ : X) ∉ Set.range (genericFiberι R K f) := by
      rw [range_genericFiberι_vertical_divisor R K f]; exact hξ
    rw [Scheme.Hom.coeff_horizontalPart_of_isVerticalPrime f D hξ, genericFiberDivisorClosure_def,
      coeff_openImmersionDivisorPushforward_of_notMem_range (genericFiberι R K f) _ hnot]

/-- The kernel of generic-fiber Weil divisor restriction is `Scheme.Hom.verticalDivisors f`. -/
@[simp, grind =]
theorem ker_genericFiberDivisorRestrict :
    LinearMap.ker (genericFiberDivisorRestrict R K f) = Scheme.Hom.verticalDivisors f := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  ext D
  rw [genericFiberDivisorRestrict_def, mem_ker_openImmersionDivisorPullback_iff,
    range_genericFiberι_vertical_divisor R K f, Scheme.Hom.mem_verticalDivisors_iff_support,
      Set.disjoint_left]
  refine ⟨fun h ξ hξ ↦ h ⟨ξ, hξ, rfl⟩, ?_⟩
  rintro h _ ⟨ξ, hξ, rfl⟩ hmem
  exact h ξ hξ hmem

/-- The image of Zariski-closure pushforward from the generic fiber is
`Scheme.Hom.horizontalDivisors f`. -/
@[simp, grind =]
theorem range_genericFiberDivisorClosure :
    LinearMap.range (genericFiberDivisorClosure R K f) = Scheme.Hom.horizontalDivisors f := by
  ext D
  simp only [LinearMap.mem_range, Scheme.Hom.mem_horizontalDivisors_iff_horizontalPart_eq]
  exact ⟨fun ⟨E, hE⟩ ↦ by
      rw [← hE, ← genericFiberDivisorClosure_restrict R K f, genericFiberDivisorRestrict_closure],
    fun hD ↦ ⟨genericFiberDivisorRestrict R K f D,
      (genericFiberDivisorClosure_restrict R K f D).trans hD⟩⟩

/-- Generic-fiber restriction restricts to a `ℤ`-linear isomorphism
`Scheme.Hom.horizontalDivisors f ≃ₗ[ℤ] SchemeWeilDivisor (genericFiber R K f).left`. -/
noncomputable def horizontalDivisorsLinearEquivGeneric :
    Scheme.Hom.horizontalDivisors f ≃ₗ[ℤ] SchemeWeilDivisor (genericFiber R K f).left :=
  LinearEquiv.ofLinearMap
    (genericFiberDivisorRestrict R K f ∘ₗ (Scheme.Hom.horizontalDivisors f).subtype)
    ((genericFiberDivisorClosure R K f).codRestrict (Scheme.Hom.horizontalDivisors f) fun E ↦ by
      rw [← range_genericFiberDivisorClosure R K f]; exact LinearMap.mem_range_self _ E)
    (LinearMap.ext fun E ↦ genericFiberDivisorRestrict_closure R K f E)
    (LinearMap.ext fun D ↦ Subtype.ext <| by
      simpa using (genericFiberDivisorClosure_restrict R K f D.1).trans
        ((Scheme.Hom.mem_horizontalDivisors_iff_horizontalPart_eq f).mp D.2))

/-- Forward evaluation of `horizontalDivisorsLinearEquivGeneric R K f` as
`genericFiberDivisorRestrict R K f`. -/
@[grind =]
lemma horizontalDivisorsLinearEquivGeneric_apply (D : Scheme.Hom.horizontalDivisors f) :
    horizontalDivisorsLinearEquivGeneric R K f D = genericFiberDivisorRestrict R K f D.1 := by rfl

/-- Underlying divisor in `X` of `(horizontalDivisorsLinearEquivGeneric R K f).symm E` is
`genericFiberDivisorClosure R K f E`. -/
@[grind =]
lemma coe_horizontalDivisorsLinearEquivGeneric_symm_apply
    (E : SchemeWeilDivisor (genericFiber R K f).left) :
    ((horizontalDivisorsLinearEquivGeneric R K f).symm E : SchemeWeilDivisor X) =
      genericFiberDivisorClosure R K f E := by rfl

/-- `horizontalDivisorsLinearEquivGeneric` preserves and reflects effectivity. -/
theorem horizontalDivisorsLinearEquivGeneric_nonneg_iff (D : Scheme.Hom.horizontalDivisors f) :
    0 ≤ horizontalDivisorsLinearEquivGeneric R K f D ↔ 0 ≤ (D : SchemeWeilDivisor X) := by
  let _ : IsOpenImmersion (genericFiberι R K f) := isOpenImmersion_genericFiberι R K f
  rw [horizontalDivisorsLinearEquivGeneric_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ genericFiberDivisorRestrict_def R K f ▸
      openImmersionDivisorPullback_nonneg (genericFiberι R K f) h⟩
  have hpush : 0 ≤ genericFiberDivisorClosure R K f (genericFiberDivisorRestrict R K f D.1) := by
    rw [genericFiberDivisorClosure_def]
    exact (openImmersionDivisorPushforward_nonneg_iff (genericFiberι R K f) _).mpr h
  rwa [genericFiberDivisorClosure_restrict R K f,
    (Scheme.Hom.mem_horizontalDivisors_iff_horizontalPart_eq f).mp D.2] at hpush

/-- Generic-fiber restriction induces
`(SchemeWeilDivisor X ⧸ Scheme.Hom.verticalDivisors f) ≃ₗ[ℤ]
SchemeWeilDivisor (genericFiber R K f).left`. -/
noncomputable def quotientVerticalDivisorsLinearEquivGeneric :
    (SchemeWeilDivisor X ⧸ Scheme.Hom.verticalDivisors f) ≃ₗ[ℤ]
      SchemeWeilDivisor (genericFiber R K f).left :=
  (Submodule.quotEquivOfEq _ _ (ker_genericFiberDivisorRestrict R K f).symm).trans
    ((genericFiberDivisorRestrict R K f).quotKerEquivOfSurjective
      (genericFiberDivisorRestrict_surjective R K f))

/-- Evaluation of `quotientVerticalDivisorsLinearEquivGeneric R K f` on a quotient class
`Submodule.Quotient.mk D`. -/
@[grind =]
lemma quotientVerticalDivisorsLinearEquivGeneric_mk (D : SchemeWeilDivisor X) :
    quotientVerticalDivisorsLinearEquivGeneric R K f (Submodule.Quotient.mk D) =
      genericFiberDivisorRestrict R K f D := by
  rw [quotientVerticalDivisorsLinearEquivGeneric, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Inverse evaluation of `quotientVerticalDivisorsLinearEquivGeneric R K f` via
`genericFiberDivisorClosure R K f`. -/
@[grind =]
lemma quotientVerticalDivisorsLinearEquivGeneric_symm_apply
    (E : SchemeWeilDivisor (genericFiber R K f).left) :
    (quotientVerticalDivisorsLinearEquivGeneric R K f).symm E =
      Submodule.Quotient.mk (genericFiberDivisorClosure R K f E) := by
  apply (quotientVerticalDivisorsLinearEquivGeneric R K f).injective
  rw [LinearEquiv.apply_symm_apply, quotientVerticalDivisorsLinearEquivGeneric_mk,
    genericFiberDivisorRestrict_closure]

end GenericFiberSplitting

end PaperLib.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Scheme.Hom

section VerticalSpecialFiber

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- Over a one-dimensional local domain `R` with `maximalIdeal R ≠ ⊥`, `ξ` is vertical iff
`toBase ξ = closedPoint R`. -/
theorem isVerticalPrime_iff_eq_closedPoint (hR : maximalIdeal R ≠ ⊥) (ξ : CodimensionOnePoint X) :
    IsVerticalPrime toBase ξ ↔ toBase ξ = closedPoint R := by
  rw [isVerticalPrime_iff, genericPoint_eq_bot_of_affine (.of R)]
  exact ⟨fun hne ↦ (IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (toBase ξ)).resolve_left hne,
    fun heq hbot ↦ hR (congrArg PrimeSpectrum.asIdeal (heq ▸ hbot))⟩

/-- On a Noetherian integral scheme `X` over a one-dimensional local domain `R` with
`maximalIdeal R ≠ ⊥` and `toBase (genericPoint X) ≠ closedPoint R`, the set of vertical
codimension-one points is finite. -/
theorem finite_setOf_isVerticalPrime [IsIntegral X] [IsNoetherian X]
    (hR : maximalIdeal R ≠ ⊥) (hη : toBase (genericPoint X) ≠ closedPoint R) :
    {ξ : CodimensionOnePoint X | IsVerticalPrime toBase ξ}.Finite := by
  simp only [isVerticalPrime_iff_eq_closedPoint toBase hR]
  exact toBase.finite_setOf_base_eq_closedPoint hR hη

/-- On a Noetherian integral scheme `X` over a one-dimensional local domain `R` with
`toBase (genericPoint X) ≠ closedPoint R`, the principal Weil divisor of every nonzero
`π ∈ maximalIdeal R` is vertical over `Spec R`. -/
theorem principalDivisor_appTop_mem_verticalDivisors [IsIntegral X] [IsNoetherian X]
    (hη : toBase (genericPoint X) ≠ closedPoint R) {π : R}
    (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) :
    (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul (Units.mk0 _ (toBase.germToFunctionField_appTop_ne_zero hη hπ hπ0))) ∈
      verticalDivisors toBase := by
  rw [mem_verticalDivisors_iff_support]
  intro ξ hξ
  rw [isVerticalPrime_iff_eq_closedPoint toBase
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη)]
  exact (toBase.mem_support_principalDivisor_appTop hη hπ hπ0 ξ).mp hξ

end VerticalSpecialFiber

end PaperLib.AlgebraicGeometry.Scheme.Hom

namespace PaperLib.AlgebraicGeometry

section ProjectiveLinePowerSeriesWitnesses

variable (F : Type u) [Field F]

/-- Canonical isomorphism identifying the special fiber of `ℙ¹_{F⟦X⟧} → Spec F⟦X⟧` with
`ℙ¹_{κ(F⟦X⟧)}`. -/
noncomputable def specialFiberProjectiveLinePowerSeriesIso :
    (specialFiber (PowerSeries F)
      (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F)))).left ≅
    projectiveLine (ResidueField (PowerSeries F)) :=
  (isPullback_specialFiber (PowerSeries F)
    (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F)))).isoIsPullback _ _
    (projectiveLine.isPullback_baseChangeProjection (PowerSeries F)
      (ResidueField (PowerSeries F)))

/-- Compatibility of `specialFiberProjectiveLinePowerSeriesIso F` with the structure morphisms
to `Spec (ResidueField (PowerSeries F))`. -/
@[reassoc (attr := simp)]
theorem specialFiberProjectiveLinePowerSeriesIso_hom_comp :
    (specialFiberProjectiveLinePowerSeriesIso F).hom ≫
        (projectiveLine (ResidueField (PowerSeries F)) ↘
          Spec (.of (ResidueField (PowerSeries F)))) =
      (specialFiber (PowerSeries F)
        (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F)))).hom :=
  (isPullback_specialFiber (PowerSeries F)
    (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F)))).isoIsPullback_hom_snd _ _
    (projectiveLine.isPullback_baseChangeProjection (PowerSeries F)
      (ResidueField (PowerSeries F)))

/-- The special fiber of `ℙ¹_{F⟦X⟧} → Spec F⟦X⟧` contains a unique codimension-one point. -/
theorem existsUnique_specialFiber_codimOne_projectiveLine_powerSeries :
    ∃ η₀ : CodimensionOnePoint (projectiveLine (PowerSeries F)),
      {η : CodimensionOnePoint (projectiveLine (PowerSeries F)) |
        (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) η =
          closedPoint (PowerSeries F)} = {η₀} := by
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  have : Flat toBase := by have := SmoothOfRelativeDimension.smooth 1 toBase; infer_instance
  have : IsNoetherian (projectiveLine (PowerSeries F)) := isNoetherian_of_finiteType toBase
  have hR : maximalIdeal (PowerSeries F) ≠ ⊥ := IsDiscreteValuationRing.not_a_field (PowerSeries F)
  have hη := toBase.base_genericPoint_ne_closedPoint hR
  have : Nonempty (specialFiber (PowerSeries F) toBase).left :=
    ⟨(specialFiberProjectiveLinePowerSeriesIso F).inv
      (genericPoint (projectiveLine (ResidueField (PowerSeries F))))⟩
  have : IrreducibleSpace (specialFiber (PowerSeries F) toBase).left :=
    (specialFiberProjectiveLinePowerSeriesIso F).hom.isOpenEmbedding.irreducibleSpace
  let x₀ := specialFiberι (PowerSeries F) toBase
    (genericPoint (specialFiber (PowerSeries F) toBase).left)
  have hx₀ : toBase x₀ = closedPoint (PowerSeries F) := by
    have hx₀_mem : x₀ ∈ Set.range (specialFiberι (PowerSeries F) toBase) := ⟨_, rfl⟩
    rwa [range_specialFiberι] at hx₀_mem
  have hspec : ∀ y, toBase y = closedPoint (PowerSeries F) → x₀ ⤳ y := fun y hy ↦ by
    obtain ⟨z, rfl⟩ : y ∈ Set.range (specialFiberι (PowerSeries F) toBase) := by
      rwa [range_specialFiberι]
    exact (genericPoint_specializes z).map (specialFiberι (PowerSeries F) toBase).continuous
  have hmax : Maximal (fun y ↦ toBase y = closedPoint (PowerSeries F)) x₀ :=
    ⟨hx₀, fun y hy _ ↦ _root_.AlgebraicGeometry.Scheme.le_iff_specializes.mpr (hspec y hy)⟩
  refine ⟨⟨x₀, ((toBase.maximal_base_eq_closedPoint_iff hR hη).mp hmax).2⟩,
    Set.ext fun η ↦ ⟨fun hη_eq ↦ Set.mem_singleton_iff.mpr
      (CodimensionOnePoint.eq_of_specializes (hspec η hη_eq)).symm,
      fun h ↦ by cases h; exact hx₀⟩⟩

/-- Concrete positive vertical-divisor witness on `ℙ¹_{F⟦X⟧}` over `Spec F⟦X⟧`. -/
theorem exists_effective_ne_zero_verticalDivisor_projectiveLine :
    ∃ D : SchemeWeilDivisor (projectiveLine (PowerSeries F)),
      0 ≤ D ∧ D ≠ 0 ∧
        D ∈ Scheme.Hom.verticalDivisors
          (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) ∧
        D ∉ Scheme.Hom.horizontalDivisors
          (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) := by
  obtain ⟨η₀, huniq⟩ := existsUnique_specialFiber_codimOne_projectiveLine_powerSeries F
  have hvert : Scheme.Hom.IsVerticalPrime
      (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) η₀ :=
    (Scheme.Hom.isVerticalPrime_iff_eq_closedPoint
      (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F)))
      (IsDiscreteValuationRing.not_a_field (PowerSeries F)) η₀).mpr (huniq.ge rfl)
  have hne : WeilDivisor.ofPoint η₀ ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun E ↦ WeilDivisor.coeff E η₀) h0
  refine ⟨WeilDivisor.ofPoint η₀, WeilDivisor.ofPoint_nonneg η₀, hne, ?_, ?_⟩
  · rw [Scheme.Hom.mem_verticalDivisors_iff,
      Scheme.Hom.horizontalPart_ofPoint_of_isVerticalPrime _ hvert]
  · rw [Scheme.Hom.mem_horizontalDivisors_iff,
      Scheme.Hom.verticalPart_ofPoint_of_isVerticalPrime _ hvert]
    exact hne

/-- Concrete positive horizontal-divisor witness on `ℙ¹_{F⟦X⟧}` over `Spec F⟦X⟧`. -/
theorem exists_effective_ne_zero_horizontalDivisor_projectiveLine :
    ∃ D : SchemeWeilDivisor (projectiveLine (PowerSeries F)),
      0 ≤ D ∧ D ≠ 0 ∧
        D ∈ Scheme.Hom.horizontalDivisors
          (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) ∧
        D ∉ Scheme.Hom.verticalDivisors
          (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) := by
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  let e := (projectiveLine.isPullback_baseChangeProjection (PowerSeries F)
    (LaurentSeries F)).isoIsPullback _ _
      (isPullback_genericFiber (PowerSeries F) (LaurentSeries F) toBase)
  let p := projectiveLine.infinitySection (LaurentSeries F) (closedPoint (LaurentSeries F))
  have hp : IsClosed ({p} : Set (projectiveLine (LaurentSeries F))) :=
    isClosed_singleton_of_section (projectiveLine.infinitySection_over (LaurentSeries F))
  have hcod : coheight (e.hom p) = 1 :=
    (coheight_eq_of_isOpenImmersion e.hom).trans
      (coheight_eq_of_isClosed_of_smoothOfRelativeDimension
        (projectiveLine (LaurentSeries F) ↘ Spec (.of (LaurentSeries F))) hp)
  let u : CodimensionOnePoint
      (genericFiber (PowerSeries F) (LaurentSeries F) toBase).left := ⟨e.hom p, hcod⟩
  let ξ := (genericFiberCodimensionOneEquivHorizontal (PowerSeries F) (LaurentSeries F) toBase u).1
  have hhor : Scheme.Hom.IsHorizontalPrime toBase ξ :=
    (genericFiberCodimensionOneEquivHorizontal (PowerSeries F) (LaurentSeries F) toBase u).2
  have hne : WeilDivisor.ofPoint ξ ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun E ↦ WeilDivisor.coeff E ξ) h0
  refine ⟨WeilDivisor.ofPoint ξ, WeilDivisor.ofPoint_nonneg ξ, hne, ?_, ?_⟩
  · rw [Scheme.Hom.mem_horizontalDivisors_iff,
      Scheme.Hom.verticalPart_ofPoint_of_isHorizontalPrime _ hhor]
  · rw [Scheme.Hom.mem_verticalDivisors_iff,
      Scheme.Hom.horizontalPart_ofPoint_of_isHorizontalPrime _ hhor]
    exact hne

end ProjectiveLinePowerSeriesWitnesses

end PaperLib.AlgebraicGeometry
