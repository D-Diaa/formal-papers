module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.MultigradedProj
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sets.Opens
import PaperLib.RingTheory.GradedAlgebra.HomogeneousSubmonoid
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.BaseChange

/-!
# Serre Twisting Sheaves, Homogeneous Chart Cocycles, and `MultigradedProj` Chart Bridges

This module bridges the homogeneous chart trivializations and functorial pullback API of
`TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf` with the multigraded projective scheme
construction `AlgebraicGeometry.MultigradedProj` via the canonical `ℤ`-graded extension
`intGradedPiece`:

1. **Homogeneous chart transition cocycles**: `chartTransitionUnit` packages
   `g / f ∈ Γ(Proj 𝒜, U)ˣ` for `f, g ∈ 𝒜 1` and `U ≤ D₊(f) ⊓ D₊(g)`, proving
   `(g / f)^n • chartGenerator n f = chartGenerator n g`,
   `chartSections_transitionCocycle_eq`, and the overlap transition of `chartIso`.
2. **Functoriality, local fractions, and base-change naturality**:
   `twistingSheafMap_chartGenerator_simp`, `comap_chartTransitionUnit`, specialization to
   `Proj.baseChangeProjection`, open-cover characterizations of `TwistingSheaf.isLocallyFraction`,
   and `isLocallyFraction_pullback_iff`.
3. **`MultigradedProj` triple-overlap cocycle & rank-one `ℤ`-graded gluing compatibility**:
   `multigradedProj_tripleIso_cocycle`, `multigradedProj_pullbackιIso_glueCompat`, the rank-one
   (`ι = ℤ`, `intGradedPiece`) chart equivalence `rankOnePotionEquivAway`, gluing compatibility
   `rankOneMultigradedProj_glueCompat`, and `MultigradedProj ℱ ≅ Proj 𝒜` when degree-one charts
   cover.

## Main declarations

- `chartTransitionSection`, `chartTransitionUnit`, `chartSections_transitionCocycle_eq`,
  `chartIso_overlap_transition`
- `twistingSheafMap_chartGenerator_simp`, `comap_chartTransitionUnit`,
  `baseChangeMap_chartGenerator`, `pullbackTwistingSheafMap_baseChangeProjection_chartGenerator`,
  `isFraction_comapFun`, `isLocallyFraction_pullback_iff`
- `multigradedProjTripleTransition`, `multigradedProj_tripleIso_cocycle`,
  `multigradedProj_pullbackιIso_glueCompat`
- `intGradedPiece`, `intGradedPieceGradedRing`, `rankOneIngredient`, `rankOnePotionEquivAway`,
  `rankOneChartToProj`, `rankOneMultigradedProj_glueCompat`, `rankOneMultigradedProjToProj`,
  `isIso_rankOneMultigradedProjToProj_of_iSup_eq_top`
- Concrete non-vacuity and sharpness witnesses over `MvPolynomial (Fin 2) ℚ` and
  `MvPolynomial (Fin 2) ℤ`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry GradedRing HomogeneousSubmonoid

namespace AlgebraicGeometry.TwistingMultigradedInterop

/-! ### Section 1: Homogeneous Chart Transition Units and `chartSectionsLinearEquiv` Cocycles -/

section ChartTransitions

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

private lemma proj_section_ext {U : (Proj 𝒜).Opens} {a b : Γ(Proj 𝒜, U)}
    (h : ∀ x : U, (a.1 x).val = (b.1 x).val) : a = b :=
  Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ (h x)

private lemma proj_pow_val_apply {U : (Proj 𝒜).Opens} (a : Γ(Proj 𝒜, U)) (m : ℕ) (x : U) :
    (((a ^ m).1 x).val) = ((a.1 x).val) ^ m := by
  let _ := x.1.isPrime
  induction m with
  | zero =>
    simp only [pow_zero]
    change (1 : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal).val = 1
    exact HomogeneousLocalization.val_one
  | succ k ih =>
    rw [pow_succ, pow_succ]; change ((a ^ k).1 x * a.1 x).val = _
    rw [HomogeneousLocalization.val_mul, ih]

private lemma proj_zpow_val_apply {U : (Proj 𝒜).Opens} (u : Γ(Proj 𝒜, U)ˣ) (n : ℤ) (x : U) :
    ((((u ^ n : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)).1 x).val) =
      (((u : Γ(Proj 𝒜, U)).1 x).val) ^ n.toNat *
        ((((u⁻¹ : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)).1 x).val) ^ (-n).toNat := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast,
      show (-(m : ℤ)).toNat = 0 by omega, pow_zero, mul_one]
    exact proj_pow_val_apply (u : Γ(Proj 𝒜, U)) m x
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      show (Int.negSucc m).toNat = 0 by rfl, show (-Int.negSucc m).toNat = m + 1 by rfl,
      pow_zero, one_mul]
    exact proj_pow_val_apply ((u⁻¹ : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)) (m + 1) x

/-- The chart transition regular section `g / f ∈ Γ(Proj 𝒜, U)` for degree-one homogeneous
elements `f, g ∈ 𝒜 1` on any open `U ≤ Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g`. -/
def chartTransitionSection {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (_hUg : U ≤ Proj.basicOpen 𝒜 g) :
    Γ(Proj 𝒜, U) :=
  (Proj 𝒜).presheaf.map (homOfLE hUf).op
    (Proj.awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa using hg)))

/-- Definitional unfolding of `chartTransitionSection`. -/
theorem chartTransitionSection_def {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    chartTransitionSection hf hg hUf hUg =
      (Proj 𝒜).presheaf.map (homOfLE hUf).op
        (Proj.awayToSection 𝒜 f
          (HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa using hg))) := by rfl

/-- Pointwise localization value `g / f` of `chartTransitionSection hf hg hUf hUg` at `x : U`. -/
@[simp] theorem val_chartTransitionSection_apply {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g)
    (x : U) :
    ((chartTransitionSection hf hg hUf hUg).1 x).val = Localization.mk g ⟨f, hUf x.2⟩ := by
  rw [chartTransitionSection_def]
  have hv := Proj.val_awayToSection_mk_apply hf 1 g (by simpa using hg) ⟨x.1, hUf x.2⟩
  dsimp only [pow_one] at hv
  exact hv.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [pow_one])))

/-- Opposite chart transition sections `g / f` and `f / g` multiply to `1` on `U`. -/
@[simp] theorem chartTransitionSection_mul_symm {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    chartTransitionSection hf hg hUf hUg * chartTransitionSection hg hf hUg hUf = 1 := by
  refine proj_section_ext fun x ↦ ?_
  let _ := x.1.isPrime
  change ((chartTransitionSection hf hg hUf hUg).1 x *
      (chartTransitionSection hg hf hUg hUf).1 x).val =
    (1 : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal).val
  rw [HomogeneousLocalization.val_mul, val_chartTransitionSection_apply,
    val_chartTransitionSection_apply, Localization.mk_mul, HomogeneousLocalization.val_one,
    ← Localization.mk_one, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp [mul_comm])

/-- The self-transition section `f / f` equals `1`. -/
@[simp] theorem chartTransitionSection_self {f : A} (hf : f ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) :
    chartTransitionSection hf hf hUf hUf = 1 := by
  refine proj_section_ext fun x ↦ ?_
  let _ := x.1.isPrime
  change ((chartTransitionSection hf hf hUf hUf).1 x).val =
    (1 : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal).val
  rw [val_chartTransitionSection_apply, HomogeneousLocalization.val_one]
  exact Localization.mk_self ⟨f, hUf x.2⟩

/-- The chart transition regular unit `g / f ∈ Γ(Proj 𝒜, U)ˣ` for `f, g ∈ 𝒜 1` on any open
`U ≤ Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g`. -/
def chartTransitionUnit {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    Γ(Proj 𝒜, U)ˣ :=
  Units.mkOfMulEqOne (chartTransitionSection hf hg hUf hUg)
    (chartTransitionSection hg hf hUg hUf) (chartTransitionSection_mul_symm hf hg hUf hUg)

/-- Definitional unfolding of `chartTransitionUnit`. -/
theorem chartTransitionUnit_def {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    chartTransitionUnit hf hg hUf hUg =
      Units.mkOfMulEqOne (chartTransitionSection hf hg hUf hUg)
        (chartTransitionSection hg hf hUg hUf) (chartTransitionSection_mul_symm hf hg hUf hUg) := by
  rfl

/-- Underlying regular function of `chartTransitionUnit hf hg hUf hUg`. -/
@[simp] theorem chartTransitionUnit_coe {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    (chartTransitionUnit hf hg hUf hUg : Γ(Proj 𝒜, U)) =
      chartTransitionSection hf hg hUf hUg := by
  rfl

/-- The self-transition unit `chartTransitionUnit hf hf hUf hUf` equals `1`. -/
@[simp] theorem chartTransitionUnit_self {f : A} (hf : f ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) :
    chartTransitionUnit hf hf hUf hUf = 1 :=
  Units.ext (chartTransitionSection_self hf hUf)

/-- Inverting the chart transition unit swaps `(f, g)` to `(g, f)`. -/
@[simp] theorem chartTransitionUnit_inv {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    (chartTransitionUnit hf hg hUf hUg)⁻¹ = chartTransitionUnit hg hf hUg hUf :=
  inv_eq_of_mul_eq_one_right <| Units.ext <| by
    rw [Units.val_mul, Units.val_one, chartTransitionUnit_coe, chartTransitionUnit_coe]
    exact chartTransitionSection_mul_symm hf hg hUf hUg

/-- Multiplicative Čech cocycle law `(f₁ / f₀) * (f₂ / f₁) = (f₂ / f₀)` for chart transition
units. -/
theorem chartTransitionUnit_mul_chartTransitionUnit {f₀ f₁ f₂ : A}
    (hf₀ : f₀ ∈ 𝒜 1) (hf₁ : f₁ ∈ 𝒜 1) (hf₂ : f₂ ∈ 𝒜 1) {U : (Proj 𝒜).Opens}
    (hU₀ : U ≤ Proj.basicOpen 𝒜 f₀) (hU₁ : U ≤ Proj.basicOpen 𝒜 f₁)
    (hU₂ : U ≤ Proj.basicOpen 𝒜 f₂) :
    chartTransitionUnit hf₀ hf₁ hU₀ hU₁ * chartTransitionUnit hf₁ hf₂ hU₁ hU₂ =
      chartTransitionUnit hf₀ hf₂ hU₀ hU₂ := by
  refine Units.ext (proj_section_ext fun x ↦ ?_)
  rw [Units.val_mul]
  change ((chartTransitionSection hf₀ hf₁ hU₀ hU₁).1 x *
      (chartTransitionSection hf₁ hf₂ hU₁ hU₂).1 x).val =
    ((chartTransitionSection hf₀ hf₂ hU₀ hU₂).1 x).val
  rw [HomogeneousLocalization.val_mul, val_chartTransitionSection_apply,
    val_chartTransitionSection_apply, val_chartTransitionSection_apply, Localization.mk_mul,
    Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp [mul_comm, mul_left_comm])

/-- Restricting a chart transition unit to a smaller open `V ⟶ U` yields the corresponding chart
transition unit on `V`. -/
@[simp]
theorem res_chartTransitionUnit {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U V : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g)
    (i : V ⟶ U) :
    Units.map (((Proj 𝒜).presheaf.map i.op).hom : Γ(Proj 𝒜, U) →* Γ(Proj 𝒜, V))
        (chartTransitionUnit hf hg hUf hUg) =
      chartTransitionUnit hf hg (i.le.trans hUf) (i.le.trans hUg) := by
  refine Units.ext (proj_section_ext fun x ↦ ?_)
  change ((chartTransitionSection hf hg hUf hUg).1 ⟨x.1, i.le x.2⟩).val =
    ((chartTransitionSection hf hg (i.le.trans hUf) (i.le.trans hUg)).1 x).val
  exact (val_chartTransitionSection_apply hf hg hUf hUg ⟨x.1, i.le x.2⟩).trans
    (val_chartTransitionSection_apply hf hg (i.le.trans hUf) (i.le.trans hUg) x).symm

/-- Scaling the degree-`n` chart generator `fⁿ` by `(g / f)ⁿ` produces the chart generator
`gⁿ`. -/
theorem chartTransitionUnit_zpow_smul_chartGenerator (n : ℤ) {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) {U : (Proj 𝒜).Opens}
    (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    ((chartTransitionUnit hf hg hUf hUg ^ n : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)) •
        Proj.twistingSheaf.chartGenerator n f hf U hUf =
      Proj.twistingSheaf.chartGenerator n g hg U hUg := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  let x' : U := x
  change (((chartTransitionUnit hf hg hUf hUg ^ n : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)) •
      Proj.twistingSheaf.chartGenerator n f hf U hUf).1 x' =
    (Proj.twistingSheaf.chartGenerator n g hg U hUg).1 x'
  rw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply,
    proj_zpow_val_apply (chartTransitionUnit hf hg hUf hUg) n x',
    chartTransitionUnit_inv, chartTransitionUnit_coe, chartTransitionUnit_coe,
    val_chartTransitionSection_apply, val_chartTransitionSection_apply,
    Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul,
    Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul]
  ring

/-- Under the chart coordinate equivalence `chartSectionsLinearEquiv n f hf U hUf`, the opposite
chart generator `gⁿ` has coordinate `(g / f)ⁿ`. -/
@[simp]
theorem chartSectionsLinearEquiv_symm_chartGenerator (n : ℤ) {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) {U : (Proj 𝒜).Opens}
    (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv n f hf U hUf).symm
        (Proj.twistingSheaf.chartGenerator n g hg U hUg) =
      ((chartTransitionUnit hf hg hUf hUg ^ n : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)) := by
  rw [LinearEquiv.symm_apply_eq, Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
  exact (chartTransitionUnit_zpow_smul_chartGenerator n hf hg hUf hUg).symm

/-- Transition formula for `chartSectionsLinearEquiv`: changing charts from `g` to `f` multiplies
coordinates by `(g / f)ⁿ`. -/
theorem chartSectionsLinearEquiv_symm_comp_apply (n : ℤ) {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) {U : (Proj 𝒜).Opens}
    (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g) (a : Γ(Proj 𝒜, U)) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv n f hf U hUf).symm
        (Proj.twistingSheaf.chartSectionsLinearEquiv n g hg U hUg a) =
      ((chartTransitionUnit hf hg hUf hUg ^ n : Γ(Proj 𝒜, U)ˣ) : Γ(Proj 𝒜, U)) * a := by
  rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, LinearEquiv.map_smul,
    chartSectionsLinearEquiv_symm_chartGenerator, smul_eq_mul, mul_comm]

/-- **Homogeneous-chart transition cocycle identity** for `chartSectionsLinearEquiv`: on any open
contained in `D₊(f₀) ∩ D₊(f₁) ∩ D₊(f₂)`, the coordinate of `f₂ⁿ` in chart `f₀` equals the
product of the coordinate of `f₁ⁿ` in chart `f₀` and the coordinate of `f₂ⁿ` in chart `f₁`. -/
theorem chartSections_transitionCocycle_eq (n : ℤ) {f₀ f₁ f₂ : A}
    (hf₀ : f₀ ∈ 𝒜 1) (hf₁ : f₁ ∈ 𝒜 1) (hf₂ : f₂ ∈ 𝒜 1) {U : (Proj 𝒜).Opens}
    (hU₀ : U ≤ Proj.basicOpen 𝒜 f₀) (hU₁ : U ≤ Proj.basicOpen 𝒜 f₁)
    (hU₂ : U ≤ Proj.basicOpen 𝒜 f₂) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv n f₀ hf₀ U hU₀).symm
        (Proj.twistingSheaf.chartGenerator n f₂ hf₂ U hU₂) =
      (Proj.twistingSheaf.chartSectionsLinearEquiv n f₀ hf₀ U hU₀).symm
          (Proj.twistingSheaf.chartGenerator n f₁ hf₁ U hU₁) *
        (Proj.twistingSheaf.chartSectionsLinearEquiv n f₁ hf₁ U hU₁).symm
          (Proj.twistingSheaf.chartGenerator n f₂ hf₂ U hU₂) := by
  rw [chartSectionsLinearEquiv_symm_chartGenerator,
    chartSectionsLinearEquiv_symm_chartGenerator,
    chartSectionsLinearEquiv_symm_chartGenerator, ← Units.val_mul, ← mul_zpow,
    chartTransitionUnit_mul_chartTransitionUnit hf₀ hf₁ hf₂ hU₀ hU₁ hU₂]

/-- Sheaf-level overlap transition of `Proj.twistingSheaf.chartIso` over an open `V` contained in
`D₊(f) ∩ D₊(g)`. -/
theorem chartIso_overlap_transition (n : ℤ) {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {V : (Proj 𝒜).Opens} (hVf : V ≤ Proj.basicOpen 𝒜 f) (hVg : V ≤ Proj.basicOpen 𝒜 g)
    (a : Γ(Proj 𝒜, V)) :
    (Proj.twistingSheaf.chartIso n f hf).inv.val.app (op (Over.mk (homOfLE hVf)))
        ((Proj.twistingSheaf.chartIso n g hg).hom.val.app (op (Over.mk (homOfLE hVg))) a) =
      ((chartTransitionUnit hf hg hVf hVg ^ n : Γ(Proj 𝒜, V)ˣ) : Γ(Proj 𝒜, V)) * a := by
  rw [Proj.twistingSheaf.chartIso_hom_app_apply, Proj.twistingSheaf.chartIso_inv_app_apply]
  exact chartSectionsLinearEquiv_symm_comp_apply n hf hg hVf hVg a

end ChartTransitions

/-! ### Section 2: Functoriality, Base-Change Naturality, and Local Fractions -/

section FunctorialityAndBaseChange

universe u

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Restriction of `Proj.twistingSheafMap f hf n` on the standard generator `aⁿ` yields the
standard generator `(f a)ⁿ` on any open `V ⟶ Proj.map f hf ⁻¹ᵁ U`. -/
theorem twistingSheafMap_chartGenerator_simp (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (n : ℤ) {a : A} (ha : a ∈ 𝒜 1) {U : (Proj 𝒜).Opens} (hU : U ≤ Proj.basicOpen 𝒜 a)
    {V : (Proj ℬ).Opens} (e : V ⟶ Proj.map f hf ⁻¹ᵁ U) :
    (Proj.twistingSheaf ℬ n).presheaf.map e.op
        ((Proj.twistingSheafMap f hf n).app U (Proj.twistingSheaf.chartGenerator n a ha U hU)) =
      Proj.twistingSheaf.chartGenerator n (f a) (Graded.map_mem f ha) V
        (fun _ hy ↦ hU (e.le hy)) := by
  rw [Proj.twistingSheafMap_app_chartGenerator]
  exact Proj.twistingSheaf.res_chartGenerator n (f a) (Graded.map_mem f ha) (Proj.map f hf ⁻¹ᵁ U)
    (fun _ hy ↦ hU hy) e

/-- Pulling back regular functions along `Proj.map f hf` sends `chartTransitionUnit` of `(a, b)`
to `chartTransitionUnit` of `(f a, f b)`. -/
theorem comap_chartTransitionUnit (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {a b : A} (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUa : U ≤ Proj.basicOpen 𝒜 a) (hUb : U ≤ Proj.basicOpen 𝒜 b)
    {V : (Proj ℬ).Opens} (hUV : V ≤ Proj.map f hf ⁻¹ᵁ U) :
    Units.map ((Proj.map f hf).appLE U V hUV).hom.toMonoidHom
        (chartTransitionUnit ha hb hUa hUb) =
      chartTransitionUnit (Graded.map_mem f ha) (Graded.map_mem f hb)
        (fun _ hy ↦ hUa (hUV hy)) (fun _ hy ↦ hUb (hUV hy)) := by
  refine Units.ext (proj_section_ext fun y ↦ ?_)
  let y' : V := y
  have hL :=
    Proj.twistingSheaf.val_map_appLE_apply f hf hUV (chartTransitionSection ha hb hUa hUb) y'
  have h1 := val_chartTransitionSection_apply ha hb hUa hUb
    ⟨ProjectiveSpectrum.comap f hf y'.1, hUV y'.2⟩
  have h2 := val_chartTransitionSection_apply (Graded.map_mem f ha) (Graded.map_mem f hb)
    (fun _ hy ↦ hUa (hUV hy)) (fun _ hy ↦ hUb (hUV hy)) y'
  change (((Proj.map f hf).appLE U V hUV (chartTransitionSection ha hb hUa hUb)).1 y').val =
    ((chartTransitionSection (Graded.map_mem f ha) (Graded.map_mem f hb)
      (fun _ hy ↦ hUa (hUV hy)) (fun _ hy ↦ hUb (hUV hy))).1 y').val
  exact hL.trans ((congrArg _ h1).trans
    ((ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk ..).trans h2.symm))

/-- An open-cover characterization of `ProjectiveSpectrum.TwistingSheaf.isLocallyFraction`: a
dependent section `s` over `U` is locally a fraction of degree `n` iff its restriction to every
member `W i` of a cover `⨆ i, W i = U` is locally a fraction of degree `n`. -/
theorem isLocallyFraction_of_cover_iff (n : ℤ) {U : (Proj 𝒜).Opens} {κ : Type*}
    (W : κ → (Proj 𝒜).Opens) (hWle : ∀ i, W i ≤ U) (hWcov : ⨆ i, W i = U)
    (s : ∀ x : U, ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 x.1) :
    (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 n).pred s ↔
      ∀ i : κ, (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 n).pred
        (fun y : W i ↦ s ⟨y.1, hWle i y.2⟩) := by
  constructor
  · intro hs i
    exact (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 n).res (homOfLE (hWle i)) s hs
  · intro hcov x
    have hxU : x.1 ∈ ⨆ i, W i := hWcov.symm ▸ x.2
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxU
    obtain ⟨V, hxV, iVW, a, b, hab, r, t, htz, hw⟩ := hcov i ⟨x.1, hxi⟩
    exact ⟨V, hxV, iVW ≫ homOfLE (hWle i), a, b, hab, r, t, htz, hw⟩

/-- Pulling back a global fraction `TwistingSheaf.IsFraction n s` along a graded ring
homomorphism `f : 𝒜 →+*ᵍ ℬ` produces a global fraction `TwistingSheaf.IsFraction n`. -/
theorem isFraction_comapFun (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (n : ℤ) {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    {s : ∀ x : U, ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 x.1}
    (hs : ProjectiveSpectrum.TwistingSheaf.IsFraction n s) :
    ProjectiveSpectrum.TwistingSheaf.IsFraction n
      (fun y : V ↦ ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y.1
        (s ⟨ProjectiveSpectrum.comap f hf y.1, hUV y.2⟩)) := by
  obtain ⟨i, j, hij, r, t, ht, hw⟩ := hs
  refine ⟨i, j, hij, ⟨f r, Graded.map_mem f r.2⟩, ⟨f t, Graded.map_mem f t.2⟩,
    fun y ↦ ht ⟨ProjectiveSpectrum.comap f hf y.1, hUV y.2⟩, fun y ↦ ?_⟩
  exact (congrArg (ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y.1)
    (hw ⟨_, hUV y.2⟩)).trans (ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk ..)

private lemma comap_comp_eq_self (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hgf : Function.LeftInverse g f)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (x : ProjectiveSpectrum 𝒜) :
    ProjectiveSpectrum.comap (g.comp f) (HomogeneousIdeal.irrelevant_le_map_comp hf hg) x = x := by
  ext a
  change g (f a) ∈ x.asHomogeneousIdeal ↔ a ∈ x.asHomogeneousIdeal
  rw [hgf a]

/-- **Pullback reflection criterion for `isLocallyFraction`**: along a graded ring isomorphism
`(f, g)` inducing `Proj.mapIso f g hfg hgf : Proj ℬ ≅ Proj 𝒜`, a dependent section `s` on `U` is
locally a fraction of degree `n` if and only if its pointwise pullback along `Proj.map f hf` is
locally a fraction of degree `n` on `Proj.map f hf ⁻¹ᵁ U`. -/
theorem isLocallyFraction_pullback_iff (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f) (n : ℤ)
    (U : (Proj 𝒜).Opens)
    (s : ∀ x : U, ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 x.1) :
    let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective
    (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction ℬ n).pred
        (fun y : Proj.map f hf ⁻¹ᵁ U ↦ ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y.1
          (s ⟨ProjectiveSpectrum.comap f hf y.1, y.2⟩)) ↔
      (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 n).pred s := by
  intro hf
  have hg := HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective
  constructor
  · intro hsB
    let V : Opens (ProjectiveSpectrum.top ℬ) := Proj.map f hf ⁻¹ᵁ U
    let sfun : ∀ y : V, ProjectiveSpectrum.TwistingSheaf.Localizations ℬ y.1 :=
      fun y ↦ ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y.1
        (s ⟨ProjectiveSpectrum.comap f hf y.1, y.2⟩)
    have hsB' : sfun ∈ ProjectiveSpectrum.TwistingSheaf.sectionsAddSubgroup ℬ n V := hsB
    let t : Γ(Proj.twistingSheaf ℬ n, Proj.map f hf ⁻¹ᵁ U) := ⟨sfun, hsB'⟩
    have hVU : U.1 ⊆ ProjectiveSpectrum.comap g hg ⁻¹' (Proj.map f hf ⁻¹ᵁ U).1 := fun x hx ↦ by
      change ProjectiveSpectrum.comap (g.comp f)
          (HomogeneousIdeal.irrelevant_le_map_comp hf hg) x ∈ U.1
      rwa [comap_comp_eq_self f g hgf hf hg x]
    let t' : Γ(Proj.twistingSheaf 𝒜 n, U) := Proj.twistingSheaf.comap g hg hVU t
    have hcomp_eq : g.comp f = GradedRingHom.id 𝒜 := GradedRingHom.ext hgf
    have hcongr : ∀ (h₁ h₂ : 𝒜 →+*ᵍ 𝒜) (_ : h₁ = h₂)
        (hh₁ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map h₁)
        (hh₂ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map h₂)
        (x : U) (p₁ : ProjectiveSpectrum.comap h₁ hh₁ x.1 ∈ U.1)
        (p₂ : ProjectiveSpectrum.comap h₂ hh₂ x.1 ∈ U.1),
        ProjectiveSpectrum.TwistingSheaf.localizationsMap h₁ hh₁ x.1 (s ⟨_, p₁⟩) =
          ProjectiveSpectrum.TwistingSheaf.localizationsMap h₂ hh₂ x.1 (s ⟨_, p₂⟩) := by
      rintro h₁ _ rfl _ _ _ _ _; rfl
    have heq : t'.1 = s := funext fun x ↦ by
      have hloc := ProjectiveSpectrum.TwistingSheaf.localizationsMap_comp f hf g hg x.1
      have hcom := Proj.twistingSheaf.comap_apply g hg hVU t x
      change t'.1 x = ProjectiveSpectrum.TwistingSheaf.localizationsMap g hg x.1
          (ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf _ (s ⟨_, _⟩)) at hcom
      rw [hcom, ← RingHom.comp_apply, ← hloc]
      exact (hcongr (g.comp f) (GradedRingHom.id 𝒜) hcomp_eq _ (by simp) x _ x.2).trans
        (ProjectiveSpectrum.TwistingSheaf.localizationsMap_id x.1 (s x))
    exact heq ▸ t'.2
  · intro hsA
    let s' : Γ(Proj.twistingSheaf 𝒜 n, U) := ⟨s, hsA⟩
    let t : Γ(Proj.twistingSheaf ℬ n, Proj.map f hf ⁻¹ᵁ U) :=
      Proj.twistingSheaf.comap f hf Set.Subset.rfl s'
    have heq : t.1 = fun y : Proj.map f hf ⁻¹ᵁ U ↦
        ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y.1
          (s ⟨ProjectiveSpectrum.comap f hf y.1, y.2⟩) :=
      funext fun y ↦ Proj.twistingSheaf.comap_apply f hf Set.Subset.rfl s' y
    exact heq ▸ t.2

end FunctorialityAndBaseChange

section BaseChangeCharts

universe u

/-- Specialization of `twistingSheafMap_chartGenerator_simp` to graded base change
`Proj.baseChangeProjection 𝒜 S`. -/
theorem baseChangeMap_chartGenerator {R A S : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [Algebra R S] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (n : ℤ)
    {a : A} (ha : a ∈ 𝒜 1) :
    (Proj.twistingSheaf (fun m ↦ (𝒜 m).baseChange S) n).presheaf.map
        (homOfLE (le_of_eq (congrArg (· ⁻¹ᵁ Proj.basicOpen 𝒜 a)
          (Proj.baseChangeProjection_def (𝒜 := 𝒜) (S := S))))).op
        ((Proj.twistingSheafMap (TauCeti.GradedAlgebra.baseChangeMap S 𝒜)
            (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜) n).app (Proj.basicOpen 𝒜 a)
          (Proj.twistingSheaf.chartGenerator n a ha (Proj.basicOpen 𝒜 a) le_rfl)) =
      Proj.twistingSheaf.chartGenerator n (1 ⊗ₜ[R] a)
        (Submodule.tmul_mem_baseChange_of_mem 1 ha)
        (Proj.baseChangeProjection 𝒜 S ⁻¹ᵁ Proj.basicOpen 𝒜 a)
        (by rw [Proj.baseChangeProjection_preimage_basicOpen]) :=
  twistingSheafMap_chartGenerator_simp (TauCeti.GradedAlgebra.baseChangeMap S 𝒜)
    (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜) n ha le_rfl _

/-- Under `Proj.pullbackTwistingSheafMap` along the graded base-change morphism underlying
`Proj.baseChangeProjection 𝒜 S`, the pulled-back chart generator `aⁿ` maps to `(1 ⊗ₜ a)ⁿ` on
`Proj.baseChangeProjection 𝒜 S ⁻¹ᵁ Proj.basicOpen 𝒜 a`. -/
theorem pullbackTwistingSheafMap_baseChangeProjection_chartGenerator {R A S : Type u}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [Algebra R S]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (n : ℤ) {a : A} (ha : a ∈ 𝒜 1) :
    (Proj.twistingSheaf (fun m ↦ (𝒜 m).baseChange S) n).presheaf.map
        (homOfLE (le_of_eq (congrArg (· ⁻¹ᵁ Proj.basicOpen 𝒜 a)
          (Proj.baseChangeProjection_def (𝒜 := 𝒜) (S := S))))).op
        ((Proj.pullbackTwistingSheafMap (TauCeti.GradedAlgebra.baseChangeMap S 𝒜)
            (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜) n).app
          (Proj.map (TauCeti.GradedAlgebra.baseChangeMap S 𝒜)
            (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜) ⁻¹ᵁ Proj.basicOpen 𝒜 a)
          ((Proj.map (TauCeti.GradedAlgebra.baseChangeMap S 𝒜)
            (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜)).pullbackSections
            (Proj.twistingSheaf 𝒜 n) (Proj.basicOpen 𝒜 a)
            (Proj.twistingSheaf.chartGenerator n a ha (Proj.basicOpen 𝒜 a) le_rfl))) =
      Proj.twistingSheaf.chartGenerator n (1 ⊗ₜ[R] a)
        (Submodule.tmul_mem_baseChange_of_mem 1 ha)
        (Proj.baseChangeProjection 𝒜 S ⁻¹ᵁ Proj.basicOpen 𝒜 a)
        (by rw [Proj.baseChangeProjection_preimage_basicOpen]) := by
  set φ := TauCeti.GradedAlgebra.baseChangeMap S 𝒜
  set hφ := HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜
  rw [Proj.pullbackTwistingSheafMap_app_pullbackSections,
    Proj.twistingSheaf.comap_chartGenerator φ hφ n ha le_rfl Set.Subset.rfl]
  exact Proj.twistingSheaf.res_chartGenerator n (1 ⊗ₜ[R] a)
    (Submodule.tmul_mem_baseChange_of_mem 1 ha)
    (Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 a) (fun _ hy ↦ hy) _

end BaseChangeCharts

/-! ### Section 3: `MultigradedProj` Triple Overlap Cocycle & Rank-One Gluing Compatibility -/

section MultigradedProjBridges

section TripleCocycle

universe v u w

variable {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Canonical cyclic identification morphism
`Spec (.of (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion) ⟶ Spec (.of (ℱ j ⊔ ℱ k ⊔ ℱ i).Potion)`. -/
def multigradedProjSwapSup3 {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ) :
    Spec (.of (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion) ⟶ Spec (.of (ℱ j ⊔ ℱ k ⊔ ℱ i).Potion) :=
  Spec.map (CommRingCat.ofHom (Potion.equivOfEq
    ((sup_comm ((ℱ j ⊔ ℱ k).toHomogeneousSubmonoid) (ℱ i).toHomogeneousSubmonoid).trans
      (sup_assoc _ _ _).symm) :
    (ℱ j ⊔ ℱ k ⊔ ℱ i).Potion →+* (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion))

/-- Raw-index triple overlap transition isomorphism
`pullback (f_ij) (f_ik) ⟶ pullback (f_jk) (f_ji)` built from `MultigradedProj.tripleIso`. -/
def multigradedProjTripleTransition {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ) :
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
    pullback
        (Spec.map (CommRingCat.ofHom (Potion.inclusion
          (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
        (Spec.map (CommRingCat.ofHom (Potion.inclusion
          (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid)))) ⟶
      pullback
        (Spec.map (CommRingCat.ofHom (Potion.inclusion
          (le_sup_left : (ℱ j).toHomogeneousSubmonoid ≤ (ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))))
        (Spec.map (CommRingCat.ofHom (Potion.inclusion
          (le_sup_left : (ℱ j).toHomogeneousSubmonoid ≤ (ℱ j ⊔ ℱ i).toHomogeneousSubmonoid)))) :=
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
  (MultigradedProj.tripleIso ℱ i j k).hom ≫
    multigradedProjSwapSup3 ℱ i j k ≫
    (MultigradedProj.tripleIso ℱ j k i).inv

/-- Definitional unfolding of `multigradedProjTripleTransition`. -/
theorem multigradedProjTripleTransition_def {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜)
    (i j k : τ) :
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
    multigradedProjTripleTransition ℱ i j k =
      (MultigradedProj.tripleIso ℱ i j k).hom ≫
        multigradedProjSwapSup3 ℱ i j k ≫
        (MultigradedProj.tripleIso ℱ j k i).inv := by rfl

/-- Compatibility of `multigradedProjTripleTransition` with the pairwise overlap transition
`Spec.map (Potion.equivOfEq (sup_comm ...))`. -/
theorem multigradedProjTripleTransition_snd {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜)
    (i j k : τ) :
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
    multigradedProjTripleTransition ℱ i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫
        Spec.map (CommRingCat.ofHom (Potion.equivOfEq
          (congrArg GoodPotionIngredient.toHomogeneousSubmonoid
            (sup_comm (a := ℱ j) (b := ℱ i))) :
          (ℱ j ⊔ ℱ i).Potion →+* (ℱ i ⊔ ℱ j).Potion)) := by
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
  rw [multigradedProjTripleTransition_def]
  simp only [Category.assoc, MultigradedProj.tripleIso_inv_snd, multigradedProjSwapSup3,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← MultigradedProj.tripleIso_hom_left ℱ i j k]
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  rw [Potion.equivOfEq_toRingHom, Potion.equivOfEq_toRingHom, Potion.inclusion_comp,
    Potion.inclusion_comp]

/-- **Triple-overlap cocycle identity for `MultigradedProj.tripleIso`**: composing the cyclic
transitions `(i, j, k) ≫ (j, k, i) ≫ (k, i, j)` built from `MultigradedProj.tripleIso` yields the
identity, matching the `(MultigradedProj.glueData ℱ).cocycle` axiom on raw indices. -/
theorem multigradedProj_tripleIso_cocycle {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜)
    (i j k : τ) :
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
    have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ k) (ℱ i)
    multigradedProjTripleTransition ℱ i j k ≫
        multigradedProjTripleTransition ℱ j k i ≫
        multigradedProjTripleTransition ℱ k i j = 𝟙 _ := by
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ i) (ℱ j)
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ j) (ℱ k)
  have _ := MultigradedProj.isOpenImmersion_sup_left (ℱ k) (ℱ i)
  simp only [multigradedProjTripleTransition_def, multigradedProjSwapSup3,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom, Potion.equivOfEq_toRingHom,
    Potion.equivOfEq_toRingHom, Potion.inclusion_comp, Potion.inclusion_comp,
    Potion.inclusion_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]

/-- Compatibility of `MultigradedProj.pullbackιIso` with `(MultigradedProj.glueData ℱ).t` and
chart open immersions `MultigradedProj.ι ℱ i`. -/
theorem multigradedProj_pullbackιIso_glueCompat {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) (i j : τ) :
    (MultigradedProj.pullbackιIso ℱ i j).inv ≫
        pullback.fst (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≫
        MultigradedProj.ι ℱ i =
      (MultigradedProj.pullbackιIso ℱ i j).inv ≫
        pullback.snd (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≫
        MultigradedProj.ι ℱ j ∧
      Spec.map (CommRingCat.ofHom (Potion.equivOfEq
          (congrArg GoodPotionIngredient.toHomogeneousSubmonoid
            (sup_comm (a := ℱ j) (b := ℱ i))) :
          (ℱ j ⊔ ℱ i).Potion →+* (ℱ i ⊔ ℱ j).Potion)) ≫
        (MultigradedProj.pullbackιIso ℱ j i).inv ≫
        pullback.snd (MultigradedProj.ι ℱ j) (MultigradedProj.ι ℱ i) =
      (MultigradedProj.pullbackιIso ℱ i j).inv ≫
        pullback.fst (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) :=
  ⟨by simp only [pullback.condition], by
    rw [MultigradedProj.pullbackιIso_inv_snd, MultigradedProj.pullbackιIso_inv_fst,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom, Potion.inclusion_comp]⟩

end TripleCocycle

section RankOneMultigradedBridge

universe u w

/-- Extend an `ℕ`-grading `𝒜` on an additive group `A` to a `ℤ`-grading by setting negative
degrees to `⊥`. -/
def intGradedPiece {A σ : Type*} [AddCommGroup A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) : ℤ → AddSubgroup A := fun k ↦
  if 0 ≤ k then
    { carrier := 𝒜 k.toNat, zero_mem' := zero_mem _, add_mem' := add_mem, neg_mem' := neg_mem }
  else ⊥

@[simp] theorem mem_intGradedPiece_natCast {A σ : Type*} [AddCommGroup A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) (n : ℕ) (a : A) :
    a ∈ intGradedPiece 𝒜 n ↔ a ∈ 𝒜 n := by simp [intGradedPiece]

theorem mem_intGradedPiece_of_nonneg {A σ : Type*} [AddCommGroup A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) {k : ℤ} (hk : 0 ≤ k) (a : A) :
    a ∈ intGradedPiece 𝒜 k ↔ a ∈ 𝒜 k.toNat := by simp [intGradedPiece, hk]

theorem mem_intGradedPiece_of_neg {A σ : Type*} [AddCommGroup A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) {k : ℤ} (hk : k < 0) (a : A) :
    a ∈ intGradedPiece 𝒜 k ↔ a = 0 := by simp [intGradedPiece, not_le.mpr hk]

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Equip `intGradedPiece 𝒜 : ℤ → AddSubgroup A` with its canonical `ℤ`-graded `GradedRing`
structure extending the `ℕ`-grading `𝒜`. -/
@[instance_reducible]
scoped instance intGradedPieceGradedRing : GradedRing (intGradedPiece 𝒜) where
  one_mem := (mem_intGradedPiece_natCast 𝒜 0 1).mpr SetLike.GradedOne.one_mem
  mul_mem {i j gi gj} hi hj := by
    by_cases h0 : 0 ≤ i <;> [by_cases hj0 : 0 ≤ j; skip]
    · have hto : (i + j).toNat = i.toNat + j.toNat := by omega
      exact (mem_intGradedPiece_of_nonneg 𝒜 (add_nonneg h0 hj0) _).mpr
        (hto ▸ SetLike.mul_mem_graded ((mem_intGradedPiece_of_nonneg 𝒜 h0 gi).mp hi)
          ((mem_intGradedPiece_of_nonneg 𝒜 hj0 gj).mp hj))
    · simp [(mem_intGradedPiece_of_neg 𝒜 (not_le.mp hj0) gj).mp hj]
    · simp [(mem_intGradedPiece_of_neg 𝒜 (not_le.mp h0) gi).mp hi]
  decompose' a :=
    DirectSum.toAddMonoid (fun i : ℕ ↦
      (DirectSum.of (fun k : ℤ ↦ intGradedPiece 𝒜 k) (i : ℤ)).comp
        { toFun x := ⟨x.1, (mem_intGradedPiece_natCast 𝒜 i x.1).mpr x.2⟩
          map_zero' := rfl, map_add' _ _ := rfl }) (DirectSum.decompose 𝒜 a)
  left_inv a := by
    classical
    dsimp only
    conv_lhs =>
      arg 2; rw [(DirectSum.sum_support_of (DirectSum.decompose 𝒜 a)).symm]
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (DirectSum.sum_support_decompose 𝒜 a)
    simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of k x =>
      dsimp only
      by_cases hk : 0 ≤ k
      · have hx : (x : A) ∈ 𝒜 k.toNat := (mem_intGradedPiece_of_nonneg 𝒜 hk x.1).mp x.2
        rw [DirectSum.coeAddMonoidHom_of, DirectSum.decompose_of_mem 𝒜 hx,
          DirectSum.toAddMonoid_of]
        dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hmem : ∀ (j : ℤ) (_ : j = k) (y : intGradedPiece 𝒜 j) (_ : (y : A) = x),
            DirectSum.of (fun t ↦ intGradedPiece 𝒜 t) j y =
              DirectSum.of (fun t ↦ intGradedPiece 𝒜 t) k x := by
          rintro j rfl y hy; obtain rfl := Subtype.ext hy; rfl
        exact hmem (k.toNat : ℤ) (Int.toNat_of_nonneg hk) _ rfl
      · have hx_eq : x = 0 := Subtype.ext ((mem_intGradedPiece_of_neg 𝒜 (not_le.mp hk) x.1).mp x.2)
        subst hx_eq; simp
    | add d₁ d₂ hd₁ hd₂ => dsimp only at hd₁ hd₂ ⊢; rw [map_add, DirectSum.decompose_add, map_add,
      hd₁, hd₂]

open scoped AlgebraicGeometry.TwistingMultigradedInterop

/-- Powers of a degree-one homogeneous element `f ∈ 𝒜 1` form a relevant homogeneous submonoid
inside `intGradedPiece 𝒜`. -/
theorem isRelevant_intGraded_powers_one {f : A} (hf : f ∈ 𝒜 1) :
    (HomogeneousSubmonoid.powers (x := f) (𝒜 := intGradedPiece 𝒜)
      ⟨(1 : ℤ), (mem_intGradedPiece_natCast 𝒜 1 f).mpr hf⟩).IsRelevant := by
  refine IsRelevant.of_range_subset (fun _ : Unit ↦ f) (fun _ ↦ (1 : ℤ))
    (fun _ ↦ (mem_intGradedPiece_natCast 𝒜 1 f).mpr hf)
    (by rintro _ ⟨_, rfl⟩; exact le_saturation _ (self_mem_powers _))
    (eq_top_iff.mpr fun z _ ↦ by
      simpa only [smul_eq_mul, mul_one] using AddSubgroup.zsmul_mem
        (AddSubgroup.closure (Set.range fun _ : Unit ↦ (1 : ℤ)))
        (AddSubgroup.subset_closure ⟨(), rfl⟩) z)

/-- Rank-one (`ι = ℤ`) `GoodPotionIngredient` attached to a degree-one homogeneous element
`f ∈ 𝒜 1` inside `intGradedPiece 𝒜`. -/
def rankOneIngredient {f : A} (hf : f ∈ 𝒜 1) : GoodPotionIngredient (intGradedPiece 𝒜) :=
  MultigradedProj.powersGoodPotionIngredient
    ((mem_intGradedPiece_natCast 𝒜 1 f).mpr hf) (isRelevant_intGraded_powers_one 𝒜 hf)

/-- Definitional unfolding of `rankOneIngredient`. -/
theorem rankOneIngredient_def {f : A} (hf : f ∈ 𝒜 1) :
    rankOneIngredient 𝒜 hf =
      MultigradedProj.powersGoodPotionIngredient
        ((mem_intGradedPiece_natCast 𝒜 1 f).mpr hf)
        (isRelevant_intGraded_powers_one 𝒜 hf) := by rfl

/-- The underlying submonoid of `rankOneIngredient 𝒜 hf` equals `Submonoid.powers f`. -/
@[simp]
theorem rankOneIngredient_toSubmonoid {f : A} (hf : f ∈ 𝒜 1) :
    (rankOneIngredient 𝒜 hf).toSubmonoid = Submonoid.powers f :=
  HomogeneousSubmonoid.toSubmonoid_powers
    (⟨(1 : ℤ), (mem_intGradedPiece_natCast 𝒜 1 f).mpr hf⟩ :
      SetLike.IsHomogeneousElem (intGradedPiece 𝒜) f)

private lemma comapId_le {P Q : Submonoid A} (h : P ≤ Q) : P ≤ Q.comap (RingHom.id A) := h

private lemma mapId_mapId_eq {P Q : Submonoid A} (h₁ : P ≤ Q) (h₂ : Q ≤ P)
    (x : HomogeneousLocalization (intGradedPiece 𝒜) P) :
    HomogeneousLocalization.mapId (intGradedPiece 𝒜) h₂
      (HomogeneousLocalization.mapId (intGradedPiece 𝒜) h₁ x) = x := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective x; rfl

private lemma val_mapId {P Q : Submonoid A} (h : P ≤ Q)
    (x : HomogeneousLocalization (intGradedPiece 𝒜) P) :
    (HomogeneousLocalization.mapId (intGradedPiece 𝒜) h x).val =
      IsLocalization.map (Localization Q) (RingHom.id A) (comapId_le h) x.val := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective x
  conv_rhs => rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    RingHom.id_apply, ← Localization.mk_eq_mk']
  rfl

private lemma intGradedHomogeneous_exists_val {Q : Submonoid A} :
    ∀ z : HomogeneousLocalization (intGradedPiece 𝒜) Q,
      ∃ w : HomogeneousLocalization 𝒜 Q, w.val = z.val := fun z ↦ by
  obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  by_cases hd : 0 ≤ d
  · refine ⟨HomogeneousLocalization.mk ⟨d.toNat,
      ⟨num.1, (mem_intGradedPiece_of_nonneg 𝒜 hd num.1).mp num.2⟩,
      ⟨den.1, (mem_intGradedPiece_of_nonneg 𝒜 hd den.1).mp den.2⟩, hden⟩, by
      simp [HomogeneousLocalization.val_mk]⟩
  · have hden0 : (den : A) = 0 := (mem_intGradedPiece_of_neg 𝒜 (not_le.mp hd) den.1).mp den.2
    have _ : Subsingleton (Localization Q) := IsLocalization.subsingleton (hden0 ▸ hden)
    exact ⟨0, Subsingleton.elim _ _⟩

/-- Canonical ring equivalence
`HomogeneousLocalization (intGradedPiece 𝒜) Q ≃+* HomogeneousLocalization 𝒜 Q` preserving values
in `Localization Q`, for any `Q : Submonoid A`. -/
def intGradedHomogeneousEquiv (Q : Submonoid A) :
    HomogeneousLocalization (intGradedPiece 𝒜) Q ≃+* HomogeneousLocalization 𝒜 Q :=
  let toFun := fun z ↦ (intGradedHomogeneous_exists_val 𝒜 z).choose
  have htoFun : ∀ z, (toFun z).val = z.val :=
    fun z ↦ (intGradedHomogeneous_exists_val 𝒜 z).choose_spec
  let invFun : HomogeneousLocalization 𝒜 Q → HomogeneousLocalization (intGradedPiece 𝒜) Q :=
    fun w ↦ HomogeneousLocalization.mk ⟨((HomogeneousLocalization.mk_surjective w).choose.deg : ℤ),
      ⟨_, (mem_intGradedPiece_natCast 𝒜 _ _).mpr
        (HomogeneousLocalization.mk_surjective w).choose.num.2⟩,
      ⟨_, (mem_intGradedPiece_natCast 𝒜 _ _).mpr
        (HomogeneousLocalization.mk_surjective w).choose.den.2⟩,
      (HomogeneousLocalization.mk_surjective w).choose.den_mem⟩
  have hinvFun : ∀ w : HomogeneousLocalization 𝒜 Q, (invFun w).val = w.val := fun w ↦ by
    conv_rhs => rw [← (HomogeneousLocalization.mk_surjective w).choose_spec]
    simp [invFun, HomogeneousLocalization.val_mk]
  { toFun := toFun, invFun := invFun
    left_inv z := HomogeneousLocalization.val_injective _ ((hinvFun (toFun z)).trans (htoFun z))
    right_inv w := HomogeneousLocalization.val_injective _ ((htoFun (invFun w)).trans (hinvFun w))
    map_mul' z₁ z₂ := HomogeneousLocalization.val_injective _ <| by
      rw [HomogeneousLocalization.val_mul, htoFun, htoFun, htoFun, HomogeneousLocalization.val_mul]
    map_add' z₁ z₂ := HomogeneousLocalization.val_injective _ <| by
      rw [HomogeneousLocalization.val_add, htoFun, htoFun, htoFun,
        HomogeneousLocalization.val_add] }

private lemma val_intGradedHomogeneousEquiv (Q : Submonoid A) :
    ∀ z : HomogeneousLocalization (intGradedPiece 𝒜) Q,
      (intGradedHomogeneousEquiv 𝒜 Q z).val = z.val :=
  fun z ↦ (intGradedHomogeneous_exists_val 𝒜 z).choose_spec

/-- Canonical ring equivalence
`(rankOneIngredient 𝒜 hf).Potion ≃+* HomogeneousLocalization.Away 𝒜 f` identifying the rank-one
(`ι = ℤ`) potion chart with the `ℕ`-graded away chart `A_{(f)}`. -/
def rankOnePotionEquivAway {f : A} (hf : f ∈ 𝒜 1) :
    (rankOneIngredient 𝒜 hf).Potion ≃+* HomogeneousLocalization.Away 𝒜 f :=
  let hsub : (rankOneIngredient 𝒜 hf).toSubmonoid = Submonoid.powers f :=
    rankOneIngredient_toSubmonoid 𝒜 hf
  let eNat := intGradedHomogeneousEquiv 𝒜 (Submonoid.powers f)
  let toFun : (rankOneIngredient 𝒜 hf).Potion → HomogeneousLocalization.Away 𝒜 f :=
    fun z ↦ eNat (HomogeneousLocalization.mapId (intGradedPiece 𝒜) hsub.le z)
  let invFun : HomogeneousLocalization.Away 𝒜 f → (rankOneIngredient 𝒜 hf).Potion :=
    fun w ↦ HomogeneousLocalization.mapId (intGradedPiece 𝒜) hsub.ge (eNat.symm w)
  { toFun := toFun, invFun := invFun
    left_inv z := by dsimp only [toFun, invFun]; rw [RingEquiv.symm_apply_apply, mapId_mapId_eq]
    right_inv w := by dsimp only [toFun, invFun]; rw [mapId_mapId_eq, RingEquiv.apply_symm_apply]
    map_mul' z₁ z₂ := map_mul
      (eNat.toRingHom.comp (HomogeneousLocalization.mapId (intGradedPiece 𝒜) hsub.le)) z₁ z₂
    map_add' z₁ z₂ := map_add
      (eNat.toRingHom.comp (HomogeneousLocalization.mapId (intGradedPiece 𝒜) hsub.le)) z₁ z₂ }

private lemma val_rankOnePotionEquivAway_symm {f : A} (hf : f ∈ 𝒜 1)
    (w : HomogeneousLocalization.Away 𝒜 f) :
    ((rankOnePotionEquivAway 𝒜 hf).symm w).val =
      IsLocalization.map (Localization (rankOneIngredient 𝒜 hf).toSubmonoid)
        (RingHom.id A) (comapId_le (rankOneIngredient_toSubmonoid 𝒜 hf).ge) w.val := by
  change (HomogeneousLocalization.mapId (intGradedPiece 𝒜)
      (rankOneIngredient_toSubmonoid 𝒜 hf).ge
      ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers f)).symm w)).val = _
  rw [val_mapId]; congr 1
  simpa only [val_intGradedHomogeneousEquiv] using
    congrArg HomogeneousLocalization.val
      ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers f)).apply_symm_apply w)

/-- Canonical open immersion from the rank-one `MultigradedProj` affine chart
`Spec (.of (rankOneIngredient 𝒜 hf).Potion)` into `Proj 𝒜`. -/
def rankOneChartToProj {f : A} (hf : f ∈ 𝒜 1) :
    Spec (.of (rankOneIngredient 𝒜 hf).Potion) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (rankOnePotionEquivAway 𝒜 hf).symm.toRingHom) ≫
    Proj.awayι 𝒜 f hf one_pos

/-- Definitional unfolding of `rankOneChartToProj`. -/
theorem rankOneChartToProj_def {f : A} (hf : f ∈ 𝒜 1) :
    rankOneChartToProj 𝒜 hf =
      Spec.map (CommRingCat.ofHom (rankOnePotionEquivAway 𝒜 hf).symm.toRingHom) ≫
        Proj.awayι 𝒜 f hf one_pos := by rfl

private lemma isLocalization_awayMul_of_sup {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    IsLocalization (Submonoid.powers (f * g))
      (Localization (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toSubmonoid) := by
  let P := (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toSubmonoid
  have hP : P = Submonoid.powers f ⊔ Submonoid.powers g := by
    change (rankOneIngredient 𝒜 hf).toSubmonoid ⊔ (rankOneIngredient 𝒜 hg).toSubmonoid = _
    rw [rankOneIngredient_toSubmonoid 𝒜 hf, rankOneIngredient_toSubmonoid 𝒜 hg]
  refine IsLocalization.Away.mk (f * g) ?_ ?_ ?_
  · have hmem : f * g ∈ P := by
      rw [hP]
      exact mul_mem (le_sup_left (b := Submonoid.powers g) (Submonoid.mem_powers f))
        (le_sup_right (a := Submonoid.powers f) (Submonoid.mem_powers g))
    exact IsLocalization.map_units (Localization P) ⟨f * g, hmem⟩
  · intro z
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj P z
    have hsP : (s : A) ∈ Submonoid.powers f ⊔ Submonoid.powers g := hP ▸ s.2
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hfab⟩ := Submonoid.mem_sup.mp hsP
    refine ⟨a + b, x * g ^ a * f ^ b, ?_⟩
    have hsp : (f * g) ^ (a + b) = (s : A) * (g ^ a * f ^ b) := by
      rw [← hfab, mul_pow, pow_add, pow_add]; ring
    dsimp only at hxs ⊢
    rw [← map_pow, hsp, map_mul, ← mul_assoc, hxs, ← map_mul]
    congr 1; ring
  · intro a b hab
    obtain ⟨⟨s, hs⟩, hseq⟩ := IsLocalization.exists_of_eq (M := P) hab
    rw [hP, Submonoid.mem_sup] at hs
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := hs
    refine ⟨i + j, ?_⟩
    calc (f * g) ^ (i + j) * a = (g ^ i * f ^ j) * (f ^ i * g ^ j * a) := by
          rw [pow_add, mul_pow, mul_pow]; ring
      _ = (g ^ i * f ^ j) * (f ^ i * g ^ j * b) := by rw [hseq]
      _ = (f * g) ^ (i + j) * b := by rw [pow_add, mul_pow, mul_pow]; ring

private lemma supPotion_le_powers_inclusion {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Submonoid.powers (f * g) ≤ (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toSubmonoid :=
  Submonoid.powers_le.mpr (mul_mem
    (le_sup_left (b := (rankOneIngredient 𝒜 hg).toSubmonoid)
      (by rw [rankOneIngredient_toSubmonoid 𝒜 hf]; exact Submonoid.mem_powers f))
    (le_sup_right (a := (rankOneIngredient 𝒜 hf).toSubmonoid)
      (by rw [rankOneIngredient_toSubmonoid 𝒜 hg]; exact Submonoid.mem_powers g)))

private lemma rankOneSupPotion_exists_val {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    let P := (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toSubmonoid
    let _ : IsLocalization (Submonoid.powers (f * g)) (Localization P) :=
      isLocalization_awayMul_of_sup 𝒜 hf hg
    let eLoc : Localization P ≃+* Localization (Submonoid.powers (f * g)) :=
      (IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization P) _).toRingEquiv
    ∀ z : (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).Potion,
      ∃ w : HomogeneousLocalization.Away 𝒜 (f * g), w.val = eLoc z.val := by
  intro P _ eLoc z
  let eAlg := IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization P)
    (Localization (Submonoid.powers (f * g)))
  have heLoc_mk : ∀ (a : A) (k : ℕ),
      eLoc (IsLocalization.mk' (Localization P) a ⟨(f * g) ^ k,
        supPotion_le_powers_inclusion 𝒜 hf hg (pow_mem (Submonoid.mem_powers _) k)⟩) =
        Localization.mk a ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩ := fun a k ↦ by
    have h1 : eLoc (algebraMap A (Localization P) a) =
        algebraMap A (Localization (Submonoid.powers (f * g))) a := eAlg.commutes a
    have h2 : eLoc (algebraMap A (Localization P) ((f * g) ^ k)) =
        algebraMap A (Localization (Submonoid.powers (f * g))) ((f * g) ^ k) :=
      eAlg.commutes ((f * g) ^ k)
    apply IsUnit.mul_right_cancel (IsLocalization.map_units
      (Localization (Submonoid.powers (f * g))) ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩)
    change eLoc _ * algebraMap A (Localization (Submonoid.powers (f * g))) ((f * g) ^ k) =
      Localization.mk a ⟨(f * g) ^ k, pow_mem (Submonoid.mem_powers _) k⟩ *
        algebraMap A (Localization (Submonoid.powers (f * g))) ((f * g) ^ k)
    rw [← h2, ← map_mul, IsLocalization.mk'_spec, h1, h2, Localization.mk_eq_mk',
      IsLocalization.mk'_spec]
  obtain ⟨⟨d, num, den, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  have hden' : (den : A) ∈ Submonoid.powers f ⊔ Submonoid.powers g := by
    change (den : A) ∈ (rankOneIngredient 𝒜 hf).toSubmonoid ⊔
      (rankOneIngredient 𝒜 hg).toSubmonoid at hden
    rwa [rankOneIngredient_toSubmonoid 𝒜 hf, rankOneIngredient_toSubmonoid 𝒜 hg] at hden
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hfab⟩ := Submonoid.mem_sup.mp hden'
  by_cases hd : 0 ≤ d
  · have hnumA : (num : A) ∈ 𝒜 d.toNat := (mem_intGradedPiece_of_nonneg 𝒜 hd num.1).mp num.2
    have hdenA : (den : A) ∈ 𝒜 d.toNat := (mem_intGradedPiece_of_nonneg 𝒜 hd den.1).mp den.2
    by_cases hzero : f ^ a * g ^ b = 0
    · have _ : Subsingleton (Localization P) := IsLocalization.subsingleton (hzero ▸ hfab ▸ hden)
      have ha : f ^ max a b = f ^ a * f ^ (max a b - a) := by rw [← pow_add]; congr 1; omega
      have hb : g ^ max a b = g ^ b * g ^ (max a b - b) := by rw [← pow_add]; congr 1; omega
      have h0fg : (0 : A) ∈ Submonoid.powers (f * g) := ⟨max a b, by
        dsimp only; rw [mul_pow, ha, hb]
        calc (f ^ a * f ^ (max a b - a)) * (g ^ b * g ^ (max a b - b)) =
              (f ^ a * g ^ b) * (f ^ (max a b - a) * g ^ (max a b - b)) := by ring
          _ = 0 := by rw [hzero, zero_mul]⟩
      have _ : Subsingleton (Localization (Submonoid.powers (f * g))) :=
        IsLocalization.subsingleton h0fg
      exact ⟨0, Subsingleton.elim _ _⟩
    · have hfabA : f ^ a * g ^ b ∈ 𝒜 (a + b) := SetLike.mul_mem_graded
        (by simpa using SetLike.pow_mem_graded a hf) (by simpa using SetLike.pow_mem_graded b hg)
      have hdeg := DirectSum.degree_eq_of_mem_mem 𝒜 hdenA (hfab ▸ hfabA) (hfab ▸ hzero)
      have hga_fb : g ^ a * f ^ b ∈ 𝒜 (a + b) := SetLike.mul_mem_graded
        (by simpa using SetLike.pow_mem_graded a hg) (by simpa using SetLike.pow_mem_graded b hf)
      have hnum_fg : g ^ a * f ^ b * (num : A) ∈ 𝒜 ((a + b) • 2) := by
        have h1 := SetLike.mul_mem_graded hga_fb hnumA
        rwa [hdeg, show a + b + (a + b) = (a + b) • 2 by simp [smul_eq_mul]; ring] at h1
      refine ⟨HomogeneousLocalization.Away.mk 𝒜 (SetLike.mul_mem_graded hf hg) (a + b)
        (g ^ a * f ^ b * (num : A)) hnum_fg, ?_⟩
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk, ← heLoc_mk]
      refine congrArg eLoc ?_
      rw [← Localization.mk_eq_mk', Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, ← hfab]
      rw [pow_add, mul_pow, mul_pow]; ring
  · have hden0 : (den : A) = 0 := (mem_intGradedPiece_of_neg 𝒜 (not_le.mp hd) den.1).mp den.2
    have _ : Subsingleton (Localization P) := IsLocalization.subsingleton (hden0 ▸ hden)
    have _ : Subsingleton (Localization (Submonoid.powers (f * g))) :=
      eLoc.symm.injective.subsingleton
    exact ⟨0, Subsingleton.elim _ _⟩

/-- Ring isomorphism identifying the overlap potion
`(rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).Potion` with
`HomogeneousLocalization.Away 𝒜 (f * g)`. -/
def rankOneSupPotionEquivAwayMul {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).Potion ≃+*
      HomogeneousLocalization.Away 𝒜 (f * g) :=
  let P := (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toSubmonoid
  let _ : IsLocalization (Submonoid.powers (f * g)) (Localization P) :=
    isLocalization_awayMul_of_sup 𝒜 hf hg
  let eLoc : Localization P ≃+* Localization (Submonoid.powers (f * g)) :=
    (IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization P) _).toRingEquiv
  let toFun : (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).Potion →
      HomogeneousLocalization.Away 𝒜 (f * g) :=
    fun z ↦ (rankOneSupPotion_exists_val 𝒜 hf hg z).choose
  have htoFun : ∀ z, (toFun z).val = eLoc z.val :=
    fun z ↦ (rankOneSupPotion_exists_val 𝒜 hf hg z).choose_spec
  let invFun : HomogeneousLocalization.Away 𝒜 (f * g) →
      (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).Potion :=
    fun w ↦ HomogeneousLocalization.mapId (intGradedPiece 𝒜)
      (supPotion_le_powers_inclusion 𝒜 hf hg)
      ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers (f * g))).symm w)
  have hinvFun : ∀ w, eLoc (invFun w).val = w.val := fun w ↦ by
    change eLoc (HomogeneousLocalization.mapId (intGradedPiece 𝒜)
      (supPotion_le_powers_inclusion 𝒜 hf hg)
      ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers (f * g))).symm w)).val = w.val
    have hwval : ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers (f * g))).symm w).val = w.val := by
      simpa only [val_intGradedHomogeneousEquiv] using congrArg HomogeneousLocalization.val
        ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers (f * g))).apply_symm_apply w)
    rw [val_mapId, hwval]
    have hcomp : eLoc.toRingHom.comp (IsLocalization.map (Localization P) (RingHom.id A)
        (comapId_le (supPotion_le_powers_inclusion 𝒜 hf hg))) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (f * g))
      ext a; simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, IsLocalization.map_eq,
        RingHom.id_apply]
      exact (IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization P) _).commutes a
    exact DFunLike.congr_fun hcomp w.val
  { toFun := toFun, invFun := invFun
    left_inv z := HomogeneousLocalization.val_injective _ <|
      eLoc.injective ((hinvFun _).trans (htoFun z))
    right_inv w := HomogeneousLocalization.val_injective _ <| (htoFun _).trans (hinvFun w)
    map_mul' z₁ z₂ := HomogeneousLocalization.val_injective _ <| by
      rw [HomogeneousLocalization.val_mul, htoFun, htoFun, htoFun, HomogeneousLocalization.val_mul,
        map_mul]
    map_add' z₁ z₂ := HomogeneousLocalization.val_injective _ <| by
      rw [HomogeneousLocalization.val_add, htoFun, htoFun, htoFun, HomogeneousLocalization.val_add,
        map_add] }

private lemma val_rankOneSupPotionEquivAwayMul_symm {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (w : HomogeneousLocalization.Away 𝒜 (f * g)) :
    ((rankOneSupPotionEquivAwayMul 𝒜 hf hg).symm w).val =
      IsLocalization.map
        (Localization (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toSubmonoid)
        (RingHom.id A) (comapId_le (supPotion_le_powers_inclusion 𝒜 hf hg)) w.val := by
  change (HomogeneousLocalization.mapId (intGradedPiece 𝒜)
    (supPotion_le_powers_inclusion 𝒜 hf hg)
    ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers (f * g))).symm w)).val = _
  rw [val_mapId]; congr 1
  simpa only [val_intGradedHomogeneousEquiv] using congrArg HomogeneousLocalization.val
    ((intGradedHomogeneousEquiv 𝒜 (Submonoid.powers (f * g))).apply_symm_apply w)

private lemma rankOneSupPotion_awayMap_left {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    ((rankOneSupPotionEquivAwayMul 𝒜 hf hg).symm.toRingHom.comp
        (HomogeneousLocalization.awayMap 𝒜 hg (rfl : f * g = f * g))) =
      (Potion.inclusion (le_sup_left : (rankOneIngredient 𝒜 hf).toHomogeneousSubmonoid ≤
          (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toHomogeneousSubmonoid)).comp
        (rankOnePotionEquivAway 𝒜 hf).symm.toRingHom := by
  refine RingHom.ext fun w ↦ HomogeneousLocalization.val_injective _ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
    val_rankOneSupPotionEquivAwayMul_symm, HomogeneousLocalization.val_awayMap,
    Potion.inclusion_def, val_mapId, val_rankOnePotionEquivAway_symm,
    ← RingHom.comp_apply, ← RingHom.comp_apply]
  refine DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers f)
    (RingHom.ext fun a ↦ ?_)) w.val
  simp [Localization.awayLift, IsLocalization.Away.lift_eq, IsLocalization.map_eq]

private lemma rankOneSupPotion_awayMap_right {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    ((rankOneSupPotionEquivAwayMul 𝒜 hf hg).symm.toRingHom.comp
        (HomogeneousLocalization.awayMap 𝒜 hf (mul_comm f g))) =
      (Potion.inclusion (le_sup_right : (rankOneIngredient 𝒜 hg).toHomogeneousSubmonoid ≤
          (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toHomogeneousSubmonoid)).comp
        (rankOnePotionEquivAway 𝒜 hg).symm.toRingHom := by
  refine RingHom.ext fun w ↦ HomogeneousLocalization.val_injective _ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
    val_rankOneSupPotionEquivAwayMul_symm, HomogeneousLocalization.val_awayMap,
    Potion.inclusion_def, val_mapId, val_rankOnePotionEquivAway_symm,
    ← RingHom.comp_apply, ← RingHom.comp_apply]
  refine DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers g)
    (RingHom.ext fun a ↦ ?_)) w.val
  simp [Localization.awayLift, IsLocalization.Away.lift_eq, IsLocalization.map_eq]

private lemma rankOneChartToProj_sup_compat {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_left :
        (rankOneIngredient 𝒜 hf).toHomogeneousSubmonoid ≤
          (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toHomogeneousSubmonoid))) ≫
        rankOneChartToProj 𝒜 hf =
      Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_right :
        (rankOneIngredient 𝒜 hg).toHomogeneousSubmonoid ≤
          (rankOneIngredient 𝒜 hf ⊔ rankOneIngredient 𝒜 hg).toHomogeneousSubmonoid))) ≫
        rankOneChartToProj 𝒜 hg := by
  dsimp only [rankOneChartToProj]
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← rankOneSupPotion_awayMap_left 𝒜 hf hg, ← rankOneSupPotion_awayMap_right 𝒜 hf hg,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

/-- **Rank-one `MultigradedProj` gluing compatibility**: for any family `f : τ → A` of degree-one
homogeneous elements (`[Small.{u} τ]`) and `ℱ i := rankOneIngredient 𝒜 (hf i)`, the chart maps
`rankOneChartToProj 𝒜 (hf i)` agree on every pairwise fiber product
`pullback (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j)`. -/
theorem rankOneMultigradedProj_glueCompat {τ : Type w} [Small.{u} τ] (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (i j : τ) :
    let ℱ : τ → GoodPotionIngredient (intGradedPiece 𝒜) := fun k ↦ rankOneIngredient 𝒜 (hf k)
    pullback.fst (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≫
        rankOneChartToProj 𝒜 (hf i) =
      pullback.snd (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≫
        rankOneChartToProj 𝒜 (hf j) := by
  intro ℱ
  rw [← cancel_epi (MultigradedProj.pullbackιIso ℱ i j).inv,
    MultigradedProj.pullbackιIso_inv_fst_assoc, MultigradedProj.pullbackιIso_inv_snd_assoc]
  exact rankOneChartToProj_sup_compat 𝒜 (hf i) (hf j)

/-- Canonical scheme morphism `MultigradedProj ℱ ⟶ Proj 𝒜` glued from `rankOneChartToProj` for a
family of degree-one homogeneous elements `f : τ → A`. -/
def rankOneMultigradedProjToProj {τ : Type w} [Small.{u} τ] (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) :
    MultigradedProj (fun k ↦ rankOneIngredient 𝒜 (hf k)) ⟶ Proj 𝒜 :=
  (MultigradedProj.openCover (fun k ↦ rankOneIngredient 𝒜 (hf k))).glueMorphisms
    (fun i ↦ rankOneChartToProj 𝒜 (hf i))
    (fun i j ↦ rankOneMultigradedProj_glueCompat 𝒜 f hf i j)

/-- Restricting `rankOneMultigradedProjToProj` to the `i`-th chart yields `rankOneChartToProj`. -/
@[reassoc (attr := simp)]
theorem ι_rankOneMultigradedProjToProj {τ : Type w} [Small.{u} τ] (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (i : τ) :
    let ℱ : τ → GoodPotionIngredient (intGradedPiece 𝒜) := fun k ↦ rankOneIngredient 𝒜 (hf k)
    MultigradedProj.ι ℱ i ≫ rankOneMultigradedProjToProj 𝒜 f hf =
      rankOneChartToProj 𝒜 (hf i) :=
  (MultigradedProj.openCover (fun k ↦ rankOneIngredient 𝒜 (hf k))).ι_glueMorphisms
    (fun i ↦ rankOneChartToProj 𝒜 (hf i))
    (fun i j ↦ rankOneMultigradedProj_glueCompat 𝒜 f hf i j) i

/-- Canonical degree-zero ring homomorphism `𝒜 0 →+* ULift.{0, u} (intGradedPiece 𝒜 0)`. -/
def intGradedZeroRingHom : 𝒜 0 →+* ULift.{0, u} (intGradedPiece 𝒜 0) where
  toFun a := ⟨⟨a.1, (mem_intGradedPiece_natCast 𝒜 0 a.1).mpr a.2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `rankOneMultigradedProjToProj` commutes with the degree-zero structure morphisms to
`Spec (.of (𝒜 0))`. -/
@[reassoc (attr := simp)]
theorem rankOneMultigradedProjToProj_toSpecZero {τ : Type w} [Small.{u} τ] (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) :
    let ℱ : τ → GoodPotionIngredient (intGradedPiece 𝒜) := fun k ↦ rankOneIngredient 𝒜 (hf k)
    rankOneMultigradedProjToProj 𝒜 f hf ≫ Proj.toSpecZero 𝒜 =
      MultigradedProj.toSpecZero ℱ ≫
        Spec.map (CommRingCat.ofHom (intGradedZeroRingHom 𝒜)) := by
  intro ℱ
  refine (MultigradedProj.openCover ℱ).hom_ext _ _ fun (i : τ) ↦ ?_
  change MultigradedProj.ι ℱ i ≫ rankOneMultigradedProjToProj 𝒜 f hf ≫ Proj.toSpecZero 𝒜 =
    MultigradedProj.ι ℱ i ≫ MultigradedProj.toSpecZero ℱ ≫
      Spec.map (CommRingCat.ofHom (intGradedZeroRingHom 𝒜))
  rw [← Category.assoc, ι_rankOneMultigradedProjToProj, rankOneChartToProj_def, Category.assoc,
    Proj.awayι_toSpecZero, ← Category.assoc, MultigradedProj.ι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun a ↦ HomogeneousLocalization.val_injective _ ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    val_rankOnePotionEquivAway_symm, HomogeneousLocalization.val_fromZeroRingHom]
  change IsLocalization.map (Localization (rankOneIngredient 𝒜 (hf i)).toSubmonoid)
      (RingHom.id A) (comapId_le (rankOneIngredient_toSubmonoid 𝒜 (hf i)).ge)
      (algebraMap A (Localization (Submonoid.powers (f i))) (a : A)) =
    (HomogeneousLocalization.fromZeroRingHom (intGradedPiece 𝒜)
      (rankOneIngredient 𝒜 (hf i)).toSubmonoid
      ((@ULift.ringEquiv (intGradedPiece 𝒜 0) _) (intGradedZeroRingHom 𝒜 a))).val
  rw [IsLocalization.map_eq, RingHom.id_apply, HomogeneousLocalization.val_fromZeroRingHom]; rfl

/-- When `{Proj.basicOpen 𝒜 (f i)}` covers `Proj 𝒜`, `rankOneMultigradedProjToProj 𝒜 f hf` is an
isomorphism `MultigradedProj ℱ ≅ Proj 𝒜`. -/
theorem isIso_rankOneMultigradedProjToProj_of_iSup_eq_top {τ : Type w} [Small.{u} τ]
    (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) :
    IsIso (rankOneMultigradedProjToProj 𝒜 f hf) := by
  let ℱ : τ → GoodPotionIngredient (intGradedPiece 𝒜) := fun k ↦ rankOneIngredient 𝒜 (hf k)
  let cov : (Proj 𝒜).OpenCover :=
    { I₀ := τ
      X i := Spec (.of (HomogeneousLocalization.Away 𝒜 (f i)))
      f i := Proj.awayι 𝒜 (f i) (hf i) one_pos
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
        obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
        obtain ⟨y, hy⟩ := (Proj.opensRange_awayι 𝒜 (f i) (hf i) one_pos).symm ▸ hxi
        exact ⟨i, y, hy⟩ }
  let g_chart (i : τ) : cov.X i ⟶ MultigradedProj ℱ :=
    Spec.map (CommRingCat.ofHom (rankOnePotionEquivAway 𝒜 (hf i)).toRingHom) ≫
      MultigradedProj.ι ℱ i
  have hg_compat (i j : τ) :
      pullback.fst (cov.f i) (cov.f j) ≫ g_chart i =
        pullback.snd (cov.f i) (cov.f j) ≫ g_chart j := by
    let pb := Proj.pullbackAwayιIso 𝒜 (hf i) one_pos (hf j) one_pos (rfl : f i * f j = f i * f j)
    rw [← cancel_epi pb.inv]
    change (pb.inv ≫ pullback.fst _ _) ≫ g_chart i = (pb.inv ≫ pullback.snd _ _) ≫ g_chart j
    rw [Proj.pullbackAwayιIso_inv_fst, Proj.pullbackAwayιIso_inv_snd]
    dsimp only [g_chart]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hL : (HomogeneousLocalization.awayMap 𝒜 (hf j) (rfl : f i * f j = f i * f j)).comp
          (rankOnePotionEquivAway 𝒜 (hf i)).toRingHom =
        (rankOneSupPotionEquivAwayMul 𝒜 (hf i) (hf j)).toRingHom.comp
          (Potion.inclusion (le_sup_left :
            (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid)) := by
      ext z
      simpa [RingEquiv.apply_symm_apply] using congrArg HomogeneousLocalization.val
        (congrArg (rankOneSupPotionEquivAwayMul 𝒜 (hf i) (hf j)) (congrFun
          (congrArg DFunLike.coe (rankOneSupPotion_awayMap_left 𝒜 (hf i) (hf j)))
          (rankOnePotionEquivAway 𝒜 (hf i) z)))
    have hR : (HomogeneousLocalization.awayMap 𝒜 (hf i) (mul_comm (f i) (f j))).comp
          (rankOnePotionEquivAway 𝒜 (hf j)).toRingHom =
        (rankOneSupPotionEquivAwayMul 𝒜 (hf i) (hf j)).toRingHom.comp
          (Potion.inclusion (le_sup_right :
            (ℱ j).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid)) := by
      ext z
      simpa [RingEquiv.apply_symm_apply] using congrArg HomogeneousLocalization.val
        (congrArg (rankOneSupPotionEquivAwayMul 𝒜 (hf i) (hf j)) (congrFun
          (congrArg DFunLike.coe (rankOneSupPotion_awayMap_right 𝒜 (hf i) (hf j)))
          (rankOnePotionEquivAway 𝒜 (hf j) z)))
    rw [hL, hR, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc]
    congr 1
    rw [← MultigradedProj.pullbackιIso_inv_fst ℱ i j,
      ← MultigradedProj.pullbackιIso_inv_snd ℱ i j, Category.assoc, Category.assoc,
      pullback.condition]
  let invHom : Proj 𝒜 ⟶ MultigradedProj ℱ := cov.glueMorphisms g_chart hg_compat
  refine ⟨invHom, (MultigradedProj.openCover ℱ).hom_ext _ _ fun (i : τ) ↦ ?_,
    cov.hom_ext _ _ fun (i : τ) ↦ ?_⟩
  · change MultigradedProj.ι ℱ i ≫ rankOneMultigradedProjToProj 𝒜 f hf ≫ invHom =
      MultigradedProj.ι ℱ i ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ι_rankOneMultigradedProjToProj,
      rankOneChartToProj_def, Category.assoc, cov.ι_glueMorphisms g_chart hg_compat i]
    dsimp only [g_chart]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [show (rankOnePotionEquivAway 𝒜 (hf i)).symm.toRingHom.comp
        (rankOnePotionEquivAway 𝒜 (hf i)).toRingHom = RingHom.id _ from
      RingHom.ext fun x ↦ (rankOnePotionEquivAway 𝒜 (hf i)).symm_apply_apply x,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  · rw [Category.comp_id, ← Category.assoc, cov.ι_glueMorphisms g_chart hg_compat i]
    dsimp only [g_chart]
    rw [Category.assoc, ι_rankOneMultigradedProjToProj, rankOneChartToProj_def,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [show (rankOnePotionEquivAway 𝒜 (hf i)).toRingHom.comp
        (rankOnePotionEquivAway 𝒜 (hf i)).symm.toRingHom = RingHom.id _ from
      RingHom.ext fun x ↦ (rankOnePotionEquivAway 𝒜 (hf i)).apply_symm_apply x,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

end RankOneMultigradedBridge

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra
open scoped AlgebraicGeometry.TwistingMultigradedInterop

private noncomputable def evalOneTwoHom :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) ℚ where
  __ := (MvPolynomial.aeval (fun j : Fin 2 ↦
    if j = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) else 2 * MvPolynomial.X 0)).toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    simpa [one_mul] using MvPolynomial.IsHomogeneous.aeval hp _ (n := 1) fun j ↦ by
      by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte]
      · exact MvPolynomial.isHomogeneous_X ℚ 0
      · rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 1) ℚ) 2]
        exact (MvPolynomial.isHomogeneous_X (R := ℚ) (0 : Fin 1)).C_mul 2

private lemma evalOneTwoHom_X0 :
    evalOneTwoHom (MvPolynomial.X 0) = (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
  simp [evalOneTwoHom]

private lemma evalOneTwoHom_X1 :
    evalOneTwoHom (MvPolynomial.X 1) = 2 * (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
  simp [evalOneTwoHom]

private noncomputable def projLinePointOneTwo :
    _root_.ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) where
  asHomogeneousIdeal :=
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).comap evalOneTwoHom
  isPrime :=
    have _ : ((⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal).IsPrime := Ideal.isPrime_bot
    Ideal.IsPrime.comap evalOneTwoHom.toRingHom
  not_irrelevant_le h := by
    have h0 : evalOneTwoHom (MvPolynomial.X 0) = 0 := h <|
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X ℚ 0)
    exact MvPolynomial.X_ne_zero 0 (evalOneTwoHom_X0 ▸ h0)

/-- Positive and negative witness on `MvPolynomial (Fin 2) ℚ`: the chart transition unit between
`X 0` and `X 1` on `D₊(X 0) ⊓ D₊(X 1)` is nontrivial (`≠ 1`), whereas the self-transition unit on
`D₊(X 0)` is `1`. -/
theorem exists_chartTransitionUnit_ne_one_mvPoly_fin2 :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
    let hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℚ 0
    let hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℚ 1
    let U := Proj.basicOpen 𝒜 (MvPolynomial.X 0) ⊓ Proj.basicOpen 𝒜 (MvPolynomial.X 1)
    chartTransitionUnit hx0 hx1 (inf_le_left : U ≤ _) (inf_le_right : U ≤ _) ≠ 1 ∧
      chartTransitionUnit hx0 hx0 (inf_le_left : U ≤ _) (inf_le_left : U ≤ _) = 1 := by
  intro 𝒜 hx0 hx1 U
  refine ⟨fun h1 ↦ ?_, chartTransitionUnit_self hx0 inf_le_left⟩
  have hp0 : projLinePointOneTwo ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 0) := fun hm ↦ by
    change evalOneTwoHom (MvPolynomial.X 0) = 0 at hm
    exact MvPolynomial.X_ne_zero 0 (evalOneTwoHom_X0 ▸ hm)
  have hp1 : projLinePointOneTwo ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 1) := fun hm ↦ by
    change evalOneTwoHom (MvPolynomial.X 1) = 0 at hm; rw [evalOneTwoHom_X1] at hm
    have h2 : (2 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 1) ℚ) 2]
      exact MvPolynomial.C_ne_zero.mpr (by norm_num)
    exact MvPolynomial.X_ne_zero 0 (mul_left_cancel₀ h2 (hm.trans (mul_zero _).symm))
  have hpU : projLinePointOneTwo ∈ U := ⟨hp0, hp1⟩
  have hval := congrArg
    (fun u : Γ(Proj 𝒜, U)ˣ ↦ (((u : Γ(Proj 𝒜, U)).1 ⟨projLinePointOneTwo, hpU⟩).val)) h1
  have hsec := val_chartTransitionSection_apply hx0 hx1 (inf_le_left : U ≤ _)
    (inf_le_right : U ≤ _) ⟨projLinePointOneTwo, hpU⟩
  have hval' : Localization.mk (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      ⟨MvPolynomial.X 0, (inf_le_left : U ≤ _) hpU⟩ =
      (1 : Localization (projLinePointOneTwo.asHomogeneousIdeal.toIdeal.primeCompl)) := by
    let _ := projLinePointOneTwo.isPrime
    exact hsec.symm.trans (hval.trans HomogeneousLocalization.val_one)
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval'
  obtain ⟨⟨c, hc⟩, hceq⟩ := hval'
  simp only [OneMemClass.coe_one, one_mul, mul_one] at hceq
  have hev := congrArg evalOneTwoHom hceq
  rw [map_mul, map_mul, evalOneTwoHom_X1, evalOneTwoHom_X0] at hev
  have hsub : evalOneTwoHom c * (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by
    have h0 := sub_eq_zero.mpr hev
    calc evalOneTwoHom c * MvPolynomial.X 0 =
          evalOneTwoHom c * (2 * MvPolynomial.X 0) - evalOneTwoHom c * MvPolynomial.X 0 := by ring
      _ = 0 := h0
  exact (mul_eq_zero.mp hsub).elim hc (MvPolynomial.X_ne_zero 0)

private noncomputable def evalProjPointHom (k : Fin 2) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℤ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) ℤ where
  __ := (MvPolynomial.aeval
    (fun j : Fin 2 ↦ if j = k then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 0)).toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    simpa [one_mul] using MvPolynomial.IsHomogeneous.aeval hp _ (n := 1) fun j ↦ by
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte]; exact MvPolynomial.isHomogeneous_X ℤ 0
      · simp only [hj, ↓reduceIte]; exact MvPolynomial.isHomogeneous_zero (Fin 1) ℤ 1

private noncomputable def mvPolyFin2Point (k : Fin 2) :
    _root_.ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) where
  asHomogeneousIdeal :=
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℤ)).comap (evalProjPointHom k)
  isPrime :=
    have _ : ((⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℤ)).toIdeal).IsPrime := Ideal.isPrime_bot
    Ideal.IsPrime.comap (evalProjPointHom k).toRingHom
  not_irrelevant_le h := by
    have h0 : evalProjPointHom k (MvPolynomial.X k) = 0 := h <|
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X ℤ k)
    have hk : evalProjPointHom k (MvPolynomial.X k) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) := by simp [evalProjPointHom]
    exact MvPolynomial.X_ne_zero 0 (hk ▸ h0)

/-- Concrete rank-one `MultigradedProj` isomorphism witness over `MvPolynomial (Fin 2) ℤ`:
for the two degree-one coordinate charts `X 0` and `X 1`, `rankOneMultigradedProjToProj` is a
scheme isomorphism `MultigradedProj ℱ ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)`
between nontrivial schemes. -/
theorem mvPolynomial_fin2_rankOneMultigradedProj_witness :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℤ
    let f : Fin 2 → MvPolynomial (Fin 2) ℤ := ![MvPolynomial.X 0, MvPolynomial.X 1]
    let hf : ∀ i, f i ∈ 𝒜 1 := fun i ↦ by fin_cases i <;> exact MvPolynomial.isHomogeneous_X ℤ _
    IsIso (rankOneMultigradedProjToProj 𝒜 f hf) ∧
      Nontrivial (Proj 𝒜) ∧
      Nontrivial (MultigradedProj (fun k ↦ rankOneIngredient 𝒜 (hf k))) := by
  intro 𝒜 f hf
  have hgen : ∀ p : MvPolynomial (Fin 2) ℤ, p ∈ Algebra.adjoin (𝒜 0) (Set.range f) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have hC : MvPolynomial.C r ∈ 𝒜 0 := by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_C (R := ℤ) (σ := Fin 2) r
      exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, hC⟩ : 𝒜 0)
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X _ i hp =>
      exact mul_mem hp (Algebra.subset_adjoin ⟨i, by fin_cases i <;> rfl⟩)
  have hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 f (fun i ↦ ⟨1, hf i⟩) (eq_top_iff.mpr fun p _ ↦ hgen p)
  have hiso := isIso_rankOneMultigradedProjToProj_of_iSup_eq_top 𝒜 f hf hcover
  have hproj_nt : Nontrivial (Proj 𝒜) := ⟨mvPolyFin2Point 0, mvPolyFin2Point 1, fun h ↦ by
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∈
        (mvPolyFin2Point 1).asHomogeneousIdeal := by
      change evalProjPointHom 1 (MvPolynomial.X 0) = 0; simp [evalProjPointHom]
    rw [← h] at h0
    have h0' : evalProjPointHom 0 (MvPolynomial.X 0) = 0 := h0
    have hk : evalProjPointHom 0 (MvPolynomial.X 0) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) := by simp [evalProjPointHom]
    exact MvPolynomial.X_ne_zero 0 (hk ▸ h0')⟩
  have hm_nt : Nontrivial (MultigradedProj (fun k ↦ rankOneIngredient 𝒜 (hf k))) := by
    let e := asIso (rankOneMultigradedProjToProj 𝒜 f hf)
    obtain ⟨x, y, hxy⟩ := hproj_nt
    exact ⟨e.inv x, e.inv y, fun h ↦ hxy <|
      (Scheme.inv_hom_apply e x).symm.trans ((congrArg e.hom h).trans (Scheme.inv_hom_apply e y))⟩
  exact ⟨hiso, hproj_nt, hm_nt⟩

end Witnesses

end MultigradedProjBridges

end AlgebraicGeometry.TwistingMultigradedInterop
