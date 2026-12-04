module

public import PaperLib.AlgebraicGeometry.AffineSpace.Basic
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.Localization
public import PaperLib.AlgebraicGeometry.Blowup.VectorBundle
public import PaperLib.AlgebraicGeometry.ChowGroup.Cycles
public import PaperLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Charts
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

/-!
# Chow Localization Exactness, Excision, and Zariski Affine Bundles

Following Fulton's *Intersection Theory* (§1.8–1.9), this module establishes:

1. **`ℤ`-linear and `ℚ`-linear localization exactness and open–flat base change**:
   linearized localization exactness, quotient identifications `CH_n(X) ⧸ range(i_*) ≃ₗ[ℤ]
   CH_n(U)`, low-dimension excision isomorphisms `CH_n(X) ≃ₗ[ℤ] CH_n(U)` (and `ℚ`-linear
   counterparts), and commutativity of open restriction with flat pullback.
2. **Zariski affine bundles**:
   `IsZariskiAffineBundle r π` (Zariski-local triviality over `𝔸^r_U`), structural isomorphism
   invariance, pullback stability, smoothness of relative dimension `r`, flatness, pure relative
   dimension `r`, locally-of-finite-type, affineness, and Noetherian permanence, instantiated for
   relative affine spaces `𝔸(ULift.{u} (Fin r); X) ↘ X` and rank-`r` geometric vector bundles
   `((totalSpaceScheme X).obj E.obj).hom`, together with `pureRelativeDimension_affineSpace` and
   `pureRelativeDimension_affineSpace_fin`.
3. **Non-degenerate witnesses**:
   excision `CH_1(ℙ¹_κ) ≃ₗ[ℤ] CH_1(Spec κ[X])` (sending `[ℙ¹_κ]` to `[Spec κ[X]] ≠ 0`),
   localization quotient `CH_0(ℙ¹_κ) ⧸ range(i_{∞,*}) ≃ₗ[ℤ] CH_0(Spec κ[X])`, and Zariski
   affine bundle structures over `ℙ¹_κ`.

## Main declarations

- `AlgebraicGeometry.Chow.openPullbackLinear_surjective`,
  `ker_openPullbackLinear_eq_range_pushforwardLinear`, `exact_pushforwardLinear_openPullbackLinear`,
  `quotientRangePushforwardLinearEquiv`, `openPullbackLinearEquiv`,
  `openPullbackLinearEquivOfTopologicalKrullDimLt`,
  `ker_rationalOpenPullback_eq_range_rationalPushforward`,
  `rationalQuotientRangePushforwardEquiv`, `rationalOpenPullbackEquiv`,
  `rationalOpenPullbackEquivOfTopologicalKrullDimLt`,
  `openPullbackLinear_flatPullback_of_isPullback`,
  `openPullbackLinear_comp_flatPullback_of_isPullback`,
  `rationalOpenPullback_rationalFlatPullback_of_isPullback`.
- `AlgebraicGeometry.Chow.IsZariskiAffineBundle`, `isZariskiAffineBundle_iff`,
  `IsZariskiAffineBundle.of_iso`, `IsZariskiAffineBundle.of_isPullback`,
  `IsZariskiAffineBundle.smoothOfRelativeDimension`, `IsZariskiAffineBundle.smooth`,
  `IsZariskiAffineBundle.flat`, `IsZariskiAffineBundle.pureRelativeDimension`,
  `IsZariskiAffineBundle.locallyOfFiniteType`, `IsZariskiAffineBundle.isAffineHom`,
  `IsZariskiAffineBundle.isNoetherian`, `isZariskiAffineBundle_affineSpace`,
  `isZariskiAffineBundle_totalSpaceScheme`, `pureRelativeDimension_affineSpace`,
  `pureRelativeDimension_affineSpace_fin`.
- `AlgebraicGeometry.Chow.openPullbackLinear_projectiveLine_witness`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry.Chow

/-! ### 1. `ℤ`-linear and `ℚ`-linear localization exactness and open–flat base change -/

section LinearLocalization

variable (κ : Type u) [Field κ] {Z U X Y : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
  [IsLocallyNoetherian Z] [IsLocallyNoetherian U] [IsLocallyNoetherian Y]

section NoetherianExact

variable [AlgebraicGeometry.IsNoetherian X]

/-- Over a field `κ`, the `ℤ`-linear open restriction `j^* : CH_n(X) →ₗ[ℤ] CH_n(U)` is
surjective whenever `X` is Noetherian. -/
theorem openPullbackLinear_surjective (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))]
    [IsOpenImmersion j] (n : ℤ) : Function.Surjective (openPullbackLinear κ j n) := fun b ↦ by
  obtain ⟨a, ha⟩ := ChowGroup.openPullback_surjective κ j b
  exact ⟨a, by simpa [openPullbackLinear_apply] using ha⟩

/-- For complementary closed `i : Z ⟶ X` and open `j : U ⟶ X`, the `ℤ`-linear kernel of
`j^* : CH_n(X) →ₗ[ℤ] CH_n(U)` equals the range of `i_* : CH_n(Z) →ₗ[ℤ] CH_n(X)`. -/
theorem ker_openPullbackLinear_eq_range_pushforwardLinear (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    LinearMap.ker (openPullbackLinear κ j n) = LinearMap.range (pushforwardLinear i n) := by
  ext c
  have h1 : c ∈ LinearMap.ker (openPullbackLinear κ j n) ↔
      c ∈ (ChowGroup.openPullback κ j).ker := by
    simp [openPullbackLinear_apply]
  have h2 : c ∈ LinearMap.range (pushforwardLinear i n) ↔
      c ∈ (ChowGroup.pushforward i (k := n)).range := by
    simp [pushforwardLinear_apply]
  rw [h1, h2, ChowGroup.ker_openPullback_eq_range_pushforward κ i j hij]

/-- Exactness of `CH_n(Z) →[i_*] CH_n(X) →[j^*] CH_n(U)` as `ℤ`-linear maps. -/
theorem exact_pushforwardLinear_openPullbackLinear (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    Function.Exact (pushforwardLinear i n) (openPullbackLinear κ j n) := by
  rw [LinearMap.exact_iff, ker_openPullbackLinear_eq_range_pushforwardLinear κ i j hij n]

/-- Canonical `ℤ`-linear isomorphism `(CH_n(X) ⧸ range(i_*)) ≃ₗ[ℤ] CH_n(U)` induced by the Chow
localization sequence. -/
noncomputable def quotientRangePushforwardLinearEquiv (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    (ChowGroup X n ⧸ LinearMap.range (pushforwardLinear i n)) ≃ₗ[ℤ] ChowGroup U n :=
  (Submodule.quotEquivOfEq _ _
    (ker_openPullbackLinear_eq_range_pushforwardLinear κ i j hij n).symm).trans
    (LinearMap.quotKerEquivOfSurjective (openPullbackLinear κ j n)
      (openPullbackLinear_surjective κ j n))

/-- Definitional unfolding of `quotientRangePushforwardLinearEquiv`. -/
theorem quotientRangePushforwardLinearEquiv_def (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    quotientRangePushforwardLinearEquiv κ i j hij n =
      (Submodule.quotEquivOfEq _ _
        (ker_openPullbackLinear_eq_range_pushforwardLinear κ i j hij n).symm).trans
        (LinearMap.quotKerEquivOfSurjective (openPullbackLinear κ j n)
          (openPullbackLinear_surjective κ j n)) := by
  rfl

/-- Evaluation of `quotientRangePushforwardLinearEquiv` on a quotient class `mk c`. -/
@[simp, grind =]
theorem quotientRangePushforwardLinearEquiv_mk (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (c : ChowGroup X n) :
    quotientRangePushforwardLinearEquiv κ i j hij n (Submodule.Quotient.mk c) =
      openPullbackLinear κ j n c := by
  rfl

/-- `ℤ`-linear low-dimension excision isomorphism `CH_n(X) ≃ₗ[ℤ] CH_n(U)` when `Z_{(n)} = ∅`. -/
noncomputable def openPullbackLinearEquiv (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (hZ : pointsOfDimension Z n = ∅) :
    ChowGroup X n ≃ₗ[ℤ] ChowGroup U n :=
  (ChowGroup.openPullbackEquiv κ i j hij hZ).toIntLinearEquiv

/-- Evaluation of `openPullbackLinearEquiv`. -/
@[simp, grind =]
theorem openPullbackLinearEquiv_apply (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (hZ : pointsOfDimension Z n = ∅)
    (c : ChowGroup X n) :
    openPullbackLinearEquiv κ i j hij n hZ c = openPullbackLinear κ j n c := by
  rw [openPullbackLinearEquiv, AddEquiv.coe_toIntLinearEquiv, ChowGroup.openPullbackEquiv_apply,
    openPullbackLinear_apply]

/-- Definitional unfolding of `openPullbackLinearEquiv`. -/
theorem openPullbackLinearEquiv_def (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (hZ : pointsOfDimension Z n = ∅) :
    (openPullbackLinearEquiv κ i j hij n hZ : ChowGroup X n →ₗ[ℤ] ChowGroup U n) =
      openPullbackLinear κ j n :=
  LinearMap.ext fun c ↦ openPullbackLinearEquiv_apply κ i j hij n hZ c

/-- `ℤ`-linear low-dimension excision isomorphism `CH_n(X) ≃ₗ[ℤ] CH_n(U)` when
`topologicalKrullDim Z < n`. -/
noncomputable def openPullbackLinearEquivOfTopologicalKrullDimLt (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n) :
    ChowGroup X n ≃ₗ[ℤ] ChowGroup U n :=
  openPullbackLinearEquiv κ i j hij n (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim)

/-- Definitional unfolding of `openPullbackLinearEquivOfTopologicalKrullDimLt`. -/
theorem openPullbackLinearEquivOfTopologicalKrullDimLt_def (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n) :
    openPullbackLinearEquivOfTopologicalKrullDimLt κ i j hij hdim =
      openPullbackLinearEquiv κ i j hij n
        (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim) := by
  rfl

/-- Evaluation of `openPullbackLinearEquivOfTopologicalKrullDimLt`. -/
@[simp, grind =]
theorem openPullbackLinearEquivOfTopologicalKrullDimLt_apply (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n)
    (c : ChowGroup X n) :
    openPullbackLinearEquivOfTopologicalKrullDimLt κ i j hij hdim c =
      openPullbackLinear κ j n c := by
  rw [openPullbackLinearEquivOfTopologicalKrullDimLt_def, openPullbackLinearEquiv_apply]

/-- Kernel-equals-range localization exactness for rational Chow groups:
`ker(j^*_ℚ) = range(i_{*,ℚ})`. -/
theorem ker_rationalOpenPullback_eq_range_rationalPushforward (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    LinearMap.ker (rationalOpenPullback κ j n) = LinearMap.range (rationalPushforward i n) := by
  ext c
  exact exact_rationalPushforward_rationalOpenPullback κ i j hij n c

/-- Canonical `ℚ`-linear isomorphism `(CH_n(X)_ℚ ⧸ range(i_{*,ℚ})) ≃ₗ[ℚ] CH_n(U)_ℚ`. -/
noncomputable def rationalQuotientRangePushforwardEquiv (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    (rationalChowGroup X n ⧸ LinearMap.range (rationalPushforward i n)) ≃ₗ[ℚ]
      rationalChowGroup U n :=
  (Submodule.quotEquivOfEq _ _
    (ker_rationalOpenPullback_eq_range_rationalPushforward κ i j hij n).symm).trans
    (LinearMap.quotKerEquivOfSurjective (rationalOpenPullback κ j n)
      (rationalOpenPullback_surjective κ j n))

/-- Definitional unfolding of `rationalQuotientRangePushforwardEquiv`. -/
theorem rationalQuotientRangePushforwardEquiv_def (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    rationalQuotientRangePushforwardEquiv κ i j hij n =
      (Submodule.quotEquivOfEq _ _
        (ker_rationalOpenPullback_eq_range_rationalPushforward κ i j hij n).symm).trans
        (LinearMap.quotKerEquivOfSurjective (rationalOpenPullback κ j n)
          (rationalOpenPullback_surjective κ j n)) := by
  rfl

/-- Evaluation of `rationalQuotientRangePushforwardEquiv` on `Submodule.Quotient.mk c`. -/
@[simp, grind =]
theorem rationalQuotientRangePushforwardEquiv_mk (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (c : rationalChowGroup X n) :
    rationalQuotientRangePushforwardEquiv κ i j hij n (Submodule.Quotient.mk c) =
      rationalOpenPullback κ j n c := by
  rfl

/-- `ℚ`-linear low-dimension excision isomorphism `CH_n(X)_ℚ ≃ₗ[ℚ] CH_n(U)_ℚ` when `Z_{(n)} = ∅`. -/
noncomputable def rationalOpenPullbackEquiv (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (hZ : pointsOfDimension Z n = ∅) :
    rationalChowGroup X n ≃ₗ[ℚ] rationalChowGroup U n :=
  LinearEquiv.ofBijective (rationalOpenPullback κ j n) ⟨by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨d, rfl⟩ : c ∈ LinearMap.range (rationalPushforward i n) := by
      rwa [← ker_rationalOpenPullback_eq_range_rationalPushforward κ i j hij n]
    have := ChowGroup.subsingleton_of_pointsOfDimension_eq_empty hZ
    have := rationalChowGroup_subsingleton_of_subsingleton Z (k := n)
    rw [Subsingleton.elim d 0, map_zero],
    rationalOpenPullback_surjective κ j n⟩

/-- Definitional unfolding of `rationalOpenPullbackEquiv`. -/
theorem rationalOpenPullbackEquiv_def (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (hZ : pointsOfDimension Z n = ∅) :
    (rationalOpenPullbackEquiv κ i j hij n hZ :
        rationalChowGroup X n →ₗ[ℚ] rationalChowGroup U n) =
      rationalOpenPullback κ j n := by
  rfl

/-- Evaluation of `rationalOpenPullbackEquiv`. -/
@[simp, grind =]
theorem rationalOpenPullbackEquiv_apply (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) (hZ : pointsOfDimension Z n = ∅)
    (c : rationalChowGroup X n) :
    rationalOpenPullbackEquiv κ i j hij n hZ c = rationalOpenPullback κ j n c := by
  rfl

/-- `ℚ`-linear low-dimension excision isomorphism `CH_n(X)_ℚ ≃ₗ[ℚ] CH_n(U)_ℚ` when
`topologicalKrullDim Z < n`. -/
noncomputable def rationalOpenPullbackEquivOfTopologicalKrullDimLt (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n) :
    rationalChowGroup X n ≃ₗ[ℚ] rationalChowGroup U n :=
  rationalOpenPullbackEquiv κ i j hij n
    (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim)

/-- Definitional unfolding of `rationalOpenPullbackEquivOfTopologicalKrullDimLt`. -/
theorem rationalOpenPullbackEquivOfTopologicalKrullDimLt_def (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n) :
    rationalOpenPullbackEquivOfTopologicalKrullDimLt κ i j hij hdim =
      rationalOpenPullbackEquiv κ i j hij n
        (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim) := by
  rfl

/-- Evaluation of `rationalOpenPullbackEquivOfTopologicalKrullDimLt`. -/
@[simp, grind =]
theorem rationalOpenPullbackEquivOfTopologicalKrullDimLt_apply (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [Scheme.Hom.IsOver j (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n)
    (c : rationalChowGroup X n) :
    rationalOpenPullbackEquivOfTopologicalKrullDimLt κ i j hij hdim c =
      rationalOpenPullback κ j n c := by
  rw [rationalOpenPullbackEquivOfTopologicalKrullDimLt_def, rationalOpenPullbackEquiv_apply]

end NoetherianExact

section OpenFlatBaseChange

variable {X' Y' : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian X']
  [IsLocallyNoetherian Y'] [Scheme.Over X' (Spec (.of κ))] [Scheme.Over Y' (Spec (.of κ))]
  [LocallyOfFiniteType (X' ↘ Spec (.of κ))] [LocallyOfFiniteType (Y' ↘ Spec (.of κ))]

/-- **Open–flat base change on `CH_*`:** for a Cartesian square `IsPullback j' f' f j` with open
immersions `j, j'` and flat morphisms `f, f'` of pure relative dimension `d`,
`j'^* (f^* α) = f'^* (j^* α)` in `CH_{m + d}(X')`. -/
theorem openPullbackLinear_flatPullback_of_isPullback (d : ℕ) {j' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (j : Y' ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))]
    [Scheme.Hom.IsOver j (Spec (.of κ))] [Scheme.Hom.IsOver f' (Spec (.of κ))]
    [Scheme.Hom.IsOver j' (Spec (.of κ))] [IsOpenImmersion j] [IsOpenImmersion j']
    [Flat f] [Flat f'] [PureRelativeDimension d f] [PureRelativeDimension d f']
    (H : IsPullback j' f' f j) {m : ℤ} (α : ChowGroup Y m) :
    openPullbackLinear κ j' (m + d) (flatPullback κ d f α) =
      flatPullback κ d f' (openPullbackLinear κ j m α) := by
  obtain ⟨α₀, rfl⟩ := cycleClass_surjective α
  simp only [openPullbackLinear_apply, flatPullback_cycleClass, ChowGroup.openPullback_cycleClass]
  congr 1
  apply Subtype.ext
  rw [coe_cyclesOpenPullback, coe_cyclesFlatPullback, coe_cyclesFlatPullback,
    coe_cyclesOpenPullback, ← AlgebraicCycle.flatPullback_eq_openPullback j',
    ← AlgebraicCycle.flatPullback_eq_openPullback j,
    ← AlgebraicCycle.flatPullback_comp_apply j' f α₀.1,
    ← AlgebraicCycle.flatPullback_comp_apply f' j α₀.1, H.w]

/-- Linear-map composition form of `openPullbackLinear_flatPullback_of_isPullback`. -/
theorem openPullbackLinear_comp_flatPullback_of_isPullback (d : ℕ) {j' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (j : Y' ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))]
    [Scheme.Hom.IsOver j (Spec (.of κ))] [Scheme.Hom.IsOver f' (Spec (.of κ))]
    [Scheme.Hom.IsOver j' (Spec (.of κ))] [IsOpenImmersion j] [IsOpenImmersion j']
    [Flat f] [Flat f'] [PureRelativeDimension d f] [PureRelativeDimension d f']
    (H : IsPullback j' f' f j) {m : ℤ} :
    (openPullbackLinear κ j' (m + d)).comp (flatPullback κ d f (m := m)) =
      (flatPullback κ d f' (m := m)).comp (openPullbackLinear κ j m) :=
  LinearMap.ext fun α ↦ openPullbackLinear_flatPullback_of_isPullback κ d f j H α

/-- **Open–flat base change on `CH_*(-)_ℚ`:** for a Cartesian square `IsPullback j' f' f j` with
open immersions `j, j'` and flat morphisms `f, f'` of pure relative dimension `d`,
`j'^*_ℚ (f^*_ℚ α) = f'^*_ℚ (j^*_ℚ α)`. -/
theorem rationalOpenPullback_rationalFlatPullback_of_isPullback (d : ℕ) {j' : X' ⟶ X}
    {f' : X' ⟶ Y'} (f : X ⟶ Y) (j : Y' ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of κ))]
    [Scheme.Hom.IsOver j (Spec (.of κ))] [Scheme.Hom.IsOver f' (Spec (.of κ))]
    [Scheme.Hom.IsOver j' (Spec (.of κ))] [IsOpenImmersion j] [IsOpenImmersion j']
    [Flat f] [Flat f'] [PureRelativeDimension d f] [PureRelativeDimension d f']
    (H : IsPullback j' f' f j) {m : ℤ} (α : rationalChowGroup Y m) :
    rationalOpenPullback κ j' (m + d) (rationalFlatPullback κ d f α) =
      rationalFlatPullback κ d f' (rationalOpenPullback κ j m α) := by
  have hcomp :
      (rationalOpenPullback κ j' (m + d)).comp (rationalFlatPullback κ d f (m := m)) =
        (rationalFlatPullback κ d f' (m := m)).comp (rationalOpenPullback κ j m) := by
    refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul q β =>
      have hq : q ⊗ₜ[ℤ] β = q • (1 ⊗ₜ[ℤ] β) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq, map_smul, map_smul]; congr 1
      change rationalOpenPullback κ j' (m + d)
          (rationalFlatPullback κ d f (rationalCycleClass Y m (1 ⊗ₜ[ℤ] β))) =
        rationalFlatPullback κ d f'
          (rationalOpenPullback κ j m (rationalCycleClass Y m (1 ⊗ₜ[ℤ] β)))
      rw [rationalCycleClass_tmul, rationalFlatPullback_tmul, rationalOpenPullback_one_tmul,
        rationalOpenPullback_one_tmul, rationalFlatPullback_tmul]
      congr 1
      simpa only [openPullbackLinear_apply] using
        openPullbackLinear_flatPullback_of_isPullback κ d f j H (cycleClass β)
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact LinearMap.congr_fun hcomp α

end OpenFlatBaseChange

end LinearLocalization

/-! ### 2. Zariski affine bundles -/

section AffineBundle

/-- A morphism of schemes `π : E ⟶ X` is a **Zariski-locally trivial affine `r`-bundle** if every
point `x : X` has an open neighborhood `U : X.Opens` over which `π ⁻¹ᵁ U` is `U`-isomorphic to
relative affine `r`-space `𝔸(ULift.{u} (Fin r); U)`. -/
class IsZariskiAffineBundle (r : ℕ) {E X : Scheme.{u}} (π : E ⟶ X) : Prop where
  exists_iso_affineSpace : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ e : (π ⁻¹ᵁ U : Scheme.{u}) ≅ 𝔸(ULift.{u} (Fin r); (U : Scheme.{u})),
      e.hom ≫ (𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) ↘ (U : Scheme.{u})) = π ∣_ U

/-- Characterization of `IsZariskiAffineBundle r π`. -/
theorem isZariskiAffineBundle_iff (r : ℕ) {E X : Scheme.{u}} (π : E ⟶ X) :
    IsZariskiAffineBundle r π ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ e : (π ⁻¹ᵁ U : Scheme.{u}) ≅ 𝔸(ULift.{u} (Fin r); (U : Scheme.{u})),
        e.hom ≫ (𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) ↘ (U : Scheme.{u})) = π ∣_ U :=
  ⟨fun h ↦ h.exists_iso_affineSpace, fun h ↦ ⟨h⟩⟩

/-- Isomorphism invariance of `IsZariskiAffineBundle` in the total space. -/
theorem IsZariskiAffineBundle.of_iso {r : ℕ} {E E' X : Scheme.{u}} (π : E ⟶ X) (π' : E' ⟶ X)
    (e : E' ≅ E) (he : e.hom ≫ π = π') [h : IsZariskiAffineBundle r π] :
    IsZariskiAffineBundle r π' := ⟨fun x ↦ by
  obtain ⟨U, hxU, eU, heU⟩ := h.exists_iso_affineSpace x
  have hL : IsPullback ((π' ⁻¹ᵁ U).ι ≫ e.hom) (π' ∣_ U) π U.ι :=
    (isPullback_morphismRestrict π' U).flip.of_iso
      (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [he]) (by simp)
  have hR : IsPullback (π ⁻¹ᵁ U).ι (π ∣_ U) π U.ι :=
    (isPullback_morphismRestrict π U).flip
  let ePre : (π' ⁻¹ᵁ U : Scheme.{u}) ≅ (π ⁻¹ᵁ U : Scheme.{u}) :=
    hL.isoIsPullback _ _ hR
  refine ⟨U, hxU, ePre.trans eU, ?_⟩
  rw [Iso.trans_hom, Category.assoc, heU]
  exact hL.isoIsPullback_hom_snd _ _ hR⟩

/-- Pullback stability of `IsZariskiAffineBundle`: the base change of a Zariski affine `r`-bundle
along any morphism `p : Y ⟶ X` is a Zariski affine `r`-bundle. -/
theorem IsZariskiAffineBundle.of_isPullback {r : ℕ} {E E' X Y : Scheme.{u}}
    {p' : E' ⟶ E} {π' : E' ⟶ Y} {π : E ⟶ X} {p : Y ⟶ X}
    (H : IsPullback p' π' π p) [h : IsZariskiAffineBundle r π] :
    IsZariskiAffineBundle r π' := ⟨fun y ↦ by
  obtain ⟨U, hyU, eU, heU⟩ := h.exists_iso_affineSpace (p y)
  let V : Y.Opens := p ⁻¹ᵁ U
  have hyV : y ∈ V := hyU
  have hP : IsPullback ((π' ⁻¹ᵁ V).ι ≫ p') (π' ∣_ V) π (V.ι ≫ p) :=
    (isPullback_morphismRestrict π' V).flip.paste_horiz H
  have hR : IsPullback (π ⁻¹ᵁ U).ι (π ∣_ U) π U.ι :=
    (isPullback_morphismRestrict π U).flip
  have h_comm : ((π' ⁻¹ᵁ V).ι ≫ p') ≫ π = ((π' ∣_ V) ≫ (p ∣_ U)) ≫ U.ι := by
    rw [Category.assoc, H.w, ← Category.assoc, ← morphismRestrict_ι, Category.assoc,
      ← morphismRestrict_ι, Category.assoc]
  let q : (π' ⁻¹ᵁ V : Scheme.{u}) ⟶ (π ⁻¹ᵁ U : Scheme.{u}) :=
    hR.lift ((π' ⁻¹ᵁ V).ι ≫ p') ((π' ∣_ V) ≫ (p ∣_ U)) h_comm
  have hq : IsPullback q (π' ∣_ V) (π ∣_ U) (p ∣_ U) := by
    refine IsPullback.of_right ?_ (hR.lift_snd _ _ h_comm) hR
    simpa [q, hR.lift_fst _ _ h_comm, morphismRestrict_ι] using hP
  have hqA : IsPullback (q ≫ eU.hom) (π' ∣_ V)
      (𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) ↘ (U : Scheme.{u})) (p ∣_ U) :=
    hq.of_iso (Iso.refl _) eU (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [heU]) (by simp)
  have hA : IsPullback (AffineSpace.map (ULift.{u} (Fin r)) (p ∣_ U))
      (𝔸(ULift.{u} (Fin r); (V : Scheme.{u})) ↘ (V : Scheme.{u}))
      (𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) ↘ (U : Scheme.{u})) (p ∣_ U) :=
    AffineSpace.isPullback_map (n := ULift.{u} (Fin r)) (p ∣_ U)
  let eV : (π' ⁻¹ᵁ V : Scheme.{u}) ≅ 𝔸(ULift.{u} (Fin r); (V : Scheme.{u})) :=
    hqA.isoIsPullback _ _ hA
  refine ⟨V, hyV, eV, ?_⟩
  exact hqA.isoIsPullback_hom_snd _ _ hA⟩

/-- Every Zariski affine `r`-bundle is smooth of relative dimension `r`. -/
theorem IsZariskiAffineBundle.smoothOfRelativeDimension {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [h : IsZariskiAffineBundle r π] : SmoothOfRelativeDimension r π := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{u} r)
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨U, hxU, e, he⟩ := h.exists_iso_affineSpace x
  refine ⟨U, hxU, ?_⟩
  have : IsOpenImmersion e.hom := inferInstance
  rw [← he]
  convert smoothOfRelativeDimension_comp (f := e.hom) (n := 0) (m := r)
    (𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) ↘ (U : Scheme.{u}))
  exact (zero_add r).symm

/-- Every Zariski affine `r`-bundle is smooth. -/
theorem IsZariskiAffineBundle.smooth {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [IsZariskiAffineBundle r π] : Smooth π :=
  have := IsZariskiAffineBundle.smoothOfRelativeDimension (r := r) π
  SmoothOfRelativeDimension.smooth r π

/-- Every Zariski affine `r`-bundle is flat. -/
theorem IsZariskiAffineBundle.flat {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [IsZariskiAffineBundle r π] : Flat π :=
  have := IsZariskiAffineBundle.smooth (r := r) π
  inferInstance

/-- Every Zariski affine `r`-bundle has pure relative dimension `r`. -/
theorem IsZariskiAffineBundle.pureRelativeDimension {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [IsZariskiAffineBundle r π] : PureRelativeDimension r π :=
  (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension π).mp
    (IsZariskiAffineBundle.smoothOfRelativeDimension (r := r) π) |>.2

/-- Every Zariski affine `r`-bundle is locally of finite type. -/
theorem IsZariskiAffineBundle.locallyOfFiniteType {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [IsZariskiAffineBundle r π] : LocallyOfFiniteType π :=
  have := IsZariskiAffineBundle.smooth (r := r) π
  inferInstance

/-- Every Zariski affine `r`-bundle is an affine morphism. -/
theorem IsZariskiAffineBundle.isAffineHom {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [h : IsZariskiAffineBundle r π] : IsAffineHom π := by
  refine isAffineHom_of_forall_exists_isAffineOpen π fun x ↦ ?_
  obtain ⟨U, hxU, e, he⟩ := h.exists_iso_affineSpace x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have hWU' : W ≤ U := hWU
  refine ⟨W, hxW, hW, ?_⟩
  have : IsAffine (W : Scheme.{u}) := hW
  have hAffU : IsAffineHom (π ∣_ U) := by rw [← he]; infer_instance
  have hR : IsPullback (π ⁻¹ᵁ U).ι (π ∣_ U) π U.ι :=
    (isPullback_morphismRestrict π U).flip
  have hW_comm : (π ⁻¹ᵁ W).ι ≫ π = ((π ∣_ W) ≫ X.homOfLE hWU') ≫ U.ι := by
    rw [Category.assoc, Scheme.homOfLE_ι, ← morphismRestrict_ι]
  let q : (π ⁻¹ᵁ W : Scheme.{u}) ⟶ (π ⁻¹ᵁ U : Scheme.{u}) :=
    hR.lift (π ⁻¹ᵁ W).ι ((π ∣_ W) ≫ X.homOfLE hWU') hW_comm
  have hq : IsPullback q (π ∣_ W) (π ∣_ U) (X.homOfLE hWU') := by
    refine IsPullback.of_right ?_ (hR.lift_snd _ _ hW_comm) hR
    simpa [q, hR.lift_fst _ _ hW_comm] using (isPullback_morphismRestrict π W).flip
  have : IsAffine (π ⁻¹ᵁ W : Scheme.{u}) :=
    IsAffine.of_isPullback (g := π ∣_ U) (f := X.homOfLE hWU') hq.flip
  exact this

/-- The total space of a Zariski affine `r`-bundle over a Noetherian base scheme is Noetherian. -/
theorem IsZariskiAffineBundle.isNoetherian {r : ℕ} {E X : Scheme.{u}} (π : E ⟶ X)
    [IsZariskiAffineBundle r π] [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian E :=
  have := IsZariskiAffineBundle.locallyOfFiniteType (r := r) π
  have := IsZariskiAffineBundle.isAffineHom (r := r) π
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType π

/-- The projection `𝔸(ULift.{u} (Fin r); X) ↘ X` is a Zariski affine `r`-bundle. -/
instance isZariskiAffineBundle_affineSpace (r : ℕ) (X : Scheme.{u}) :
    IsZariskiAffineBundle r (𝔸(ULift.{u} (Fin r); X) ↘ X) := ⟨fun _ ↦
  ⟨⊤, trivial, AffineSpace.preimageIso (ULift.{u} (Fin r)) (⊤ : X.Opens),
    AffineSpace.preimageIso_hom_over (ULift.{u} (Fin r)) (⊤ : X.Opens)⟩⟩

/-- For any finite index type `n` with `Nat.card n = r`, `𝔸(n; X) ↘ X` is a Zariski affine
`r`-bundle. -/
theorem isZariskiAffineBundle_affineSpace_of_card_eq (n : Type u) [Finite n] {r : ℕ}
    (hn : Nat.card n = r) (X : Scheme.{u}) :
    IsZariskiAffineBundle r (𝔸(n; X) ↘ X) :=
  let eIdx : n ≃ ULift.{u} (Fin r) := (Finite.equivFinOfCardEq hn).trans Equiv.ulift.symm
  let φ : 𝔸(n; X) ≅ 𝔸(ULift.{u} (Fin r); X) := AffineSpace.reindexIso eIdx X
  IsZariskiAffineBundle.of_iso (𝔸(ULift.{u} (Fin r); X) ↘ X) (𝔸(n; X) ↘ X) φ
    (AffineSpace.reindexIso_hom_over eIdx X)

/-- The total space projection of any rank-`r` finite locally free sheaf `E` on `X` is a
Zariski-locally trivial affine `r`-bundle. -/
theorem isZariskiAffineBundle_totalSpaceScheme (r : ℕ) (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    IsZariskiAffineBundle r ((totalSpaceScheme X).obj E.obj).hom := ⟨fun x ↦ by
  obtain ⟨U, hxU, σ, hπ, hfin⟩ := E.obj.exists_generatingSections x
  have hIsoOver : SheafOfModules.over E.obj.obj U ≅ SheafOfModules.free σ.I :=
    (asIso σ.π).symm
  have hIsoRestrict : E.obj.obj.restrict U.ι ≅ SheafOfModules.free σ.I :=
    Scheme.Modules.restrictIsoFreeOfOverIsoFree E.obj.obj U hIsoOver
  have hIsoPull : (FiniteLocallyFreeSheaf.pullback U.ι).obj E.obj ≅
      FiniteLocallyFreeSheaf.free (U : Scheme.{u}) σ.I :=
    InducedCategory.isoMk <|
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι E.obj) ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app E.obj.obj).trans
          hIsoRestrict ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (U : Scheme.{u}) σ.I).symm
  have hcard : Nat.card σ.I = r := by
    rw [← E.obj.rank_apply_eq_natCard hxU σ, E.rank_apply]
  have hEquiv : Nonempty (σ.I ≃ ULift.{u} (Fin r)) := by
    let _ : Fintype σ.I := Fintype.ofFinite σ.I
    have hc : Fintype.card σ.I = Fintype.card (ULift.{u} (Fin r)) := by
      simpa [Nat.card_eq_fintype_card] using hcard
    exact ⟨Fintype.equivOfCardEq hc⟩
  obtain ⟨eqv⟩ := hEquiv
  have hL : IsPullback (totalSpacePullbackFst U.ι E.obj).left
      ((totalSpaceScheme (U : Scheme.{u})).obj
        ((FiniteLocallyFreeSheaf.pullback U.ι).obj E.obj)).hom
      ((totalSpaceScheme X).obj E.obj).hom U.ι :=
    isPullback_totalSpacePullbackFst U.ι E.obj
  have hR : IsPullback (((totalSpaceScheme X).obj E.obj).hom ⁻¹ᵁ U).ι
      (((totalSpaceScheme X).obj E.obj).hom ∣_ U)
      ((totalSpaceScheme X).obj E.obj).hom U.ι :=
    (isPullback_morphismRestrict ((totalSpaceScheme X).obj E.obj).hom U).flip
  let ePre : ((((totalSpaceScheme X).obj E.obj).hom ⁻¹ᵁ U : Scheme.{u})) ≅
      ((totalSpaceScheme (U : Scheme.{u})).obj
        ((FiniteLocallyFreeSheaf.pullback U.ι).obj E.obj)).left :=
    hR.isoIsPullback _ _ hL
  let mPull := (totalSpaceScheme (U : Scheme.{u})).mapIso hIsoPull
  let ePull : ((totalSpaceScheme (U : Scheme.{u})).obj
        ((FiniteLocallyFreeSheaf.pullback U.ι).obj E.obj)).left ≅
      ((totalSpaceScheme (U : Scheme.{u})).obj
        (FiniteLocallyFreeSheaf.free (U : Scheme.{u}) σ.I)).left :=
    ⟨mPull.hom.left, mPull.inv.left,
      congrArg (fun φ ↦ φ.left) mPull.hom_inv_id,
      congrArg (fun φ ↦ φ.left) mPull.inv_hom_id⟩
  let mFree := totalSpaceFreeIso (U : Scheme.{u}) σ.I
  let eFree : ((totalSpaceScheme (U : Scheme.{u})).obj
        (FiniteLocallyFreeSheaf.free (U : Scheme.{u}) σ.I)).left ≅
      𝔸(σ.I; (U : Scheme.{u})) :=
    ⟨mFree.hom.left, mFree.inv.left,
      congrArg (fun φ ↦ φ.left) mFree.hom_inv_id,
      congrArg (fun φ ↦ φ.left) mFree.inv_hom_id⟩
  let eReidx : 𝔸(σ.I; (U : Scheme.{u})) ≅ 𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) :=
    AffineSpace.reindexIso eqv (U : Scheme.{u})
  refine ⟨U, hxU, ePre.trans (ePull.trans (eFree.trans eReidx)), ?_⟩
  have h1 : eReidx.hom ≫ (𝔸(ULift.{u} (Fin r); (U : Scheme.{u})) ↘ (U : Scheme.{u})) =
      𝔸(σ.I; (U : Scheme.{u})) ↘ (U : Scheme.{u}) := by
    change (AffineSpace.reindexIso eqv (U : Scheme.{u})).hom ≫ _ = _
    rw [AffineSpace.reindexIso_hom, AffineSpace.reindex_over]
  have h2 : eFree.hom ≫ (𝔸(σ.I; (U : Scheme.{u})) ↘ (U : Scheme.{u})) =
      ((totalSpaceScheme (U : Scheme.{u})).obj
        (FiniteLocallyFreeSheaf.free (U : Scheme.{u}) σ.I)).hom :=
    mFree.hom.w
  have h3 : ePull.hom ≫ ((totalSpaceScheme (U : Scheme.{u})).obj
        (FiniteLocallyFreeSheaf.free (U : Scheme.{u}) σ.I)).hom =
      ((totalSpaceScheme (U : Scheme.{u})).obj
        ((FiniteLocallyFreeSheaf.pullback U.ι).obj E.obj)).hom :=
    mPull.hom.w
  have h4 : ePre.hom ≫ ((totalSpaceScheme (U : Scheme.{u})).obj
        ((FiniteLocallyFreeSheaf.pullback U.ι).obj E.obj)).hom =
      (((totalSpaceScheme X).obj E.obj).hom ∣_ U) :=
    hR.isoIsPullback_hom_snd _ _ hL
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc,
    h1, h2, h3]
  exact h4⟩

/-- For any finite index type `n` with `Nat.card n = r`, `𝔸(n; S) ↘ S` has pure relative
dimension `r`. -/
theorem pureRelativeDimension_affineSpace (n : Type u) [Finite n] {r : ℕ}
    (hn : Nat.card n = r) (S : Scheme.{u}) : PureRelativeDimension r (𝔸(n; S) ↘ S) :=
  have := AffineSpace.smoothOfRelativeDimension_of_card_eq S hn
  (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp
    ‹_› |>.2

/-- For any `r : ℕ`, `𝔸(ULift.{u} (Fin r); S) ↘ S` has pure relative dimension `r`. -/
theorem pureRelativeDimension_affineSpace_fin (r : ℕ) (S : Scheme.{u}) :
    PureRelativeDimension r (𝔸(ULift.{u} (Fin r); S) ↘ S) :=
  pureRelativeDimension_affineSpace (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) S

end AffineBundle

/-! ### 3. Non-degenerate witnesses on `ℙ¹_κ` and affine line bundles -/

section Witnesses

/-- **Non-degenerate localization and excision witness on `ℙ¹_κ`:**
Along the closed point at infinity `i_∞ : Spec κ ↪ ℙ¹_κ` and its open complement
`j₀ : Spec κ[X] ↪ ℙ¹_κ`:
1. `CH_1(ℙ¹_κ) ≃ₗ[ℤ] CH_1(Spec κ[X])` via `j₀^*` (sending `[ℙ¹_κ]` to `[Spec κ[X]] ≠ 0`), and
   similarly `CH_1(ℙ¹_κ)_ℚ ≃ₗ[ℚ] CH_1(Spec κ[X])_ℚ`.
2. `(CH_0(ℙ¹_κ) ⧸ range(i_{∞,*})) ≃ₗ[ℤ] CH_0(Spec κ[X])`.
3. `𝔸¹_{ℙ¹_κ} ↘ ℙ¹_κ` is a Zariski affine `1`-bundle over a `1`-dimensional projective curve. -/
theorem openPullbackLinear_projectiveLine_witness (κ : Type u) [Field κ] :
    let i := projectiveLine.infinitySection κ
    let j := projectiveLine.polynomialChartι κ 0
    have : IsLocallyNoetherian (Spec (.of κ[X])) := inferInstance
    let pSpec : Spec (.of κ[X]) ⟶ Spec (.of κ) :=
      Spec.map (CommRingCat.ofHom (algebraMap κ κ[X]))
    let _ : Scheme.Over (Spec (.of κ[X])) (Spec (.of κ)) := ⟨pSpec⟩
    have : Scheme.Hom.IsOver i (Spec (.of κ)) :=
      ⟨(projectiveLine.infinitySection_over κ).trans (specOverSpec_self_eq_id κ).symm⟩
    have : Scheme.Hom.IsOver j (Spec (.of κ)) :=
      ⟨by change j ≫ (projectiveLine κ ↘ Spec (.of κ)) = pSpec
          exact projectiveLine.polynomialChartι_over κ 0⟩
    have : LocallyOfFiniteType (Spec (.of κ[X]) ↘ Spec (.of κ)) := by
      change LocallyOfFiniteType pSpec
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : AlgebraicGeometry.IsNoetherian (projectiveLine κ) :=
      isNoetherian_of_finiteType (projectiveLine κ ↘ Spec (.of κ))
    have hij : IsCompl (Set.range i) (Set.range j) := by
      rw [projectiveLine.range_infinitySection κ]; exact isCompl_compl.symm
    have hdim0 : topologicalKrullDim (Spec (.of κ)) < (1 : ℕ) := by
      change topologicalKrullDim (PrimeSpectrum κ) < (1 : ℕ)
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
      exact WithBot.coe_lt_coe.mpr (by decide)
    have hdim1 : topologicalKrullDim (projectiveLine κ) = (1 : ℕ) := by
      simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := κ) (X := projectiveLine κ)
    let hP1 : ∀ x : projectiveLine κ, coheight x = 0 →
        x ∈ pointsOfDimension (projectiveLine κ) (1 : ℕ) := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx)]
      exact (mem_pointsOfDimension_iff_eq_genericPoint κ hdim1).mpr rfl
    let hA1 : ∀ x : Spec (.of κ[X]), coheight x = 0 →
        x ∈ pointsOfDimension (Spec (.of κ[X])) (1 : ℕ) := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx)]
      exact (mem_pointsOfDimension_iff_eq_genericPoint κ
        (topologicalKrullDim_spec_polynomial κ)).mpr rfl
    Nonempty (ChowGroup (projectiveLine κ) 1 ≃ₗ[ℤ] ChowGroup (Spec (.of κ[X])) 1) ∧
      Nonempty (rationalChowGroup (projectiveLine κ) 1 ≃ₗ[ℚ]
        rationalChowGroup (Spec (.of κ[X])) 1) ∧
      Nonempty ((ChowGroup (projectiveLine κ) 0 ⧸ LinearMap.range (pushforwardLinear i 0)) ≃ₗ[ℤ]
        ChowGroup (Spec (.of κ[X])) 0) ∧
      (openPullbackLinearEquivOfTopologicalKrullDimLt κ i j hij hdim0
          (fundamentalClass (projectiveLine κ) hP1) =
        fundamentalClass (Spec (.of κ[X])) hA1 ∧
        openPullbackLinearEquivOfTopologicalKrullDimLt κ i j hij hdim0
            (fundamentalClass (projectiveLine κ) hP1) ≠ 0) ∧
      IsZariskiAffineBundle 1 (𝔸(ULift.{u} (Fin 1); projectiveLine κ) ↘ projectiveLine κ) := by
  intro i j _ pSpec _ _ _ _ _ hij hdim0 hdim1 hP1 hA1
  let e1 := openPullbackLinearEquivOfTopologicalKrullDimLt κ i j hij hdim0
  let e1Q := rationalOpenPullbackEquivOfTopologicalKrullDimLt κ i j hij hdim0
  let q0 := quotientRangePushforwardLinearEquiv κ i j hij 0
  have hgen_img : j (genericPoint (Spec (.of κ[X]))) = genericPoint (projectiveLine κ) :=
    TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (by
      rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion j, Order.coheight_eq_zero]
      exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)
  have heq : e1 (fundamentalClass (projectiveLine κ) hP1) =
      fundamentalClass (Spec (.of κ[X])) hA1 := by
    rw [openPullbackLinearEquivOfTopologicalKrullDimLt_apply, openPullbackLinear_apply,
      fundamentalClass_eq_primeCycle_of_isIntegral, fundamentalClass_eq_primeCycle_of_isIntegral,
      ChowGroup.openPullback_cycleClass]
    congr 1; apply Subtype.ext; ext u
    rw [cyclesOpenPullback_apply]
    by_cases hu : u = genericPoint (Spec (.of κ[X]))
    · subst hu
      rw [hgen_img, AlgebraicCycle.primeCycle_apply_self, AlgebraicCycle.primeCycle_apply_self]
    · have hne : j u ≠ genericPoint (projectiveLine κ) := fun h ↦
        hu (j.isOpenEmbedding.injective (h.trans hgen_img.symm))
      rw [AlgebraicCycle.primeCycle_apply_of_ne hne, AlgebraicCycle.primeCycle_apply_of_ne hu]
  have hne : e1 (fundamentalClass (projectiveLine κ) hP1) ≠ 0 := fun h0 ↦ by
    have htop := chowGroupTopEquivInt_fundamentalClass_of_isIntegral κ
      (topologicalKrullDim_spec_polynomial κ) hA1
    rw [← heq, h0, map_zero] at htop
    exact zero_ne_one htop
  exact ⟨⟨e1⟩, ⟨e1Q⟩, ⟨q0⟩, ⟨heq, hne⟩, isZariskiAffineBundle_affineSpace 1 (projectiveLine κ)⟩

end Witnesses

end AlgebraicGeometry.Chow

end
