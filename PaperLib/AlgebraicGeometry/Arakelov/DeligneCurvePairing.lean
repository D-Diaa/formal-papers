/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BundleDetIso
public import PaperLib.AlgebraicGeometry.Moduli.DeterminantLine
public import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.Cohomology
public import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.Witnesses
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

import PaperLib.AlgebraicGeometry.RiemannRoch.CurveDeterminant

/-!
# Knudsen–Mumford Cohomological Determinants, Curve Riemann–Roch, and Deligne's Pairing

For a flat proper family of curves $\pi \colon X \to S$ and a locally free $\mathcal{O}_X$-module
$\mathcal{E}$ of constant rank $r$, Knudsen and Mumford construct the invertible determinant-of-
cohomology line bundle $\det R\pi_*(\mathcal{E})$ on $S$, commuting with base change and turning
short exact sequences of vector bundles into tensor-product isomorphisms, while Deligne extracts a
symmetric bi-multiplicative pairing $\langle \mathcal{L}, \mathcal{M} \rangle_{X/S}$ of invertible
sheaves from the second difference of $\det R\pi_*$.

This module develops four interconnected pillars of this theory under standard Lean axioms:

1. **Knudsen–Mumford cohomological determinant line on curves**:
   Defines `curveCohomologyDet K E` $= \bigl(\bigwedge^{h^0}_K H^0(C, E)\bigr) \otimes_K
   \bigl(\bigwedge^{h^1}_K H^1(C, E)\bigr)^*$ and `curveCohomologyEuler K E` $= h^0 - h^1 \in
   \mathbb{Z}$. On any regular proper curve $C$ over $K$, constructs an explicit $K$-linear
   trivialization `curveCohomologyDetLinearEquiv` to $K$ and proves $\dim_K \det H^\bullet(C, E) =
   1$, invertibility (`Module.Invertible`), nontriviality, isomorphism functoriality, and scalar-
   extension compatibility.
2. **Atiyah–Weil–Knudsen–Mumford determinant Riemann–Roch, twists, and scheme bridges**:
   Proves unconditionally on any regular proper curve $C$ over an exact constant field $K$ that
   $\chi(C, E) = \deg_{\mathrm{Euler}}(\det E) + r(1 - g(C))$, establishes free, rank-one, and
   twisted difference laws $\chi(C, E \otimes \mathcal{L}) - \chi(C, E) = r \deg_{\mathrm{Euler}}
   (\mathcal{L})$ and $\deg_{\mathrm{Euler}}(\det(E \otimes \mathcal{L})) = \deg_{\mathrm{Euler}}
   (\det E) + r \deg_{\mathrm{Euler}}(\mathcal{L})$, and exposes scheme-level determinant pullback
   (`schemePullbackDetIso`) and short-exact multiplicativity (`schemeShortExactDetIso`) bridges.
3. **Deligne four-term pairing and quadratic-character criterion**:
   Defines `delignePairingOfDet` and `deligneAdditivePairing`, proves symmetry, unit normalization,
   homomorphism-shift invariance, identical vanishing on a single curve fiber over $\mathrm{Spec}
   (K)$, and equivalence between cubical third-difference vanishing (`IsQuadraticDetMap`) and
   bi-multiplicativity (with inversion, tensor-power bilinearity, and the quadratic formula for
   $\delta(L^n)$).
4. **Relative curve intersection model, $\mathbb{P}^1_K$ witnesses, and sharpness counterexamples**:
   Instantiates `IsQuadraticDetMap` on $\chi_{\mathrm{rel}}(d, b) = d b + b(1 - g)$ on
   $\mathbb{Z} \times \mathbb{Z}$, recovering the exact intersection form $d_1 b_2 + b_1 d_2$ while
   refuting `IsQuadraticDetMap` on cubic Chern functionals, evaluates all invariants on
   $\mathbb{P}^1_K$, and exhibits properness and smoothness sharpness via $\mathbb{A}^1_K$ and
   $\mathrm{Spec}\,K[t^2, t^3]$.

## Main declarations

- `curveCohomologyDet`, `curveCohomologyEuler`, `curveCohomologyDetCongrEquiv`,
  `curveCohomologyDetLinearEquiv`, `invertible_curveCohomologyDet`, `finrank_curveCohomologyDet`,
  `nontrivial_curveCohomologyDet`, `curveCohomologyDetBaseChangeEquiv`
  (in `AlgebraicGeometry.Arakelov`).
- `curveCohomologyEuler_eq_eulerDegree_determinant_add`, `curveCohomologyEuler_free`,
  `curveCohomologyEuler_twist_sub`, `eulerDegree_determinant_twist`, `schemePullbackDetIso`,
  `lineBundleClass_pullback_determinant`, `schemeShortExactDetIso`,
  `lineBundleClass_determinant_shortExact`, `curveCohomologyEuler_shortExact`.
- `delignePairingOfDet`, `deligneAdditivePairing`, `lineBundleClassEuler`,
  `deligneAdditivePairing_lineBundleClassEuler_eq_zero`, `IsQuadraticDetMap`,
  `isQuadraticDetMap_iff_bimultiplicative`, `delignePairingMonoidHom`,
  `delignePairingOfDet_zpow_zpow`, `IsQuadraticDetMap.det_zpow_eq`.
- `relativeCurveDetEuler`, `relativeCurveDetMult`, `isQuadraticDetMap_relativeCurveDetMult`,
  `deligneAdditivePairing_relativeCurveDetEuler`, `not_isQuadraticDetMap_cubic`,
  `projectiveLineTwistingBundle`, `curveCohomologyEuler_projectiveLine_free`,
  `curveCohomologyEuler_projectiveLine_free_twist`,
  `curveCohomologyEuler_affineLine_free_one_eq_zero`,
  `cuspidalCurve_not_smooth_and_not_integrallyClosed`.
-/

@[expose] public section

open CategoryTheory Limits Order
open scoped TensorProduct
open Module (finrank)

namespace AlgebraicGeometry.Arakelov

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u v

/-! ### Section 1: Knudsen–Mumford Cohomological Determinant Line on a Curve -/

section CurveCohomologyDeterminant
/-- The **Knudsen–Mumford cohomological determinant module** $\det_K H^\bullet(C, E) :=
\bigl(\bigwedge^{h^0}_K H^0(C, E)\bigr) \otimes_K \bigl(\bigwedge^{h^1}_K H^1(C, E)\bigr)^*$ of a
constant-rank $r$ vector bundle $E$ on a scheme $C$ over $\mathrm{Spec}(K)$, where $h^i = \dim_K
H^i(C, E)$. -/
def curveCohomologyDet (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) : Type u :=
  Module.knudsenMumfordDet K (finrank K (Cohomology E.obj.obj 0))
    (finrank K (Cohomology E.obj.obj 1)) (Cohomology E.obj.obj 0) (Cohomology E.obj.obj 1)
/-- Definitional equation for `curveCohomologyDet` in terms of `Module.knudsenMumfordDet`. -/
lemma curveCohomologyDet_def (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
    {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    curveCohomologyDet K E = Module.knudsenMumfordDet K (finrank K (Cohomology E.obj.obj 0))
      (finrank K (Cohomology E.obj.obj 1)) (Cohomology E.obj.obj 0) (Cohomology E.obj.obj 1) := rfl

noncomputable instance instAddCommGroupCurveCohomologyDet (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    AddCommGroup (curveCohomologyDet K E) :=
  inferInstanceAs <| AddCommGroup <| Module.knudsenMumfordDet K
    (finrank K (Cohomology E.obj.obj 0)) (finrank K (Cohomology E.obj.obj 1))
    (Cohomology E.obj.obj 0) (Cohomology E.obj.obj 1)

noncomputable instance instModuleCurveCohomologyDet (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    Module K (curveCohomologyDet K E) :=
  inferInstanceAs <| Module K <| Module.knudsenMumfordDet K
    (finrank K (Cohomology E.obj.obj 0)) (finrank K (Cohomology E.obj.obj 1))
    (Cohomology E.obj.obj 0) (Cohomology E.obj.obj 1)

/-- The **cohomological Euler-characteristic degree** $\chi(C, E) := \dim_K H^0(C, E) - \dim_K
H^1(C, E) \in \mathbb{Z}$ of a constant-rank $r$ vector bundle $E$ on a scheme $C$ over
$\mathrm{Spec}(K)$. -/
noncomputable def curveCohomologyEuler (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) : ℤ :=
  (finrank K (Cohomology E.obj.obj 0) : ℤ) - (finrank K (Cohomology E.obj.obj 1) : ℤ)
/-- Definitional equation for `curveCohomologyEuler`. -/
lemma curveCohomologyEuler_def (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
    {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    curveCohomologyEuler K E =
      (finrank K (Cohomology E.obj.obj 0) : ℤ) - (finrank K (Cohomology E.obj.obj 1) : ℤ) := rfl

/-- `curveCohomologyEuler K E` agrees with `Scheme.Modules.eulerCharBelow K C E.obj.obj 2`. -/
theorem curveCohomologyEuler_eq_eulerCharBelow (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    curveCohomologyEuler K E = Scheme.Modules.eulerCharBelow K C E.obj.obj 2 := by
  rw [curveCohomologyEuler_def]
  exact FiniteLocallyFreeSheaf.FixedRank.finrank_cohomology_zero_sub_one_eq_eulerCharBelow K E

/-- Isomorphic vector bundles have equal `curveCohomologyEuler`. -/
theorem curveCohomologyEuler_congr (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
    {r₁ r₂ : ℕ} {E : FiniteLocallyFreeSheaf.FixedRank C r₁}
    {F : FiniteLocallyFreeSheaf.FixedRank C r₂} (e : E.obj.obj ≅ F.obj.obj) :
    curveCohomologyEuler K E = curveCohomologyEuler K F := by
  rw [curveCohomologyEuler_eq_eulerCharBelow, curveCohomologyEuler_eq_eulerCharBelow]
  exact Scheme.Modules.eulerCharBelow_congr K e 2

/-- **Isomorphism functoriality of `curveCohomologyDet`**: an isomorphism `e : E.obj.obj ≅
F.obj.obj` of underlying $\mathcal{O}_C$-modules induces a canonical $K$-linear equivalence
`curveCohomologyDet K E ≃ₗ[K] curveCohomologyDet K F`. -/
noncomputable def curveCohomologyDetCongrEquiv (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r₁ r₂ : ℕ} {E : FiniteLocallyFreeSheaf.FixedRank C r₁}
    {F : FiniteLocallyFreeSheaf.FixedRank C r₂} (e : E.obj.obj ≅ F.obj.obj) :
    curveCohomologyDet K E ≃ₗ[K] curveCohomologyDet K F := by
  dsimp only [curveCohomologyDet, instAddCommGroupCurveCohomologyDet, instModuleCurveCohomologyDet]
  let e₀ := Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 0
  let e₁ := Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 1
  exact TensorProduct.congr
    (Eq.ndrec (motive := fun k ↦ (⋀[K]^(finrank K (Cohomology E.obj.obj 0))
      (Cohomology E.obj.obj 0)) ≃ₗ[K] (⋀[K]^k (Cohomology F.obj.obj 0)))
      (e₀.exteriorPower (finrank K (Cohomology E.obj.obj 0))) e₀.finrank_eq)
    (Eq.ndrec (motive := fun k ↦ (⋀[K]^(finrank K (Cohomology F.obj.obj 1))
      (Cohomology F.obj.obj 1)) ≃ₗ[K] (⋀[K]^k (Cohomology E.obj.obj 1)))
      (e₁.symm.exteriorPower (finrank K (Cohomology F.obj.obj 1))) e₁.finrank_eq.symm).dualMap

/-- Scalar extension of `curveCohomologyDet K E` along a `K`-algebra `L` when `H¹(C, E)` is
finite-dimensional over `K`. -/
noncomputable def curveCohomologyDetBaseChangeEquiv (K : Type u) [Field K] (L : Type v)
    [CommRing L] [Algebra K L] {C : Scheme.{u}} [C.Over (Spec (.of K))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) [FiniteDimensional K (Cohomology E.obj.obj 1)] :
    L ⊗[K] curveCohomologyDet K E ≃ₗ[L]
      Module.knudsenMumfordDet L (finrank K (Cohomology E.obj.obj 0))
        (finrank K (Cohomology E.obj.obj 1)) (L ⊗[K] Cohomology E.obj.obj 0)
        (L ⊗[K] Cohomology E.obj.obj 1) := by
  dsimp only [curveCohomologyDet, instAddCommGroupCurveCohomologyDet, instModuleCurveCohomologyDet]
  exact Module.knudsenMumfordDetBaseChangeEquiv L (finrank K (Cohomology E.obj.obj 0))
    (finrank K (Cohomology E.obj.obj 1)) (Cohomology E.obj.obj 0) (Cohomology E.obj.obj 1)

section RegularProperCurveDet
variable (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- On a regular proper curve `C` over `K`, `H⁰(C, E)` is finite-dimensional over `K`. -/
theorem finiteDimensional_curveCohomology_zero {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    FiniteDimensional K (Cohomology E.obj.obj 0) :=
  FiniteLocallyFreeSheaf.FixedRank.finiteDimensional_cohomology K E 0

/-- On a regular proper curve `C` over `K`, `H¹(C, E)` is finite-dimensional over `K`. -/
theorem finiteDimensional_curveCohomology_one {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    FiniteDimensional K (Cohomology E.obj.obj 1) :=
  FiniteLocallyFreeSheaf.FixedRank.finiteDimensional_cohomology K E 1

/-- At the unique prime of `Spec K`, the stalk rank of `Hⁱ(C, E)` equals `dim_K Hⁱ(C, E)`. -/
theorem rankAtStalk_cohomology_eq_finrank {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r)
    (i : ℕ) (p : PrimeSpectrum K) :
    Module.rankAtStalk (R := K) (Cohomology E.obj.obj i) p =
      finrank K (Cohomology E.obj.obj i) := by
  have _ : FiniteDimensional K (Cohomology E.obj.obj i) :=
    FiniteLocallyFreeSheaf.FixedRank.finiteDimensional_cohomology K E i
  rw [Module.rankAtStalk_eq_finrank_of_free]
  rfl

/-- **Invertibility of `curveCohomologyDet` on a regular proper curve**: for any constant-rank
vector bundle `E` on `C`, `curveCohomologyDet K E` is an invertible `K`-module. -/
theorem invertible_curveCohomologyDet {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    Module.Invertible K (curveCohomologyDet K E) := by
  dsimp only [curveCohomologyDet, instAddCommGroupCurveCohomologyDet, instModuleCurveCohomologyDet]
  have _ : FiniteDimensional K (Cohomology E.obj.obj 0) :=
    finiteDimensional_curveCohomology_zero K E
  have _ : FiniteDimensional K (Cohomology E.obj.obj 1) :=
    finiteDimensional_curveCohomology_one K E
  exact Module.invertible_knudsenMumfordDet (rankAtStalk_cohomology_eq_finrank K E 0)
    (rankAtStalk_cohomology_eq_finrank K E 1)
/-- Typeclass instance of `Module.Invertible K (curveCohomologyDet K E)` on a curve. -/
noncomputable instance instInvertibleCurveCohomologyDet {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    Module.Invertible K (curveCohomologyDet K E) :=
  invertible_curveCohomologyDet K E

/-- Explicit `K`-linear isomorphism `curveCohomologyDet K E ≃ₗ[K] K` induced by top exterior-power
bases of the finite-dimensional spaces `H⁰(C, E)` and `H¹(C, E)`. -/
noncomputable def curveCohomologyDetLinearEquiv {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    curveCohomologyDet K E ≃ₗ[K] K := by
  dsimp only [curveCohomologyDet, instAddCommGroupCurveCohomologyDet, instModuleCurveCohomologyDet]
  let : FiniteDimensional K (Cohomology E.obj.obj 0) :=
    finiteDimensional_curveCohomology_zero K E
  let : FiniteDimensional K (Cohomology E.obj.obj 1) :=
    finiteDimensional_curveCohomology_one K E
  let b₀ := Module.finBasis K (Cohomology E.obj.obj 0)
  let b₁ := Module.finBasis K (Cohomology E.obj.obj 1)
  let e₁ : Module.Dual K
      (⋀[K]^(finrank K (Cohomology E.obj.obj 1)) (Cohomology E.obj.obj 1)) ≃ₗ[K] K :=
    b₁.exteriorPowerTopEquiv.symm.dualMap.trans (LinearMap.ringLmapEquivSelf K K K)
  exact (TensorProduct.congr b₀.exteriorPowerTopEquiv e₁).trans (TensorProduct.lid K K)

/-- **One-dimensionality of `curveCohomologyDet`**: on a regular proper curve `C` over `K`, `dim_K
(curveCohomologyDet K E) = 1` for every constant-rank vector bundle `E`. -/
theorem finrank_curveCohomologyDet {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    finrank K (curveCohomologyDet K E) = 1 :=
  (curveCohomologyDetLinearEquiv K E).finrank_eq.trans (Module.finrank_self K)

/-- `curveCohomologyDet K E` is finite-dimensional over `K` on a regular proper curve. -/
instance instFiniteDimensionalCurveCohomologyDet {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    FiniteDimensional K (curveCohomologyDet K E) :=
  Module.Finite.equiv (curveCohomologyDetLinearEquiv K E).symm

/-- `curveCohomologyDet K E` is a nontrivial `K`-vector space on a regular proper curve. -/
theorem nontrivial_curveCohomologyDet {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    Nontrivial (curveCohomologyDet K E) :=
  (curveCohomologyDetLinearEquiv K E).toEquiv.nontrivial
/-- Typeclass instance of `Nontrivial (curveCohomologyDet K E)` on a regular proper curve. -/
instance instNontrivialCurveCohomologyDet {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    Nontrivial (curveCohomologyDet K E) :=
  nontrivial_curveCohomologyDet K E

/-- Over the point base `Spec K`, the ungraded Picard class of `curveCohomologyDet K E` in
`CommRing.Pic K` is trivial (`= 1`), concentrating the geometric invariant in the graded degree
`curveCohomologyEuler K E`. -/
@[scoped simp]
theorem pic_mk_curveCohomologyDet {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    CommRing.Pic.mk K (curveCohomologyDet K E) = 1 :=
  CommRing.Pic.mk_eq_one_iff.mpr ⟨curveCohomologyDetLinearEquiv K E⟩
end RegularProperCurveDet
end CurveCohomologyDeterminant

/-! ### Section 2: Atiyah–Weil Determinant Riemann–Roch, Twists, and Scheme Determinant Bridges -/

section AtiyahWeilDeterminantRiemannRoch
open FiniteLocallyFreeSheaf

variable (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

omit [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] in
private lemma relativeDimensionLE_one_curve : RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
  (relativeDimensionLE_iff_of_field _).mpr
    (by exact_mod_cast (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le)

private lemma finiteDimensional_trivial_cohomology_zero :
    FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) := by
  have htriv : ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj =
      (InvertibleSheaf.trivial C).obj := ObjectProperty.ιOfLE_obj_obj _ _
  exact htriv ▸ Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K
    ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj 0

/-- **Atiyah–Weil–Knudsen–Mumford determinant Riemann–Roch (given `h⁰(𝒪_C) = 1`)**: on a regular
proper curve `C` over `K` with `dim_K H⁰(C, 𝒪_C) = 1`, every constant-rank `r` vector bundle `E`
satisfies `curveCohomologyEuler K E = deg_Euler(det E) + r (1 - g(C))`. -/
theorem curveCohomologyEuler_eq_eulerDegree_determinant_add_of_finrank_trivial {r : ℕ}
    (E : FixedRank C r) (hH0 : finrank K (Cohomology (InvertibleSheaf.trivial C).obj 0) = 1) :
    curveCohomologyEuler K E =
      ((determinant C r).obj E).eulerDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [curveCohomologyEuler_eq_eulerCharBelow,
    FixedRank.eulerCharBelow_eq_vectorBundleDegree_add K E hH0,
    vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K E]

/-- **Atiyah–Weil–Knudsen–Mumford Curve Determinant Riemann–Roch Theorem**: on any regular proper
curve `C` over an exact constant field `K` (`[IsIntegrallyClosedIn K C.functionField]`), every
constant-rank `r` vector bundle `E` satisfies `curveCohomologyEuler K E = ((determinant C r).obj
E).eulerDegree K + r * (1 - C.genus K)`. -/
theorem curveCohomologyEuler_eq_eulerDegree_determinant_add
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r) :
    curveCohomologyEuler K E =
      ((determinant C r).obj E).eulerDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [curveCohomologyEuler_eq_eulerCharBelow,
    FixedRank.eulerCharBelow_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn K E,
    vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K E]

/-- **Trivial-bundle specialization of Curve Determinant Riemann–Roch**: for `𝒪_C^r` over an exact
constant field `K`, `curveCohomologyEuler K (FixedRank.free C r) = r * (1 - C.genus K)`. -/
@[simp]
theorem curveCohomologyEuler_free [IsIntegrallyClosedIn K C.functionField] (r : ℕ) :
    curveCohomologyEuler K (FixedRank.free C r) = (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [curveCohomologyEuler_eq_eulerDegree_determinant_add K,
    ← FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_free K C r,
    FixedRank.vectorBundleDegree_free, zero_add]

/-- **Rank-`1` trivial-bundle specialization**: `curveCohomologyEuler K (FixedRank.free C 1) = 1 -
C.genus K`. -/
theorem curveCohomologyEuler_free_one [IsIntegrallyClosedIn K C.functionField] :
    curveCohomologyEuler K (FixedRank.free C 1) = 1 - (C.genus K : ℤ) := by
  rw [curveCohomologyEuler_free K 1, Nat.cast_one, one_mul]

/-- **Rank-`0` specialization**: any constant-rank `0` bundle on `C` has vanishing Euler
characteristic over an exact constant field `K`. -/
@[simp]
theorem curveCohomologyEuler_rank_zero [IsIntegrallyClosedIn K C.functionField]
    (E : FixedRank C 0) :
    curveCohomologyEuler K E = 0 := by
  rw [curveCohomologyEuler_eq_eulerCharBelow,
    FixedRank.eulerCharBelow_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn K E,
    vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K E]
  have h0 : ((determinant C 0).obj E).eulerDegree K = 0 := by
    rw [InvertibleSheaf.eulerDegree_congr K
      ((SheafOfModules.isInvertible C).ι.mapIso ((determinantZeroIso C).app E))]
    exact InvertibleSheaf.eulerDegree_trivial K
  rw [h0, Nat.cast_zero, zero_mul, add_zero]

/-- **Line-bundle specialization**: for any invertible sheaf `ℒ` on `C` over an exact constant
field `K`, `curveCohomologyEuler K ((toFixedRankOne C).obj ℒ) = ℒ.eulerDegree K + (1 - C.genus
K)`. -/
@[simp]
theorem curveCohomologyEuler_toFixedRankOne [IsIntegrallyClosedIn K C.functionField]
    (ℒ : InvertibleSheaf C) :
    curveCohomologyEuler K ((InvertibleSheaf.toFixedRankOne C).obj ℒ) =
      ℒ.eulerDegree K + (1 - (C.genus K : ℤ)) := by
  rw [curveCohomologyEuler_eq_eulerCharBelow,
    FixedRank.eulerCharBelow_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn K
      ((InvertibleSheaf.toFixedRankOne C).obj ℒ),
    FixedRank.vectorBundleDegree_toFixedRankOne_obj, Nat.cast_one, one_mul]

/-- **Twisted Atiyah–Weil Determinant Riemann–Roch Formula**: twisting `E` of constant rank `r` by
an invertible sheaf `ℒ` over an exact constant field `K` yields `curveCohomologyEuler K (E.twist
ℒ) = deg_Euler(det E) + r * deg_Euler(ℒ) + r * (1 - C.genus K)`. -/
theorem curveCohomologyEuler_twist_eq_eulerDegree_determinant_add
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r)
    (ℒ : InvertibleSheaf C) :
    curveCohomologyEuler K (E.twist ℒ) =
      ((determinant C r).obj E).eulerDegree K +
        (r : ℤ) * ℒ.eulerDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [curveCohomologyEuler_eq_eulerCharBelow,
    FixedRank.eulerCharBelow_twist_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn K E ℒ,
    vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K E]

/-- **Twisted Atiyah–Weil First-Difference Formula (over any base field `K`)**: on any regular
proper curve `C` over `K` (without requiring `K` to be integrally closed in `K(C)`), twisting `E`
of constant rank `r` by `ℒ` shifts `curveCohomologyEuler` by `r * ℒ.eulerDegree K`. -/
theorem curveCohomologyEuler_twist_sub {r : ℕ} (E : FixedRank C r) (ℒ : InvertibleSheaf C) :
    curveCohomologyEuler K (E.twist ℒ) - curveCohomologyEuler K E =
      (r : ℤ) * ℒ.eulerDegree K := by
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := relativeDimensionLE_one_curve K
  have _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_trivial_cohomology_zero K
  have _ : FiniteDimensional K (Cohomology E.obj.obj 0) :=
    FixedRank.finiteDimensional_cohomology K E 0
  have _ : FiniteDimensional K (Cohomology E.obj.obj 1) :=
    FixedRank.finiteDimensional_cohomology K E 1
  have hdeg := FixedRank.vectorBundleDegree_twist K E ℒ
  rw [FixedRank.vectorBundleDegree_def, FixedRank.vectorBundleDegree_def] at hdeg
  rw [curveCohomologyEuler_eq_eulerCharBelow, curveCohomologyEuler_eq_eulerCharBelow]
  linarith

/-- **Determinant Twist Degree Law on Regular Proper Curves**: on any regular proper curve `C`
over `K`, `deg_Euler(det(E ⊗ ℒ)) = deg_Euler(det E) + r * deg_Euler(ℒ)`. -/
theorem eulerDegree_determinant_twist {r : ℕ} (E : FixedRank C r) (ℒ : InvertibleSheaf C) :
    ((determinant C r).obj (E.twist ℒ)).eulerDegree K =
      ((determinant C r).obj E).eulerDegree K + (r : ℤ) * ℒ.eulerDegree K := by
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := relativeDimensionLE_one_curve K
  have _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_trivial_cohomology_zero K
  have _ : FiniteDimensional K (Cohomology E.obj.obj 0) :=
    FixedRank.finiteDimensional_cohomology K E 0
  have _ : FiniteDimensional K (Cohomology E.obj.obj 1) :=
    FixedRank.finiteDimensional_cohomology K E 1
  rw [← vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K (E.twist ℒ),
    ← vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K E]
  exact FixedRank.vectorBundleDegree_twist K E ℒ

/-- **Short-exact additivity of `curveCohomologyEuler`**: for any short exact sequence `0 → E₁ →
E₂ → E₃ → 0` of constant-rank vector bundles on a regular proper curve `C` over `K`,
`curveCohomologyEuler K E₂ = curveCohomologyEuler K E₁ + curveCohomologyEuler K E₃`. -/
theorem curveCohomologyEuler_shortExact {r₁ r₂ r₃ : ℕ}
    {E₁ : FixedRank C r₁} {E₂ : FixedRank C r₂} {E₃ : FixedRank C r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    curveCohomologyEuler K E₂ = curveCohomologyEuler K E₁ + curveCohomologyEuler K E₃ := by
  rw [curveCohomologyEuler_eq_eulerCharBelow, curveCohomologyEuler_eq_eulerCharBelow,
    curveCohomologyEuler_eq_eulerCharBelow]
  exact Scheme.Modules.eulerCharBelow_eq_add K hS 2
    (fun i _ _ ↦ FixedRank.finiteDimensional_cohomology K E₁ i)
    (fun i _ ↦ FixedRank.finiteDimensional_cohomology K E₂ i)
    (FixedRank.subsingleton_cohomology_of_two_le K E₁ le_rfl)
end AtiyahWeilDeterminantRiemannRoch

section SchemeDeterminantBridges
open FiniteLocallyFreeSheaf

variable {X Y Z : Scheme.{u}}

/-- **Scheme-level determinant base-change isomorphism**: for any morphism of schemes `f : X ⟶ Y`
and constant-rank `r` vector bundle `E` on `Y`, there is a canonical isomorphism of invertible
sheaves `f^* (det E) ≅ det (f^* E)`. -/
noncomputable def schemePullbackDetIso (f : X ⟶ Y) {r : ℕ} (E : FixedRank Y r) :
    (InvertibleSheaf.pullback f).obj ((determinant Y r).obj E) ≅
      (determinant X r).obj ((FixedRank.pullback f).obj E) :=
  (pullbackDeterminantIso f r).app E
/-- Definitional equation for `schemePullbackDetIso` as component of `pullbackDeterminantIso`. -/
lemma schemePullbackDetIso_def (f : X ⟶ Y) {r : ℕ} (E : FixedRank Y r) :
    schemePullbackDetIso f E = (pullbackDeterminantIso f r).app E := rfl

/-- Naturality of `schemePullbackDetIso` with respect to morphisms `φ : E₁ ⟶ E₂` on `Y`. -/
theorem schemePullbackDetIso_naturality (f : X ⟶ Y) {r : ℕ} {E₁ E₂ : FixedRank Y r} (φ : E₁ ⟶ E₂) :
    (InvertibleSheaf.pullback f).map ((determinant Y r).map φ) ≫ (schemePullbackDetIso f E₂).hom =
      (schemePullbackDetIso f E₁).hom ≫ (determinant X r).map ((FixedRank.pullback f).map φ) :=
  (pullbackDeterminantIso f r).hom.naturality φ

/-- **Identity coherence of `schemePullbackDetIso`**: along `𝟙 X`, `schemePullbackDetIso` agrees
with the pullback identity comparisons on `FixedRank` and `InvertibleSheaf`. -/
theorem schemePullbackDetIso_id {r : ℕ} (E : FixedRank X r) : (schemePullbackDetIso (𝟙 X) E).hom ≫
        (determinant X r).map ((FixedRank.pullbackId X r).hom.app E) =
      (InvertibleSheaf.pullbackId X).hom.app ((determinant X r).obj E) :=
  pullbackDeterminantIso_hom_app_id E

/-- **Composition coherence of `schemePullbackDetIso`**: along `f ≫ g`, `schemePullbackDetIso`
factors through successive pullbacks along `g` and `f`. -/
theorem schemePullbackDetIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) {r : ℕ} (E : FixedRank Z r) :
    (schemePullbackDetIso (f ≫ g) E).hom ≫
        (determinant X r).map ((FixedRank.pullbackComp f g).inv.app E) =
      (InvertibleSheaf.pullbackComp f g).inv.app ((determinant Z r).obj E) ≫
        (InvertibleSheaf.pullback f).map (schemePullbackDetIso g E).hom ≫
        (schemePullbackDetIso f ((FixedRank.pullback g).obj E)).hom :=
  pullbackDeterminantIso_hom_app_comp f g E

/-- **Picard-class base-change commutation of determinants**: on any morphism of schemes `f : X ⟶
Y`, `[f^* (det E)] = [det (f^* E)]` in `LineBundleClass X`. -/
theorem lineBundleClass_pullback_determinant (f : X ⟶ Y) {r : ℕ} (E : FixedRank Y r) :
    LineBundleClass.pullback f (LineBundleClass.mk ((determinant Y r).obj E)) =
      LineBundleClass.mk ((determinant X r).obj ((FixedRank.pullback f).obj E)) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (schemePullbackDetIso f E)⟩

/-- **Scheme-level short-exact determinant multiplicativity isomorphism**: for any short exact
sequence `0 → E₁ → E₂ → E₃ → 0` of vector bundles of constant ranks `r₁`, `r₁ + r₃`, `r₃` on any
scheme `X`, there is a canonical isomorphism `det E₁ ⊗ det E₃ ≅ det E₂`. -/
noncomputable def schemeShortExactDetIso {r₁ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    InvertibleSheaf.tensorProduct ((determinant X r₁).obj E₁) ((determinant X r₃).obj E₃) ≅
      (determinant X (r₁ + r₃)).obj E₂ :=
  determinantShortExactIso hS
/-- Definitional equation for `schemeShortExactDetIso`. -/
lemma schemeShortExactDetIso_def {r₁ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    schemeShortExactDetIso hS = determinantShortExactIso hS := rfl

/-- **Picard-class short-exact multiplicativity on any scheme**: for any short exact sequence `0 →
E₁ → E₂ → E₃ → 0` of constant-rank vector bundles of ranks `r₁`, `r₁ + r₃`, `r₃` on `X`, `[det E₂]
= [det E₁] * [det E₃]` in `LineBundleClass X`. -/
theorem lineBundleClass_determinant_shortExact {r₁ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    LineBundleClass.mk ((determinant X (r₁ + r₃)).obj E₂) =
      LineBundleClass.mk ((determinant X r₁).obj E₁) *
        LineBundleClass.mk ((determinant X r₃).obj E₃) := by
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (schemeShortExactDetIso hS).symm⟩
end SchemeDeterminantBridges

/-! ### Section 3: Knudsen–Mumford / Deligne Four-Term Pairing and Quadratic Criterion -/

section DeligneFourTermPairing
/-- **Multiplicative Knudsen–Mumford / Deligne four-term pairing** attached to any determinant-of-
cohomology map `δ : P → G` between commutative groups: `⟨L, M⟩_δ := δ(L * M) * (δ L)⁻¹ * (δ M)⁻¹ *
δ 1`. -/
def delignePairingOfDet {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) (L M : P) : G :=
  δ (L * M) * (δ L)⁻¹ * (δ M)⁻¹ * δ 1
/-- Definitional equation for `delignePairingOfDet`. -/
lemma delignePairingOfDet_def {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) (L M : P) :
    delignePairingOfDet δ L M = δ (L * M) * (δ L)⁻¹ * (δ M)⁻¹ * δ 1 := rfl

/-- **Additive Deligne four-term pairing** attached to `χ : P → A` from a commutative group `P` to
an additive abelian group `A`: `⟨L, M⟩_χ := χ(L * M) - χ L - χ M + χ 1`. -/
def deligneAdditivePairing {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A) (L M : P) :
    A :=
  χ (L * M) - χ L - χ M + χ 1
/-- Definitional equation for `deligneAdditivePairing`. -/
lemma deligneAdditivePairing_def {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    (L M : P) :
    deligneAdditivePairing χ L M = χ (L * M) - χ L - χ M + χ 1 := rfl

/-- Compatibility between `deligneAdditivePairing` and `delignePairingOfDet` via
`Multiplicative.ofAdd`. -/
theorem ofAdd_deligneAdditivePairing {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    (L M : P) :
    Multiplicative.ofAdd (deligneAdditivePairing χ L M) =
      delignePairingOfDet (fun x ↦ Multiplicative.ofAdd (χ x)) L M := by
  rw [deligneAdditivePairing_def, delignePairingOfDet_def]
  simp only [sub_eq_add_neg, ofAdd_add, ofAdd_neg]

/-- Compatibility between `delignePairingOfDet` and `deligneAdditivePairing` via `Additive.ofMul`.
-/
theorem ofMul_delignePairingOfDet {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) (L M : P) :
    Additive.ofMul (delignePairingOfDet δ L M) =
      deligneAdditivePairing (fun x ↦ Additive.ofMul (δ x)) L M := by
  rw [delignePairingOfDet_def, deligneAdditivePairing_def]
  simp only [ofMul_mul, ofMul_inv, sub_eq_add_neg]

/-- **Symmetry of `delignePairingOfDet`**: `⟨L, M⟩_δ = ⟨M, L⟩_δ` unconditionally. -/
theorem delignePairingOfDet_symm {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) (L M : P) :
    delignePairingOfDet δ L M = delignePairingOfDet δ M L := by
  apply Additive.ofMul.injective
  simp only [delignePairingOfDet_def, mul_comm L M, ofMul_mul, ofMul_inv]
  abel

/-- **Symmetry of `deligneAdditivePairing`**: `⟨L, M⟩_χ = ⟨M, L⟩_χ` unconditionally. -/
theorem deligneAdditivePairing_symm {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    (L M : P) :
    deligneAdditivePairing χ L M = deligneAdditivePairing χ M L := by
  rw [deligneAdditivePairing_def, deligneAdditivePairing_def, mul_comm L M]
  abel

/-- **Left normalization at `1`**: `delignePairingOfDet δ 1 M = 1`. -/
@[simp]
theorem delignePairingOfDet_one_left {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    (M : P) :
    delignePairingOfDet δ 1 M = 1 := by
  apply Additive.ofMul.injective
  simp only [delignePairingOfDet_def, one_mul, ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- **Right normalization at `1`**: `delignePairingOfDet δ L 1 = 1`. -/
@[simp]
theorem delignePairingOfDet_one_right {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    (L : P) :
    delignePairingOfDet δ L 1 = 1 := by
  rw [delignePairingOfDet_symm, delignePairingOfDet_one_left]

/-- **Left additive normalization at `1`**: `deligneAdditivePairing χ 1 M = 0`. -/
@[simp]
theorem deligneAdditivePairing_one_left {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    (M : P) :
    deligneAdditivePairing χ 1 M = 0 := by
  rw [deligneAdditivePairing_def, one_mul]
  abel

/-- **Right additive normalization at `1`**: `deligneAdditivePairing χ L 1 = 0`. -/
@[simp]
theorem deligneAdditivePairing_one_right {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    (L : P) :
    deligneAdditivePairing χ L 1 = 0 := by
  rw [deligneAdditivePairing_symm, deligneAdditivePairing_one_left]

/-- For any group homomorphism `φ : P →* G`, `delignePairingOfDet φ L M = 1`. -/
@[simp]
theorem delignePairingOfDet_monoidHom {P G : Type*} [CommGroup P] [CommGroup G] (φ : P →* G)
    (L M : P) :
    delignePairingOfDet φ L M = 1 := by
  apply Additive.ofMul.injective
  simp only [delignePairingOfDet_def, map_mul, map_one, ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- Multiplying `δ` by a group homomorphism `φ : P →* G` or a constant `c : G` leaves
`delignePairingOfDet` unchanged. -/
theorem delignePairingOfDet_mul_monoidHom_const {P G : Type*} [CommGroup P] [CommGroup G]
    (δ : P → G) (φ : P →* G) (c : G) (L M : P) :
    delignePairingOfDet (fun x ↦ δ x * φ x * c) L M = delignePairingOfDet δ L M := by
  apply Additive.ofMul.injective
  simp only [delignePairingOfDet_def, map_mul, map_one, ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- Shifting `χ : P → A` by an additive homomorphism `φ : Additive P →+ A` and constant `c : A`
leaves `deligneAdditivePairing` unchanged. -/
theorem deligneAdditivePairing_add_hom_const {P A : Type*} [CommGroup P] [AddCommGroup A]
    (χ : P → A) (φ : Additive P →+ A) (c : A) (L M : P) :
    deligneAdditivePairing (fun x ↦ χ x + φ (Additive.ofMul x) + c) L M =
      deligneAdditivePairing χ L M := by
  rw [deligneAdditivePairing_def, deligneAdditivePairing_def, ofMul_mul, map_add, ofMul_one,
    map_zero]
  abel

/-- Any affine-linear functional `x ↦ φ (Additive.ofMul x) + c` has vanishing
`deligneAdditivePairing`. -/
theorem deligneAdditivePairing_affine_eq_zero {P A : Type*} [CommGroup P] [AddCommGroup A]
    (φ : Additive P →+ A) (c : A) (L M : P) :
    deligneAdditivePairing (fun x ↦ φ (Additive.ofMul x) + c) L M = 0 := by
  have h := deligneAdditivePairing_add_hom_const (fun _ : P ↦ (0 : A)) φ c L M
  simp only [zero_add] at h
  rw [h, deligneAdditivePairing_def]
  abel
end DeligneFourTermPairing

section CurveFiberVanishing
/-- Isomorphism-invariant Euler characteristic `χ_{≤ 2}(X, L) = dim_K H⁰(X, L) - dim_K H¹(X, L)`
descended to `LineBundleClass X` for any scheme `X` over `Spec K`. -/
noncomputable def lineBundleClassEuler (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : LineBundleClass X) : ℤ :=
  LineBundleClass.lift (fun ℒ : InvertibleSheaf X ↦ Scheme.Modules.eulerCharBelow K X ℒ.obj 2)
    (fun _ _ ⟨e⟩ ↦ Scheme.Modules.eulerCharBelow_congr K e 2) L
/-- Definitional equation for `lineBundleClassEuler`. -/
lemma lineBundleClassEuler_def (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : LineBundleClass X) :
    lineBundleClassEuler K L = LineBundleClass.lift
      (fun ℒ : InvertibleSheaf X ↦ Scheme.Modules.eulerCharBelow K X ℒ.obj 2)
      (fun _ _ ⟨e⟩ ↦ Scheme.Modules.eulerCharBelow_congr K e 2) L := rfl
/-- Evaluating `lineBundleClassEuler` on `[ℒ]` yields `curveCohomologyEuler K` of `ℒ`. -/
@[simp]
theorem lineBundleClassEuler_mk (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (ℒ : InvertibleSheaf X) :
    lineBundleClassEuler K (LineBundleClass.mk ℒ) =
      curveCohomologyEuler K ((InvertibleSheaf.toFixedRankOne X).obj ℒ) := by
  rw [lineBundleClassEuler_def, LineBundleClass.lift_mk, curveCohomologyEuler_eq_eulerCharBelow]
  have hobj : ((InvertibleSheaf.toFixedRankOne X).obj ℒ).obj.obj = ℒ.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  rw [hobj]

/-- Decomposition of `lineBundleClassEuler` on any scheme `X` over `K` into `eulerDegree` plus
`lineBundleClassEuler K 1`. -/
theorem lineBundleClassEuler_eq_eulerDegree_add (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : LineBundleClass X) :
    lineBundleClassEuler K L =
      LineBundleClass.eulerDegree K L + lineBundleClassEuler K (1 : LineBundleClass X) := by
  obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
  rw [← LineBundleClass.mk_trivial (X := X), lineBundleClassEuler_def, lineBundleClassEuler_def,
    LineBundleClass.lift_mk, LineBundleClass.lift_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_def]
  ring

/-- On a regular proper curve `C` over an exact constant field `K`, `lineBundleClassEuler K L =
eulerDegree K L + (1 - C.genus K)`. -/
theorem lineBundleClassEuler_eq_eulerDegree_add_one_sub_genus (K : Type u) [Field K]
    {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [IsIntegrallyClosedIn K C.functionField] (L : LineBundleClass C) :
    lineBundleClassEuler K L = LineBundleClass.eulerDegree K L + (1 - (C.genus K : ℤ)) := by
  obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
  rw [lineBundleClassEuler_mk, curveCohomologyEuler_toFixedRankOne, LineBundleClass.eulerDegree_mk]

/-- **Curve Fiber Vanishing over a Point (`dim S = 0`)**: on any regular proper curve `C` over any
field `K`, applying `deligneAdditivePairing` to `L ↦ χ(C, L)` on `LineBundleClass C` vanishes
identically (`= 0`), reflecting `dim C = 1` over the `0`-dimensional base `Spec K`. -/
@[simp]
theorem deligneAdditivePairing_lineBundleClassEuler_eq_zero (K : Type u) [Field K]
    {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (L M : LineBundleClass C) :
    deligneAdditivePairing (lineBundleClassEuler K (X := C)) L M = 0 := by
  have heq : (lineBundleClassEuler K (X := C)) = fun x : LineBundleClass C ↦
      LineBundleClass.eulerDegreeAddHom K (Additive.ofMul x) +
        lineBundleClassEuler K (1 : LineBundleClass C) := by
    funext x
    rw [LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul,
      lineBundleClassEuler_eq_eulerDegree_add]
  rw [heq]
  exact deligneAdditivePairing_affine_eq_zero (LineBundleClass.eulerDegreeAddHom K)
    (lineBundleClassEuler K (1 : LineBundleClass C)) L M
end CurveFiberVanishing

section QuadraticDetMap
/-- **Quadratic determinant map (`IsQuadraticDetMap`)**: a map `δ : P → G` between commutative
groups is quadratic of cubical degree `≤ 2` if its third multiplicative difference vanishes
identically on all triples `(L, M, N)` in `P`: `δ(L*M*N) * (δ(L*M))⁻¹ * (δ(L*N))⁻¹ * (δ(M*N))⁻¹ *
δ L * δ M * δ N * (δ 1)⁻¹ = 1`. -/
class IsQuadraticDetMap {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) : Prop where
  /-- Vanishing of the cubical third difference of `δ`. -/
  cubic_diff_eq_one : ∀ L M N : P,
    δ (L * M * N) * (δ (L * M))⁻¹ * (δ (L * N))⁻¹ * (δ (M * N))⁻¹ *
      δ L * δ M * δ N * (δ 1)⁻¹ = 1

/-- Explicit characterization of `IsQuadraticDetMap δ` by third-difference vanishing. -/
theorem isQuadraticDetMap_iff {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) :
    IsQuadraticDetMap δ ↔ ∀ L M N : P,
      δ (L * M * N) * (δ (L * M))⁻¹ * (δ (L * N))⁻¹ * (δ (M * N))⁻¹ *
        δ L * δ M * δ N * (δ 1)⁻¹ = 1 :=
  ⟨fun h ↦ h.cubic_diff_eq_one, fun h ↦ ⟨h⟩⟩

/-- **Universal third-difference identity**: for *any* map `δ : P → G` between commutative groups,
the left-multiplicativity defect `⟨L * M, N⟩_δ * ⟨L, N⟩_δ⁻¹ * ⟨M, N⟩_δ⁻¹` equals the cubical third
difference of `δ`. -/
theorem delignePairingOfDet_mul_left_defect {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    (L M N : P) :
    delignePairingOfDet δ (L * M) N * (delignePairingOfDet δ L N)⁻¹ *
        (delignePairingOfDet δ M N)⁻¹ =
      δ (L * M * N) * (δ (L * M))⁻¹ * (δ (L * N))⁻¹ * (δ (M * N))⁻¹ *
        δ L * δ M * δ N * (δ 1)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [delignePairingOfDet_def, ofMul_mul, ofMul_inv]
  abel

/-- Left multiplicativity of `delignePairingOfDet δ` under `[IsQuadraticDetMap δ]`. -/
theorem delignePairingOfDet_mul_left {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L₁ L₂ M : P) :
    delignePairingOfDet δ (L₁ * L₂) M =
      delignePairingOfDet δ L₁ M * delignePairingOfDet δ L₂ M := by
  have hdef := delignePairingOfDet_mul_left_defect δ L₁ L₂ M
  rw [IsQuadraticDetMap.cubic_diff_eq_one L₁ L₂ M] at hdef
  have hId : delignePairingOfDet δ (L₁ * L₂) M =
      delignePairingOfDet δ (L₁ * L₂) M * (delignePairingOfDet δ L₁ M)⁻¹ *
        (delignePairingOfDet δ L₂ M)⁻¹ *
        (delignePairingOfDet δ L₁ M * delignePairingOfDet δ L₂ M) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [hId, hdef, one_mul]

/-- Right multiplicativity of `delignePairingOfDet δ` under `[IsQuadraticDetMap δ]`. -/
theorem delignePairingOfDet_mul_right {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M₁ M₂ : P) :
    delignePairingOfDet δ L (M₁ * M₂) =
      delignePairingOfDet δ L M₁ * delignePairingOfDet δ L M₂ := by
  rw [delignePairingOfDet_symm δ L (M₁ * M₂), delignePairingOfDet_mul_left,
    delignePairingOfDet_symm δ M₁ L, delignePairingOfDet_symm δ M₂ L]

/-- **Quadratic-Character Bilinearity Criterion**: `IsQuadraticDetMap δ` holds if and only if
`delignePairingOfDet δ` is multiplicative in its first argument. -/
theorem isQuadraticDetMap_iff_mul_left {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G) :
    IsQuadraticDetMap δ ↔ ∀ L₁ L₂ M : P,
      delignePairingOfDet δ (L₁ * L₂) M =
        delignePairingOfDet δ L₁ M * delignePairingOfDet δ L₂ M := by
  refine ⟨fun _ L₁ L₂ M ↦ delignePairingOfDet_mul_left δ L₁ L₂ M, fun hmul ↦ ⟨fun L M N ↦ ?_⟩⟩
  rw [← delignePairingOfDet_mul_left_defect, hmul L M N]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- **Full Bi-Multiplicativity Equivalence**: `IsQuadraticDetMap δ` holds if and only if
`delignePairingOfDet δ` is a bi-multiplicative homomorphism in both arguments. -/
theorem isQuadraticDetMap_iff_bimultiplicative {P G : Type*} [CommGroup P] [CommGroup G]
    (δ : P → G) :
    IsQuadraticDetMap δ ↔
      (∀ L₁ L₂ M : P, delignePairingOfDet δ (L₁ * L₂) M =
        delignePairingOfDet δ L₁ M * delignePairingOfDet δ L₂ M) ∧
      (∀ L M₁ M₂ : P, delignePairingOfDet δ L (M₁ * M₂) =
        delignePairingOfDet δ L M₁ * delignePairingOfDet δ L M₂) :=
  ⟨fun _ ↦ ⟨delignePairingOfDet_mul_left δ, delignePairingOfDet_mul_right δ⟩,
    fun h ↦ (isQuadraticDetMap_iff_mul_left δ).mpr h.1⟩

/-- Bundled bi-multiplicative group homomorphism `P →* (P →* G)` induced by `[IsQuadraticDetMap
δ]`. -/
def delignePairingMonoidHom {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] : P →* P →* G where
  toFun L :=
    { toFun := fun M ↦ delignePairingOfDet δ L M
      map_one' := delignePairingOfDet_one_right δ L
      map_mul' := fun M₁ M₂ ↦ delignePairingOfDet_mul_right δ L M₁ M₂ }
  map_one' := MonoidHom.ext fun M ↦ delignePairingOfDet_one_left δ M
  map_mul' L₁ L₂ := MonoidHom.ext fun M ↦ delignePairingOfDet_mul_left δ L₁ L₂ M
/-- Evaluating `delignePairingMonoidHom δ L M` recovers `delignePairingOfDet δ L M`. -/
@[simp]
theorem delignePairingMonoidHom_apply {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) :
    delignePairingMonoidHom δ L M = delignePairingOfDet δ L M := rfl

/-- **Left inversion law**: `⟨L⁻¹, M⟩_δ = ⟨L, M⟩_δ⁻¹` under `[IsQuadraticDetMap δ]`. -/
@[simp]
theorem delignePairingOfDet_inv_left {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) :
    delignePairingOfDet δ L⁻¹ M = (delignePairingOfDet δ L M)⁻¹ := by
  simpa only [delignePairingMonoidHom_apply, MonoidHom.inv_apply] using
    DFunLike.congr_fun (map_inv (delignePairingMonoidHom δ) L) M

/-- **Right inversion law**: `⟨L, M⁻¹⟩_δ = ⟨L, M⟩_δ⁻¹` under `[IsQuadraticDetMap δ]`. -/
@[simp]
theorem delignePairingOfDet_inv_right {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) :
    delignePairingOfDet δ L M⁻¹ = (delignePairingOfDet δ L M)⁻¹ :=
  map_inv (delignePairingMonoidHom δ L) M

/-- **Simultaneous dual invariance**: `⟨L⁻¹, M⁻¹⟩_δ = ⟨L, M⟩_δ` under `[IsQuadraticDetMap δ]`. -/
theorem delignePairingOfDet_inv_inv {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) :
    delignePairingOfDet δ L⁻¹ M⁻¹ = delignePairingOfDet δ L M := by
  rw [delignePairingOfDet_inv_left, delignePairingOfDet_inv_right, inv_inv]

/-- Left integer-power law `⟨L ^ n, M⟩_δ = ⟨L, M⟩_δ ^ n` under `[IsQuadraticDetMap δ]`. -/
theorem delignePairingOfDet_zpow_left {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) (n : ℤ) :
    delignePairingOfDet δ (L ^ n) M = (delignePairingOfDet δ L M) ^ n := by
  simpa only [delignePairingMonoidHom_apply, MonoidHom.zpow_apply] using
    DFunLike.congr_fun (map_zpow (delignePairingMonoidHom δ) L n) M

/-- Right integer-power law `⟨L, M ^ m⟩_δ = ⟨L, M⟩_δ ^ m` under `[IsQuadraticDetMap δ]`. -/
theorem delignePairingOfDet_zpow_right {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) (m : ℤ) :
    delignePairingOfDet δ L (M ^ m) = (delignePairingOfDet δ L M) ^ m :=
  map_zpow (delignePairingMonoidHom δ L) M m

/-- **Bilinear integer tensor-power law**: for any `n, m : ℤ` and `[IsQuadraticDetMap δ]`,
`delignePairingOfDet δ (L ^ n) (M ^ m) = (delignePairingOfDet δ L M) ^ (n * m)`. -/
theorem delignePairingOfDet_zpow_zpow {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) (n m : ℤ) :
    delignePairingOfDet δ (L ^ n) (M ^ m) = (delignePairingOfDet δ L M) ^ (n * m) := by
  rw [delignePairingOfDet_zpow_left, delignePairingOfDet_zpow_right, ← zpow_mul, mul_comm]

/-- **Bilinear natural-power law**: for any `n, m : ℕ` and `[IsQuadraticDetMap δ]`,
`delignePairingOfDet δ (L ^ n) (M ^ m) = (delignePairingOfDet δ L M) ^ (n * m)`. -/
theorem delignePairingOfDet_pow_pow {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L M : P) (n m : ℕ) :
    delignePairingOfDet δ (L ^ n) (M ^ m) = (delignePairingOfDet δ L M) ^ (n * m) := by
  rw [← zpow_natCast L n, ← zpow_natCast M m, delignePairingOfDet_zpow_zpow, ← Nat.cast_mul,
    zpow_natCast]

/-- **Quadratic Tensor-Power Expansion Law**: for any `[IsQuadraticDetMap δ]`, `L : P`, and `n :
ℤ`, `δ (L ^ n) = (delignePairingOfDet δ L L) ^ (n * (n - 1) / 2) * (δ L) ^ n * (δ 1) ^ (1 - n)`. -/
theorem IsQuadraticDetMap.det_zpow_eq {P G : Type*} [CommGroup P] [CommGroup G] (δ : P → G)
    [IsQuadraticDetMap δ] (L : P) (n : ℤ) :
    δ (L ^ n) =
      (delignePairingOfDet δ L L) ^ (n * (n - 1) / 2) * (δ L) ^ n * (δ 1) ^ (1 - n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk_pair := delignePairingOfDet_zpow_left δ L L (k : ℤ)
    rw [delignePairingOfDet_def, ← zpow_add_one] at hk_pair
    have hstep : δ (L ^ ((k : ℤ) + 1)) =
        (δ (L ^ ((k : ℤ) + 1)) * (δ (L ^ (k : ℤ)))⁻¹ * (δ L)⁻¹ * δ 1) *
          δ (L ^ (k : ℤ)) * δ L * (δ 1)⁻¹ := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    have hdiv : ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2 =
        (k : ℤ) * ((k : ℤ) - 1) / 2 + (k : ℤ) := by
      have hring : ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) =
          (k : ℤ) * ((k : ℤ) - 1) + (k : ℤ) * 2 := by ring
      rw [hring]
      exact Int.add_mul_ediv_right _ _ (by decide)
    have hsub : (1 : ℤ) - ((k : ℤ) + 1) = (1 - (k : ℤ)) - 1 := by ring
    rw [hstep, hk_pair, ih, hdiv, hsub, zpow_add, zpow_add_one, zpow_sub_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  | pred k ih =>
    have hk_pair := delignePairingOfDet_zpow_left δ L L (-(k : ℤ) - 1)
    have hexp : L ^ (-(k : ℤ) - 1) * L = L ^ (-(k : ℤ)) := by
      rw [← zpow_add_one]
      congr 1
      ring
    rw [delignePairingOfDet_def, hexp] at hk_pair
    have hstep : δ (L ^ (-(k : ℤ) - 1)) =
        (δ (L ^ (-(k : ℤ))) * (δ (L ^ (-(k : ℤ) - 1)))⁻¹ * (δ L)⁻¹ * δ 1)⁻¹ *
          δ (L ^ (-(k : ℤ))) * (δ L)⁻¹ * δ 1 := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    have hdiv : -(-(k : ℤ) - 1) + -(k : ℤ) * (-(k : ℤ) - 1) / 2 =
        (-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2 := by
      have hring : (-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) =
          -(k : ℤ) * (-(k : ℤ) - 1) + (1 + (k : ℤ)) * 2 := by ring
      rw [hring, Int.add_mul_ediv_right _ _ (by decide)]
      ring
    have hsub : (1 : ℤ) - -(k : ℤ) + 1 = 1 - (-(k : ℤ) - 1) := by ring
    rw [hstep, hk_pair, ih, ← hdiv, ← hsub,
      zpow_add (delignePairingOfDet δ L L) (-(-(k : ℤ) - 1)),
      zpow_neg (delignePairingOfDet δ L L) (-(k : ℤ) - 1),
      zpow_sub_one (δ L) (-(k : ℤ)),
      zpow_add_one (δ 1) (1 - -(k : ℤ))]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- Every multiplicative group homomorphism `φ : P →* G` satisfies `IsQuadraticDetMap φ`. -/
theorem isQuadraticDetMap_monoidHom {P G : Type*} [CommGroup P] [CommGroup G] (φ : P →* G) :
    IsQuadraticDetMap φ :=
  (isQuadraticDetMap_iff_mul_left φ).mpr fun _ _ _ ↦ by simp
/-- Typeclass instance of `IsQuadraticDetMap` for any `MonoidHom`. -/
instance instIsQuadraticDetMapMonoidHom {P G : Type*} [CommGroup P] [CommGroup G] (φ : P →* G) :
    IsQuadraticDetMap φ :=
  isQuadraticDetMap_monoidHom φ

/-- Every constant map `x ↦ c` satisfies `IsQuadraticDetMap`. -/
theorem isQuadraticDetMap_const {P G : Type*} [CommGroup P] [CommGroup G] (c : G) :
    IsQuadraticDetMap (fun _ : P ↦ c) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun _ _ _ ↦ ?_
  apply Additive.ofMul.injective
  simp only [delignePairingOfDet_def, ofMul_mul, ofMul_inv]
  abel

/-- Pointwise products of quadratic determinant maps satisfy `IsQuadraticDetMap`. -/
theorem isQuadraticDetMap_mul {P G : Type*} [CommGroup P] [CommGroup G] {δ₁ δ₂ : P → G}
    [IsQuadraticDetMap δ₁] [IsQuadraticDetMap δ₂] :
    IsQuadraticDetMap (fun x ↦ δ₁ x * δ₂ x) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun L₁ L₂ M ↦ ?_
  have hprod : ∀ X Y : P, delignePairingOfDet (fun x ↦ δ₁ x * δ₂ x) X Y =
      delignePairingOfDet δ₁ X Y * delignePairingOfDet δ₂ X Y := fun X Y ↦ by
    apply Additive.ofMul.injective
    simp only [delignePairingOfDet_def, ofMul_mul, ofMul_inv]
    abel
  rw [hprod, hprod, hprod, delignePairingOfDet_mul_left δ₁, delignePairingOfDet_mul_left δ₂]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- Pointwise inverses of quadratic determinant maps satisfy `IsQuadraticDetMap`. -/
theorem isQuadraticDetMap_inv {P G : Type*} [CommGroup P] [CommGroup G] {δ : P → G}
    [IsQuadraticDetMap δ] :
    IsQuadraticDetMap (fun x ↦ (δ x)⁻¹) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun L₁ L₂ M ↦ ?_
  have hinv : ∀ X Y : P, delignePairingOfDet (fun x ↦ (δ x)⁻¹) X Y =
      (delignePairingOfDet δ X Y)⁻¹ := fun X Y ↦ by
    apply Additive.ofMul.injective
    simp only [delignePairingOfDet_def, ofMul_mul, ofMul_inv]
    abel
  rw [hinv, hinv, hinv, delignePairingOfDet_mul_left δ]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- Precomposing and postcomposing a quadratic determinant map with group homomorphisms preserves
`IsQuadraticDetMap`. -/
theorem isQuadraticDetMap_comp_monoidHom {P Q G H : Type*} [CommGroup P] [CommGroup Q]
    [CommGroup G] [CommGroup H] {δ : Q → G} [IsQuadraticDetMap δ]
    (f : P →* Q) (g : G →* H) :
    IsQuadraticDetMap (fun x ↦ g (δ (f x))) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun L₁ L₂ M ↦ ?_
  have hcomp : ∀ X Y : P, delignePairingOfDet (fun x ↦ g (δ (f x))) X Y =
      g (delignePairingOfDet δ (f X) (f Y)) := fun X Y ↦ by simp [delignePairingOfDet_def]
  rw [hcomp, hcomp, hcomp, map_mul f, delignePairingOfDet_mul_left δ, map_mul g]

/-- On any regular proper curve `C` over `K`, `L ↦ Multiplicative.ofAdd (lineBundleClassEuler K
L)` on `LineBundleClass C` satisfies `IsQuadraticDetMap`. -/
theorem isQuadraticDetMap_lineBundleClassEuler (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] :
    IsQuadraticDetMap
      (fun L : LineBundleClass C ↦ Multiplicative.ofAdd (lineBundleClassEuler K L)) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun L₁ L₂ M ↦ ?_
  simp only [← ofAdd_deligneAdditivePairing, deligneAdditivePairing_lineBundleClassEuler_eq_zero,
    ofAdd_zero, mul_one]

/-- Left additivity of `deligneAdditivePairing χ` when `Multiplicative.ofAdd ∘ χ` is quadratic. -/
theorem deligneAdditivePairing_mul_left {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    [IsQuadraticDetMap (fun x ↦ Multiplicative.ofAdd (χ x))] (L₁ L₂ M : P) :
    deligneAdditivePairing χ (L₁ * L₂) M =
      deligneAdditivePairing χ L₁ M + deligneAdditivePairing χ L₂ M := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_add, ofAdd_deligneAdditivePairing, ofAdd_deligneAdditivePairing,
    ofAdd_deligneAdditivePairing]
  exact delignePairingOfDet_mul_left (fun x ↦ Multiplicative.ofAdd (χ x)) L₁ L₂ M

/-- Right additivity of `deligneAdditivePairing χ` when `Multiplicative.ofAdd ∘ χ` is quadratic. -/
theorem deligneAdditivePairing_mul_right {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    [IsQuadraticDetMap (fun x ↦ Multiplicative.ofAdd (χ x))] (L M₁ M₂ : P) :
    deligneAdditivePairing χ L (M₁ * M₂) =
      deligneAdditivePairing χ L M₁ + deligneAdditivePairing χ L M₂ := by
  rw [deligneAdditivePairing_symm χ L (M₁ * M₂), deligneAdditivePairing_mul_left,
    deligneAdditivePairing_symm χ M₁ L, deligneAdditivePairing_symm χ M₂ L]

/-- Bilinear integer-power law for `deligneAdditivePairing χ` when `Multiplicative.ofAdd ∘ χ`
satisfies `IsQuadraticDetMap`. -/
theorem deligneAdditivePairing_zpow_zpow {P A : Type*} [CommGroup P] [AddCommGroup A] (χ : P → A)
    [IsQuadraticDetMap (fun x ↦ Multiplicative.ofAdd (χ x))] (L M : P) (n m : ℤ) :
    deligneAdditivePairing χ (L ^ n) (M ^ m) = (n * m) • deligneAdditivePairing χ L M := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_zsmul, ofAdd_deligneAdditivePairing, ofAdd_deligneAdditivePairing]
  exact delignePairingOfDet_zpow_zpow (fun x ↦ Multiplicative.ofAdd (χ x)) L M n m
end QuadraticDetMap

/-! ### Section 4: Relative Curve Intersection, `ℙ¹_K` Witnesses, and Sharpness Counterexamples -/

section RelativeCurveIntersectionModel
/-- **Relative curve determinant-degree functional** `χ_rel(g)(d, b) = d * b + b * (1 - g)` on
`Multiplicative (ℤ × ℤ)`, modeling the base-degree $\deg_S \det R\pi_*(\mathcal{O}(d, b))$ of a
line bundle of fiber degree $d$ and base pullback degree $b$ on a relative curve family of genus
$g$ over a $1$-dimensional base $S$. -/
def relativeCurveDetEuler (g : ℤ) (x : Multiplicative (ℤ × ℤ)) : ℤ :=
  x.toAdd.1 * x.toAdd.2 + x.toAdd.2 * (1 - g)
/-- Definitional equation for `relativeCurveDetEuler`. -/
lemma relativeCurveDetEuler_def (g : ℤ) (x : Multiplicative (ℤ × ℤ)) :
    relativeCurveDetEuler g x = x.toAdd.1 * x.toAdd.2 + x.toAdd.2 * (1 - g) := rfl

/-- Evaluation of `relativeCurveDetEuler g` on `Multiplicative.ofAdd (d, b)`. -/
@[simp]
theorem relativeCurveDetEuler_ofAdd (g d b : ℤ) :
    relativeCurveDetEuler g (Multiplicative.ofAdd (d, b)) = d * b + b * (1 - g) := rfl

/-- Multiplicative counterpart `x ↦ Multiplicative.ofAdd (relativeCurveDetEuler g x)` valued in
`Multiplicative ℤ`. -/
def relativeCurveDetMult (g : ℤ) (x : Multiplicative (ℤ × ℤ)) : Multiplicative ℤ :=
  Multiplicative.ofAdd (relativeCurveDetEuler g x)
/-- Definitional equation for `relativeCurveDetMult`. -/
lemma relativeCurveDetMult_def (g : ℤ) (x : Multiplicative (ℤ × ℤ)) :
    relativeCurveDetMult g x = Multiplicative.ofAdd (relativeCurveDetEuler g x) := rfl

/-- **Deligne Intersection Recovery Theorem**: for every fiber genus `g : ℤ`, applying
`deligneAdditivePairing` to `relativeCurveDetEuler g` cancels `b * (1 - g)` and recovers the exact
symmetric relative intersection pairing `d₁ * b₂ + b₁ * d₂`. -/
@[simp]
theorem deligneAdditivePairing_relativeCurveDetEuler (g d₁ b₁ d₂ b₂ : ℤ) :
    deligneAdditivePairing (relativeCurveDetEuler g)
        (Multiplicative.ofAdd (d₁, b₁)) (Multiplicative.ofAdd (d₂, b₂)) =
      d₁ * b₂ + b₁ * d₂ := by
  rw [deligneAdditivePairing_def, ← ofAdd_add, Prod.mk_add_mk, relativeCurveDetEuler_ofAdd,
    relativeCurveDetEuler_ofAdd, relativeCurveDetEuler_ofAdd,
    show (1 : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (0, 0) from rfl,
    relativeCurveDetEuler_ofAdd]
  ring

/-- Multiplicative evaluation of `delignePairingOfDet (relativeCurveDetMult g)` as the
intersection number `d₁ * b₂ + b₁ * d₂` in `Multiplicative ℤ`. -/
@[simp]
theorem delignePairingOfDet_relativeCurveDetMult (g d₁ b₁ d₂ b₂ : ℤ) :
    delignePairingOfDet (relativeCurveDetMult g)
        (Multiplicative.ofAdd (d₁, b₁)) (Multiplicative.ofAdd (d₂, b₂)) =
      Multiplicative.ofAdd (d₁ * b₂ + b₁ * d₂) := by
  have hfn : relativeCurveDetMult g = fun x ↦ Multiplicative.ofAdd (relativeCurveDetEuler g x) :=
    funext (relativeCurveDetMult_def g)
  rw [hfn, ← ofAdd_deligneAdditivePairing, deligneAdditivePairing_relativeCurveDetEuler]

/-- **Quadraticity of the Relative Curve Determinant Functional**: for every integer genus `g`,
`relativeCurveDetMult g` satisfies `IsQuadraticDetMap`. -/
theorem isQuadraticDetMap_relativeCurveDetMult (g : ℤ) :
    IsQuadraticDetMap (relativeCurveDetMult g) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun L₁ L₂ M ↦ ?_
  obtain ⟨⟨d₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective L₁
  obtain ⟨⟨d₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective L₂
  obtain ⟨⟨d₃, b₃⟩, rfl⟩ := Multiplicative.ofAdd.surjective M
  rw [← ofAdd_add, Prod.mk_add_mk, delignePairingOfDet_relativeCurveDetMult,
    delignePairingOfDet_relativeCurveDetMult, delignePairingOfDet_relativeCurveDetMult,
    ← ofAdd_add]
  congr 1
  ring
/-- Typeclass instance of `IsQuadraticDetMap (relativeCurveDetMult g)` for every `g : ℤ`. -/
instance instIsQuadraticDetMapRelativeCurve (g : ℤ) : IsQuadraticDetMap (relativeCurveDetMult g) :=
  isQuadraticDetMap_relativeCurveDetMult g

/-- **Nontriviality of Relative Curve Deligne Intersection**: pairing the horizontal section class
`𝒪(1, 0)` with a vertical fiber class `𝒪(0, 1)` evaluates to `1 ≠ 0` for every genus `g`. -/
theorem deligneAdditivePairing_relativeCurveDetEuler_section_fiber (g : ℤ) :
    deligneAdditivePairing (relativeCurveDetEuler g)
        (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1 ∧
      deligneAdditivePairing (relativeCurveDetEuler g)
        (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) ≠ 0 := by
  rw [deligneAdditivePairing_relativeCurveDetEuler]
  norm_num

/-- `relativeCurveDetMult g` is genuinely quadratic rather than homomorphic: no group homomorphism
`φ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ` has underlying map `relativeCurveDetMult g`. -/
theorem not_exists_monoidHom_eq_relativeCurveDetMult (g : ℤ) :
    ¬ ∃ φ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ,
        (φ : Multiplicative (ℤ × ℤ) → Multiplicative ℤ) = relativeCurveDetMult g := by
  rintro ⟨φ, hφ⟩
  have h1 := delignePairingOfDet_monoidHom φ
    (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
  rw [show (φ : Multiplicative (ℤ × ℤ) → Multiplicative ℤ) = relativeCurveDetMult g from hφ,
    delignePairingOfDet_relativeCurveDetMult] at h1
  have hzero : (1 : ℤ) * 1 + 0 * 0 = 0 := Multiplicative.ofAdd.injective h1
  norm_num at hzero

/-- **Cubic Non-Quadratic Sharpness (Higher Relative Dimension Obstruction)**: the cubic Chern
functional `x ↦ x³` on `Multiplicative ℤ` does *not* satisfy `IsQuadraticDetMap`, since its third
difference at `(1, 1, 1)` equals `6 ≠ 0`. -/
theorem not_isQuadraticDetMap_cubic : ¬ IsQuadraticDetMap
        (fun x : Multiplicative ℤ ↦ Multiplicative.ofAdd (x.toAdd ^ 3)) := by
  intro hquad
  have h3 := hquad.cubic_diff_eq_one
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have h3_add := congrArg Multiplicative.toAdd h3
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at h3_add
  norm_num at h3_add
end RelativeCurveIntersectionModel

section ProjectiveLineWitnessesAndSharpness
open FiniteLocallyFreeSheaf

variable (K : Type u) [Field K]

/-- The invertible twisting bundle `𝒪_{ℙ¹_K}(n)` (`n : ℤ`) on `projectiveLine K`. -/
noncomputable def projectiveLineTwistingBundle (n : ℤ) : InvertibleSheaf (projectiveLine K) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) n,
    inferInstance⟩
/-- Definitional equation for `projectiveLineTwistingBundle`. -/
lemma projectiveLineTwistingBundle_def (n : ℤ) : projectiveLineTwistingBundle K n =
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) n,
        inferInstance⟩ := rfl

/-- The Euler degree of `projectiveLineTwistingBundle K n` on `ℙ¹_K` equals `n`. -/
@[simp]
theorem eulerDegree_projectiveLineTwistingBundle (n : ℤ) :
    (projectiveLineTwistingBundle K n).eulerDegree K = n :=
  projectiveLine.eulerDegree_twistingSheaf K n

/-- **Concrete `1`-dimensionality of `curveCohomologyDet` on `ℙ¹_K`**: for every rank `r : ℕ`,
`dim_K (curveCohomologyDet K (FixedRank.free (projectiveLine K) r)) = 1` and the determinant
module is invertible over `K`. -/
theorem finrank_and_invertible_curveCohomologyDet_projectiveLine_free (r : ℕ) :
    finrank K (curveCohomologyDet K (FixedRank.free (projectiveLine K) r)) = 1 ∧
      Module.Invertible K (curveCohomologyDet K (FixedRank.free (projectiveLine K) r)) :=
  ⟨finrank_curveCohomologyDet K _, invertible_curveCohomologyDet K _⟩

/-- **Concrete Euler characteristic of free bundles on `ℙ¹_K`**: since `g(ℙ¹_K) = 0`,
`curveCohomologyEuler K (FixedRank.free (projectiveLine K) r) = r` for every `r : ℕ`. -/
theorem curveCohomologyEuler_projectiveLine_free (r : ℕ) :
    curveCohomologyEuler K (FixedRank.free (projectiveLine K) r) = (r : ℤ) := by
  rw [curveCohomologyEuler_free K r, projectiveLine.genus_eq_zero K, Nat.cast_zero, sub_zero,
    mul_one]

/-- **Concrete Euler characteristic of `𝒪_{ℙ¹_K}(n)`**: for every `n : ℤ`, `curveCohomologyEuler K
((toFixedRankOne (projectiveLine K)).obj (projectiveLineTwistingBundle K n)) = n + 1`. -/
theorem curveCohomologyEuler_projectiveLine_twisting (n : ℤ) : curveCohomologyEuler K
        ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
          (projectiveLineTwistingBundle K n)) =
      n + 1 := by
  rw [curveCohomologyEuler_toFixedRankOne K, eulerDegree_projectiveLineTwistingBundle K n,
    projectiveLine.genus_eq_zero K, Nat.cast_zero, sub_zero]

/-- **Concrete Euler characteristic of twisted rank-`r` bundles `𝒪_{ℙ¹_K}(n)^⊕ r`**: for every `r
: ℕ` and `n : ℤ`, twisting `FixedRank.free (projectiveLine K) r` by `𝒪(n)` has Euler
characteristic `r * (n + 1)` and determinant degree `r * n`. -/
theorem curveCohomologyEuler_projectiveLine_free_twist (r : ℕ) (n : ℤ) : curveCohomologyEuler K
        ((FixedRank.free (projectiveLine K) r).twist (projectiveLineTwistingBundle K n)) =
      (r : ℤ) * (n + 1) ∧
    ((determinant (projectiveLine K) r).obj
        ((FixedRank.free (projectiveLine K) r).twist
          (projectiveLineTwistingBundle K n))).eulerDegree K =
      (r : ℤ) * n := by
  refine ⟨?_, ?_⟩
  · have hsub := curveCohomologyEuler_twist_sub K (FixedRank.free (projectiveLine K) r)
      (projectiveLineTwistingBundle K n)
    rw [curveCohomologyEuler_projectiveLine_free K r,
      eulerDegree_projectiveLineTwistingBundle K n] at hsub
    linarith
  · rw [eulerDegree_determinant_twist K,
      ← FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_free K (projectiveLine K) r,
      FixedRank.vectorBundleDegree_free, eulerDegree_projectiveLineTwistingBundle K n, zero_add]

/-- Concrete evaluation of `lineBundleClassEuler` on `[𝒪_{ℙ¹_K}(n)]`. -/
theorem lineBundleClassEuler_projectiveLine_twisting (n : ℤ) :
    lineBundleClassEuler K (LineBundleClass.mk (projectiveLineTwistingBundle K n)) = n + 1 := by
  rw [lineBundleClassEuler_mk, curveCohomologyEuler_projectiveLine_twisting]

/-- **Non-Properness Sharpness Counterexample (`𝔸¹_K`)**: the affine line `affineLine K` is smooth
of relative dimension `1` and integral, yet `𝔸¹_K ⟶ Spec K` is not proper, `H⁰(𝔸¹_K, 𝒪)` is
infinite-dimensional over `K`, and `curveCohomologyEuler K (FixedRank.free (affineLine K) 1) = 0`
(violating the proper genus-`0` formula `1 - 0 = 1` on `ℙ¹_K`). -/
theorem curveCohomologyEuler_affineLine_free_one_eq_zero :
    ¬ IsProper (affineLine K ↘ Spec (.of K)) ∧
    ¬ FiniteDimensional K (Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0) ∧
    curveCohomologyEuler K (FixedRank.free (affineLine K) 1) = 0 ∧
    curveCohomologyEuler K (FixedRank.free (affineLine K) 1) ≠
      curveCohomologyEuler K (FixedRank.free (projectiveLine K) 1) := by
  have hAff : IsAffineHom (affineLine K ↘ Spec (.of K)) :=
    inferInstanceAs (IsAffineHom (AffineSpace (ULift.{u} (Fin 1)) (Spec (.of K)) ↘ Spec (.of K)))
  let E₁ := FixedRank.free (affineLine K) 1
  let e_det_one : ((determinant (affineLine K) 1).obj E₁).obj ≅
      ((FixedRank.toInvertible (affineLine K)).obj E₁).obj :=
    (Scheme.Modules.isFiniteLocallyFree (affineLine K)).ι.mapIso
      ((determinantOneIso (affineLine K)).app E₁) ≪≫
    eqToIso (FixedRank.toInvertible_obj_obj (affineLine K) E₁).symm
  have h_toInv : ((FixedRank.toInvertible (affineLine K)).obj E₁).obj = E₁.obj.obj :=
    FixedRank.toInvertible_obj_obj (affineLine K) E₁
  let e_free_one : E₁.obj.obj ≅ (InvertibleSheaf.trivial (affineLine K)).obj :=
    eqToIso h_toInv.symm ≪≫ e_det_one.symm ≪≫
      (SheafOfModules.isInvertible (affineLine K)).ι.mapIso
        (determinantFreeIso (affineLine K) 1)
  have hH0 : finrank K (Cohomology E₁.obj.obj 0) = 0 := by
    rw [Scheme.Modules.finrank_cohomology_congr K e_free_one 0]
    exact affineLine.finrank_cohomology_zero_trivial_eq_zero K
  have _ : Subsingleton (Cohomology E₁.obj.obj 1) :=
    Scheme.Modules.subsingleton_cohomology_succ_of_isAffineHom (affineLine K ↘ Spec (.of K)) _ 0
  have hH1 : finrank K (Cohomology E₁.obj.obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hEuler0 : curveCohomologyEuler K E₁ = 0 := by
    rw [curveCohomologyEuler_def, hH0, hH1, Nat.cast_zero, sub_self]
  refine ⟨affineLine.not_isProper K, affineLine.not_finiteDimensional_cohomology_zero_trivial K,
    hEuler0, ?_⟩
  rw [hEuler0, curveCohomologyEuler_projectiveLine_free K 1, Nat.cast_one]
  exact zero_ne_one

/-- **Smoothness / Regularity Sharpness Counterexample (`Spec K[t², t³]`)**: the cuspidal cubic
coordinate ring `cuspidalCurveRing K` is an integral domain that is not integrally closed, and
`Spec K[t², t³] ⟶ Spec K` is not smooth (showing that DVR codimension-`1` stalk regularity does
not hold on singular integral curves). -/
theorem cuspidalCurve_not_smooth_and_not_integrallyClosed : IsDomain (cuspidalCurveRing K) ∧
    ¬ IsIntegrallyClosed (cuspidalCurveRing K) ∧
    ¬ Smooth (Spec (.of (cuspidalCurveRing K)) ↘ Spec (.of K)) :=
  ⟨cuspidalCurveRing.isDomain K,
    cuspidalCurveRing.not_isIntegrallyClosed K,
    cuspidalCurveRing.not_smooth K⟩
end ProjectiveLineWitnessesAndSharpness

end AlgebraicGeometry.Arakelov
