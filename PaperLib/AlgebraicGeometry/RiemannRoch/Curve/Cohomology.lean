module

public import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.AbstractLaw
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-!
# Cohomological Curve Riemann–Roch, Unconditional Clifford Bound, and Atiyah–Weil Formula

This module instantiates the abstract Curve Riemann–Roch law (`IsCurveRiemannRochLaw`) on regular
proper curves over a field `K`, establishes the unconditional Clifford inequality, proves the
Atiyah–Weil Riemann–Roch theorem for constant-rank vector bundles, and verifies positive and
non-tautology witnesses on the projective line `ℙ¹_K`:

1. **Cohomological section dimension and Euler degree**:
   Descends `dim_K H⁰(X, ℒ)` to `LineBundleClass.finrankCohomologyZero`, bundles Euler degree as
   `LineBundleClass.eulerDegreeAddHom`, and constructs the Weil canonical class
   `curveCanonicalClass` on regular proper curves over an exact constant field.
2. **Cohomological Curve Riemann–Roch and unconditional Clifford inequality**:
   Proves `isCurveRiemannRochLaw_cohomology` and unconditional Clifford bounds
   `2 dim_K H⁰(C, L) ≤ deg_Euler(L) + 2` in the range `0 ≤ deg(L) ≤ 2g - 2` (and for all special
   line bundles).
3. **Atiyah–Weil Riemann–Roch for constant-rank vector bundles**:
   Proves cohomology vanishing in degrees `n ≥ 2`, finite-dimensionality, and the Atiyah–Weil and
   twisted Atiyah–Weil Riemann–Roch formulas on `FiniteLocallyFreeSheaf.FixedRank`.
4. **Projective line `ℙ¹_K` specialization**:
   Identifies `curveCanonicalClass K (projectiveLine K) = [𝒪(-2)]` and proves both positive and
   non-tautology witnesses for `IsCurveRiemannRochLaw` on `ℙ¹_K`.

## Main declarations

- `TauCeti.AlgebraicGeometry.LineBundleClass.finrankCohomologyZero`,
  `AlgebraicGeometry.Scheme.IsCurveOver.isSeparated`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegreeAddHom`,
  `TauCeti.AlgebraicGeometry.curveCanonicalClass`,
  `TauCeti.AlgebraicGeometry.isCurveRiemannRochLaw_cohomology`.
- `InvertibleSheaf.two_mul_finrank_cohomology_zero_le_eulerDegree_add_two`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.two_mul_finrankCohomologyZero_le_eulerDegree_add_two`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.cliffordIndex_nonneg_of_eulerDegree_bounds`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.cliffordIndex_nonneg_of_isSpecialLineBundle`.
- `FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_of_two_le`,
  `FiniteLocallyFreeSheaf.FixedRank.finiteDimensional_cohomology`,
  `FiniteLocallyFreeSheaf.FixedRank.finrank_cohomology_zero_sub_one_eq_eulerCharBelow`,
  `FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_eq_vectorBundleDegree_add`,
  `FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_twist_eq_vectorBundleDegree_add`.
- `TauCeti.AlgebraicGeometry.projectiveLine.instIsIntegrallyClosedInFunctionField`,
  `TauCeti.AlgebraicGeometry.projectiveLine.curveCanonicalClass_eq_twistingSheaf_neg_two`,
  `TauCeti.AlgebraicGeometry.projectiveLine.isCurveRiemannRochLaw`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isCurveRiemannRochLaw_zero`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Order Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

noncomputable section

/-! ### Section 1: Cohomological Instantiation and Unconditional Clifford Inequality on Curves -/

namespace LineBundleClass

section CohomologyZero

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- The global-section dimension functional `h⁰_coh([ℒ]) = dim_K H⁰(X, ℒ)` on `LineBundleClass X`,
well-defined because isomorphic `𝒪_X`-modules have `K`-linearly isomorphic `0`-th cohomology. -/
def finrankCohomologyZero (L : LineBundleClass X) : ℕ :=
  lift (fun ℒ : InvertibleSheaf X ↦ finrank K (Cohomology ℒ.obj 0))
    (fun _ _ ⟨e⟩ ↦ finrank_cohomology_congr K e 0) L

/-- Definitional unfolding of `LineBundleClass.finrankCohomologyZero`. -/
lemma finrankCohomologyZero_def (L : LineBundleClass X) :
    finrankCohomologyZero K L =
      lift (fun ℒ : InvertibleSheaf X ↦ finrank K (Cohomology ℒ.obj 0))
        (fun _ _ ⟨e⟩ ↦ finrank_cohomology_congr K e 0) L :=
  rfl

/-- Evaluating `finrankCohomologyZero` on the class `[ℒ]` yields `dim_K H⁰(X, ℒ)`. -/
@[simp, grind =]
lemma finrankCohomologyZero_mk (ℒ : InvertibleSheaf X) :
    finrankCohomologyZero K (mk ℒ) = finrank K (Cohomology ℒ.obj 0) :=
  lift_mk ℒ

/-- Evaluating `finrankCohomologyZero` on the trivial class `1` yields `dim_K H⁰(X, 𝒪_X)`. -/
lemma finrankCohomologyZero_one :
    finrankCohomologyZero K (1 : LineBundleClass X) =
      finrank K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
  finrankCohomologyZero_mk K (InvertibleSheaf.trivial X)

/-- `finrankCohomologyZero` evaluates at `[ℒ]` to `dim_K Γ(X, ℒ)`. -/
lemma finrankCohomologyZero_eq_finrank_globalSections (ℒ : InvertibleSheaf X) :
    finrankCohomologyZero K (mk ℒ) = finrank K Γ(ℒ.obj, ⊤) := by
  rw [finrankCohomologyZero_mk, finrank_cohomology_zero_eq_finrank_globalSections]

end CohomologyZero

end LineBundleClass

section CurveInstances

/-- Every curve `C` over `K` is separated (proper morphisms over `Spec K` are separated). -/
theorem _root_.AlgebraicGeometry.Scheme.IsCurveOver.isSeparated (K : Type u) [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K] : C.IsSeparated :=
  ⟨by rw [← terminal.comp_from (C ↘ Spec (.of K))]; infer_instance⟩

private lemma relativeDimensionLE_one_of_isCurveOver (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K] : RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
  (relativeDimensionLE_iff_of_field _).mpr
    (by exact_mod_cast (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le)

end CurveInstances

section GeneralSchemeEulerChar

/-- For any constant-rank vector bundle `E` on a scheme `X` over `K`, `χ_{≤ 2}(X, E)` equals
`dim_K H⁰(X, E) - dim_K H¹(X, E)`. -/
theorem FiniteLocallyFreeSheaf.FixedRank.finrank_cohomology_zero_sub_one_eq_eulerCharBelow
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    (finrank K (Cohomology E.obj.obj 0) : ℤ) - (finrank K (Cohomology E.obj.obj 1) : ℤ) =
      eulerCharBelow K X E.obj.obj 2 :=
  (Scheme.Modules.eulerCharBelow_two K E.obj.obj).symm

end GeneralSchemeEulerChar

section RegularProperCurve

variable (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- On a proper integral curve `C` over `K` whose codimension-one stalks are discrete valuation
rings, `H¹(C, 𝒪_C)` is finite-dimensional over `K`, enabling `C.genus K`. -/
instance instFiniteDimensionalCohomologyOneTrivialOfIsCurveOver :
    FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
  finiteDimensional_cohomology_one_trivial_of_isProper K
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one K)

private lemma finiteDimensional_cohomology_trivial_of_isCurveOver (i : ℕ) :
    FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj i) := by
  have htriv : ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj =
      (InvertibleSheaf.trivial C).obj := ObjectProperty.ιOfLE_obj_obj _ _
  exact htriv ▸ finiteDimensional_cohomology_of_isCurveOver K
    ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).obj i

/-- The bundled Euler-characteristic degree homomorphism
`deg_Euler : Additive (LineBundleClass C) →+ ℤ` on a regular proper curve `C` over `K`. -/
def LineBundleClass.eulerDegreeAddHom : Additive (LineBundleClass C) →+ ℤ :=
  let _ : Fact (∀ y : C, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
  LineBundleClass.eulerDegreeHom K C

/-- Definitional unfolding of `LineBundleClass.eulerDegreeAddHom`. -/
lemma LineBundleClass.eulerDegreeAddHom_def :
    LineBundleClass.eulerDegreeAddHom K (C := C) =
      @LineBundleClass.eulerDegreeHom K _ C _ _
        ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩ _ _ _ :=
  rfl

/-- Evaluating `LineBundleClass.eulerDegreeAddHom K` on `a` yields `eulerDegree K a.toMul`. -/
@[simp, grind =]
lemma LineBundleClass.eulerDegreeAddHom_apply (a : Additive (LineBundleClass C)) :
    LineBundleClass.eulerDegreeAddHom K a = LineBundleClass.eulerDegree K a.toMul := by
  let _ : Fact (∀ y : C, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
  rw [LineBundleClass.eulerDegreeAddHom_def, LineBundleClass.eulerDegreeHom_apply]

variable (C) in
/-- The Weil canonical line-bundle class `κ_C ∈ Pic(C)` of a regular proper curve `C` over an exact
constant field `K`, obtained by transporting `TauCeti.canonicalClass` across
`Cl(C) ≃+ Cl(K(C))` and `Cl(C) → Pic(C)`. -/
def curveCanonicalClass [hK : IsIntegrallyClosedIn K C.functionField] : LineBundleClass C :=
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
  SchemeWeilDivisor.classGroupToLineBundleClass (Scheme.IsCurveOver.coheight_le_one (k := K))
    ((SchemeWeilDivisor.classGroupEquivFunctionField
      (Scheme.IsCurveOver.valuativeCriterion_existence K C)
      (Scheme.IsCurveOver.coheight_le_one (k := K))
      (Scheme.IsCurveOver.isFunctionField (k := K))).symm
        (TauCeti.canonicalClass (Scheme.IsCurveOver.isFunctionField (k := K)) hK))

variable (C) in
/-- Definitional unfolding of `curveCanonicalClass`. -/
lemma curveCanonicalClass_def [hK : IsIntegrallyClosedIn K C.functionField] :
    curveCanonicalClass K C =
      @SchemeWeilDivisor.classGroupToLineBundleClass C _
        (Scheme.IsCurveOver.isNoetherian K C) _
        (Scheme.IsCurveOver.coheight_le_one (k := K))
        ((@SchemeWeilDivisor.classGroupEquivFunctionField K _ C _ _ _
          (Scheme.IsCurveOver.isSeparated K C)
          (Scheme.IsCurveOver.isNoetherian K C)
          (Scheme.IsCurveOver.valuativeCriterion_existence K C)
          (Scheme.IsCurveOver.coheight_le_one (k := K))
          (Scheme.IsCurveOver.isFunctionField (k := K))).symm
            (TauCeti.canonicalClass (Scheme.IsCurveOver.isFunctionField (k := K)) hK)) :=
  rfl

/-- `curveCanonicalClass K C` is the isomorphism class of `InvertibleSheaf.canonicalBundle`. -/
lemma curveCanonicalClass_eq_mk_canonicalBundle
    [hK : IsIntegrallyClosedIn K C.functionField] :
    let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
    let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
    curveCanonicalClass K C =
      LineBundleClass.mk (InvertibleSheaf.canonicalBundle
        (Scheme.IsCurveOver.valuativeCriterion_existence K C)
        (Scheme.IsCurveOver.coheight_le_one (k := K))
        (Scheme.IsCurveOver.isFunctionField (k := K)) hK) := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
  set hex := Scheme.IsCurveOver.valuativeCriterion_existence K C
  set hdim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  set hF := Scheme.IsCurveOver.isFunctionField (k := K) (X := C)
  obtain ⟨W, hW⟩ := (Place.orderSystem hF).divisorClass_surjective (TauCeti.canonicalClass hF hK)
  rw [curveCanonicalClass_def, ← hW,
    SchemeWeilDivisor.classGroupEquivFunctionField_symm_divisorClass,
    SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass, eq_comm,
    InvertibleSheaf.mk_canonicalBundle_eq_iff]
  simpa using hW

/-- **Cohomological Curve Riemann–Roch on regular proper curves**: for any curve `C` over `K` whose
codimension-one stalks are discrete valuation rings and such that `K` is integrally closed in
`K(C)`, `(C, eulerDegreeAddHom K, finrankCohomologyZero K, curveCanonicalClass K C, C.genus K)`
satisfies `IsCurveRiemannRochLaw`. -/
theorem isCurveRiemannRochLaw_cohomology [hK : IsIntegrallyClosedIn K C.functionField] :
    IsCurveRiemannRochLaw K (LineBundleClass.eulerDegreeAddHom K)
      (LineBundleClass.finrankCohomologyZero K) (curveCanonicalClass K C) (C.genus K) := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := relativeDimensionLE_one_of_isCurveOver K C
  have _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_cohomology_trivial_of_isCurveOver K 0
  set hex := Scheme.IsCurveOver.valuativeCriterion_existence K C
  set hdim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  set hF := Scheme.IsCurveOver.isFunctionField (k := K) (X := C)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [LineBundleClass.finrankCohomologyZero_one]
    exact SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn
      hex hdim hF hK
  · intro L hdeg
    obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
    rw [LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul,
      LineBundleClass.eulerDegree_mk] at hdeg
    rw [LineBundleClass.finrankCohomologyZero_eq_finrank_globalSections]
    have _ : Subsingleton Γ(ℒ.obj, ⊤) := by
      refine subsingleton_iff_forall_eq 0 |>.mpr fun s ↦ ?_
      by_contra hs
      have h0 := ℒ.eulerDegree_nonneg_of_ne_zero K s hs
      omega
    exact Module.finrank_zero_of_subsingleton
  · intro L hdeg hne
    obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
    rw [LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul,
      LineBundleClass.eulerDegree_mk] at hdeg
    rw [LineBundleClass.finrankCohomologyZero_eq_finrank_globalSections]
    have _ : Subsingleton Γ(ℒ.obj, ⊤) := by
      refine subsingleton_iff_forall_eq 0 |>.mpr fun s ↦ ?_
      by_contra hs
      exact hne ((ℒ.eulerDegree_eq_zero_iff_of_ne_zero K s hs).mp hdeg)
    exact Module.finrank_zero_of_subsingleton
  · intro L
    obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
    let ω := InvertibleSheaf.canonicalBundle hex hdim hF hK
    have hκ : curveCanonicalClass K C = LineBundleClass.mk ω :=
      curveCanonicalClass_eq_mk_canonicalBundle K
    rw [hκ, LineBundleClass.inv_mk, ← LineBundleClass.mk_tensorProduct,
      LineBundleClass.finrankCohomologyZero_mk, LineBundleClass.finrankCohomologyZero_mk,
      LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk]
    exact InvertibleSheaf.finrank_cohomology_zero_sub_finrank_cohomology_zero_tensor_dual
      hex hdim hF hK ℒ ω rfl

/-- **Clifford's theorem for invertible sheaves on a regular proper curve**: if
`0 ≤ deg_Euler(ℒ) ≤ 2g - 2`, then `2 dim_K H⁰(C, ℒ) ≤ deg_Euler(ℒ) + 2`. -/
theorem InvertibleSheaf.two_mul_finrank_cohomology_zero_le_eulerDegree_add_two
    [hK : IsIntegrallyClosedIn K C.functionField] (ℒ : InvertibleSheaf C)
    (h0 : 0 ≤ ℒ.eulerDegree K) (hle : ℒ.eulerDegree K ≤ 2 * (C.genus K : ℤ) - 2) :
    2 * (finrank K (Cohomology ℒ.obj 0) : ℤ) ≤ ℒ.eulerDegree K + 2 := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
  set hex := Scheme.IsCurveOver.valuativeCriterion_existence K C
  set hdim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  set hF := Scheme.IsCurveOver.isFunctionField (k := K) (X := C)
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim ℒ
  have hdeg : Divisor.degree (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D) =
      ℒ.eulerDegree K := by
    rw [SchemeWeilDivisor.degree_equivFunctionFieldDivisor,
      InvertibleSheaf.eulerDegree_eq_relativeDegree K hdim e]
  have hdim0 : finrank K (Cohomology ℒ.obj 0) =
      Divisor.dim (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D) := by
    rw [finrank_cohomology_congr K e 0,
      SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim hex hdim D]
  have hgen : C.genus K = TauCeti.genus K C.functionField :=
    SchemeWeilDivisor.genus_eq_genus_functionField hex hdim hF hK
  rw [hdim0, ← hdeg]
  exact TauCeti.Divisor.two_mul_dim_le_degree_add_two hF hK
    (hdeg.symm ▸ h0) (by rw [hdeg, ← hgen]; exact hle)

/-- **Clifford's inequality on `LineBundleClass C`** in the degree range `0 ≤ deg(L) ≤ 2g - 2`:
`2 dim_K H⁰(C, L) ≤ deg_Euler(L) + 2`. -/
theorem LineBundleClass.two_mul_finrankCohomologyZero_le_eulerDegree_add_two
    [IsIntegrallyClosedIn K C.functionField] {L : LineBundleClass C}
    (h0 : 0 ≤ LineBundleClass.eulerDegree K L)
    (hle : LineBundleClass.eulerDegree K L ≤ 2 * (C.genus K : ℤ) - 2) :
    2 * (LineBundleClass.finrankCohomologyZero K L : ℤ) ≤ LineBundleClass.eulerDegree K L + 2 := by
  obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
  rw [LineBundleClass.finrankCohomologyZero_mk, LineBundleClass.eulerDegree_mk]
  exact InvertibleSheaf.two_mul_finrank_cohomology_zero_le_eulerDegree_add_two K ℒ
    (by simpa using h0) (by simpa using hle)

/-- **Nonnegativity of the cohomological Clifford index** for every `L ∈ Pic(C)` with
`0 ≤ deg_Euler(L) ≤ 2g - 2`. -/
theorem LineBundleClass.cliffordIndex_nonneg_of_eulerDegree_bounds
    [IsIntegrallyClosedIn K C.functionField] {L : LineBundleClass C}
    (h0 : 0 ≤ LineBundleClass.eulerDegree K L)
    (hle : LineBundleClass.eulerDegree K L ≤ 2 * (C.genus K : ℤ) - 2) :
    0 ≤ LineBundleClass.cliffordIndex (LineBundleClass.eulerDegreeAddHom K)
      (LineBundleClass.finrankCohomologyZero K) L := by
  rw [LineBundleClass.nonneg_cliffordIndex_iff, LineBundleClass.eulerDegreeAddHom_apply,
    toMul_ofMul]
  exact LineBundleClass.two_mul_finrankCohomologyZero_le_eulerDegree_add_two K h0 hle

/-- **Clifford's theorem for special line bundles on a regular proper curve**: every special
line-bundle class `L` has `Cliff(L) ≥ 0`. -/
theorem LineBundleClass.cliffordIndex_nonneg_of_isSpecialLineBundle
    [IsIntegrallyClosedIn K C.functionField] {L : LineBundleClass C}
    (hspec : LineBundleClass.IsSpecialLineBundle (LineBundleClass.finrankCohomologyZero K)
      (curveCanonicalClass K C) L) :
    0 ≤ LineBundleClass.cliffordIndex (LineBundleClass.eulerDegreeAddHom K)
      (LineBundleClass.finrankCohomologyZero K) L := by
  have hlaw := isCurveRiemannRochLaw_cohomology K (C := C)
  obtain ⟨h0, hle⟩ := hlaw.deg_bounds_of_isSpecialLineBundle hspec
  rw [LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul] at h0 hle
  exact LineBundleClass.cliffordIndex_nonneg_of_eulerDegree_bounds K h0 hle

/-! ### Section 2: Atiyah–Weil Riemann–Roch for Constant-Rank Vector Bundles -/

namespace FiniteLocallyFreeSheaf.FixedRank

include K in
/-- On a regular proper curve `C` over `K`, every constant-rank vector bundle `E` has vanishing
cohomology in all degrees `n ≥ 2`. -/
theorem subsingleton_cohomology_of_two_le {r : ℕ} (E : FixedRank C r) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (Cohomology E.obj.obj n) :=
  subsingleton_cohomology_of_two_le_of_isCurveOver K E.obj.obj n hn

/-- On a regular proper curve `C` over `K`, every constant-rank vector bundle `E` has
finite-dimensional cohomology over `K` in every degree `n`. -/
theorem finiteDimensional_cohomology {r : ℕ} (E : FixedRank C r) (n : ℕ) :
    FiniteDimensional K (Cohomology E.obj.obj n) :=
  finiteDimensional_cohomology_of_isCurveOver K E.obj.obj n

/-- **Atiyah–Weil Riemann–Roch for constant-rank vector bundles**: on a regular proper curve `C`
over `K` with `dim_K H⁰(C, 𝒪_C) = 1`, every finite locally free sheaf `E` of constant rank `r`
satisfies `χ_{≤ 2}(C, E) = deg_K(E) + r (1 - g)`. -/
theorem eulerCharBelow_eq_vectorBundleDegree_add {r : ℕ} (E : FixedRank C r)
    (hH0 : finrank K (Cohomology (InvertibleSheaf.trivial C).obj 0) = 1) :
    eulerCharBelow K C E.obj.obj 2 = E.vectorBundleDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [vectorBundleDegree_def,
    Scheme.Modules.eulerCharBelow_two K (InvertibleSheaf.trivial C).obj, hH0,
    Scheme.genus_def, Nat.cast_one]
  ring

/-- **Atiyah–Weil Riemann–Roch in cohomology dimensions**: when `dim_K H⁰(C, 𝒪_C) = 1`,
`dim_K H⁰(C, E) - dim_K H¹(C, E) = deg_K(E) + r (1 - g)`. -/
theorem finrank_cohomology_zero_sub_one_eq_vectorBundleDegree_add {r : ℕ} (E : FixedRank C r)
    (hH0 : finrank K (Cohomology (InvertibleSheaf.trivial C).obj 0) = 1) :
    (finrank K (Cohomology E.obj.obj 0) : ℤ) - (finrank K (Cohomology E.obj.obj 1) : ℤ) =
      E.vectorBundleDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [finrank_cohomology_zero_sub_one_eq_eulerCharBelow,
    eulerCharBelow_eq_vectorBundleDegree_add K E hH0]

/-- **Atiyah–Weil Riemann–Roch over an exact constant field**: when `K` is integrally closed in
`K(C)`, `dim_K H⁰(C, 𝒪_C) = 1` holds automatically and
`χ_{≤ 2}(C, E) = deg_K(E) + r (1 - g)`. -/
theorem eulerCharBelow_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn
    [hK : IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r) :
    eulerCharBelow K C E.obj.obj 2 = E.vectorBundleDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
  exact eulerCharBelow_eq_vectorBundleDegree_add K E
    (SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn
      (Scheme.IsCurveOver.valuativeCriterion_existence K C)
      (Scheme.IsCurveOver.coheight_le_one (k := K))
      (Scheme.IsCurveOver.isFunctionField (k := K)) hK)

/-- **Twisted Atiyah–Weil Riemann–Roch formula**: for `E : FixedRank C r` and
`ℒ : InvertibleSheaf C` when `dim_K H⁰(C, 𝒪_C) = 1`,
`χ_{≤ 2}(C, E ⊗ ℒ) = deg_K(E) + r deg_Euler(ℒ) + r (1 - g)`. -/
theorem eulerCharBelow_twist_eq_vectorBundleDegree_add {r : ℕ} (E : FixedRank C r)
    (ℒ : InvertibleSheaf C)
    (hH0 : finrank K (Cohomology (InvertibleSheaf.trivial C).obj 0) = 1) :
    eulerCharBelow K C (E.twist ℒ).obj.obj 2 =
      E.vectorBundleDegree K + (r : ℤ) * ℒ.eulerDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := relativeDimensionLE_one_of_isCurveOver K C
  have _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_cohomology_trivial_of_isCurveOver K 0
  have _ : FiniteDimensional K (Cohomology E.obj.obj 0) := finiteDimensional_cohomology K E 0
  have _ : FiniteDimensional K (Cohomology E.obj.obj 1) := finiteDimensional_cohomology K E 1
  rw [eulerCharBelow_eq_vectorBundleDegree_add K (E.twist ℒ) hH0, vectorBundleDegree_twist K E ℒ]

/-- **Twisted Atiyah–Weil Riemann–Roch over an exact constant field**: when `K` is integrally closed
in `K(C)`, `χ_{≤ 2}(C, E ⊗ ℒ) = deg_K(E) + r deg_Euler(ℒ) + r (1 - g)`. -/
theorem eulerCharBelow_twist_eq_vectorBundleDegree_add_of_isIntegrallyClosedIn
    [hK : IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r)
    (ℒ : InvertibleSheaf C) :
    eulerCharBelow K C (E.twist ℒ).obj.obj 2 =
      E.vectorBundleDegree K + (r : ℤ) * ℒ.eulerDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  let _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  let _ : C.IsSeparated := Scheme.IsCurveOver.isSeparated K C
  exact eulerCharBelow_twist_eq_vectorBundleDegree_add K E ℒ
    (SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn
      (Scheme.IsCurveOver.valuativeCriterion_existence K C)
      (Scheme.IsCurveOver.coheight_le_one (k := K))
      (Scheme.IsCurveOver.isFunctionField (k := K)) hK)

end FiniteLocallyFreeSheaf.FixedRank

end RegularProperCurve

/-! ### Section 3: Projective Line `ℙ¹_K` Specialization and Non-Tautology Witnesses -/

namespace projectiveLine

variable (K : Type u) [Field K]

/-- The base field `K` is integrally closed in the function field `K(ℙ¹_K) ≃ K(T)`. -/
instance instIsIntegrallyClosedInFunctionField :
    IsIntegrallyClosedIn K (projectiveLine K).functionField :=
  (functionFieldEquiv K).isIntegrallyClosedIn.mpr TauCeti.isIntegrallyClosedIn_ratFunc

/-- **Canonical class of `ℙ¹_K`**: the Weil canonical bundle class on `ℙ¹_K` equals `[𝒪(-2)]`. -/
theorem curveCanonicalClass_eq_twistingSheaf_neg_two :
    curveCanonicalClass K (projectiveLine K) =
      LineBundleClass.mk
        ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-2),
          inferInstance⟩ := by
  let _ : IsNoetherian (projectiveLine K) := Scheme.IsCurveOver.isNoetherian K (projectiveLine K)
  let _ : (projectiveLine K).IsSeparated := Scheme.IsCurveOver.isSeparated K (projectiveLine K)
  have hκ := curveCanonicalClass_eq_mk_canonicalBundle K (C := projectiveLine K)
  apply (picardDegreeEquiv K).injective.comp Additive.ofMul.injective
  simp only [Function.comp_apply, picardDegreeEquiv_apply, toMul_ofMul, hκ,
    LineBundleClass.eulerDegree_mk, InvertibleSheaf.eulerDegree_canonicalBundle,
    genus_eq_zero, eulerDegree_twistingSheaf]
  norm_num

/-- **Positive witness on `ℙ¹_K`**: `(ℙ¹_K, deg_Euler, h⁰_coh, [𝒪(-2)], 0)` satisfies the Curve
Riemann–Roch law unconditionally over every field `K`. -/
theorem isCurveRiemannRochLaw :
    IsCurveRiemannRochLaw K
      (LineBundleClass.eulerDegreeAddHom K (C := projectiveLine K))
      (LineBundleClass.finrankCohomologyZero K (X := projectiveLine K))
      (LineBundleClass.mk
        ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-2),
          inferInstance⟩)
      0 := by
  rw [← curveCanonicalClass_eq_twistingSheaf_neg_two K, ← genus_eq_zero K]
  exact isCurveRiemannRochLaw_cohomology K (C := projectiveLine K)

/-- **Non-tautology witness on `ℙ¹_K`**: replacing `h⁰_coh` by the zero functional `L ↦ 0` violates
the Curve Riemann–Roch law on `ℙ¹_K` for every canonical candidate `κ` and genus `g`. -/
theorem not_isCurveRiemannRochLaw_zero
    (deg : Additive (LineBundleClass (projectiveLine K)) →+ ℤ)
    (κ : LineBundleClass (projectiveLine K)) (g : ℕ) :
    ¬ IsCurveRiemannRochLaw K deg (fun _ ↦ 0) κ g := fun h ↦
  Nat.zero_ne_one h.h0_one

end projectiveLine

end

end TauCeti.AlgebraicGeometry
