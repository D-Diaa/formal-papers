/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Orbifold.Chart

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Concrete Effective Smooth Orbifold Chart Witnesses

Concrete effective real-analytic (`C^⊤`) orbifold charts, equivariant chart embeddings, and
immersion-sharpness counterexamples built on `PaperLib.Geometry.Orbifold.Chart`.

## Main declarations

- `PaperLib.Geometry.HalfLine`, `PaperLib.Geometry.OrbifoldChart.halfLineReflection`,
  `PaperLib.Geometry.OrbifoldChart.halfLineReflectionLinearAction`,
  `PaperLib.Geometry.OrbifoldChartEmbedding.halfLineReflectionInclusion`: an `r > 0`-parameterized
  family of `1`-dimensional reflection charts on `[0, ∞)` with isotropy group `Equiv.Perm (Fin 2)`
  acting by `x ↦ ±x` on `(-r, r)` and projecting via `x ↦ x^2` onto `[0, r^2)`.
- `PaperLib.Geometry.OrbifoldChart.halfLineRegular`,
  `PaperLib.Geometry.OrbifoldChartEmbedding.halfLineRegularToReflection`: regular-locus manifold
  charts `(0, r) ⊆ [0, ∞)` and real-analytic (`C^⊤`) equivariant embeddings into the reflection
  charts.
- `PaperLib.Geometry.OrbifoldChart.unitIntervalLeftChart`,
  `PaperLib.Geometry.OrbifoldChart.unitIntervalRightChart`,
  `PaperLib.Geometry.OrbifoldChart.unitIntervalRegularChart`,
  `PaperLib.Geometry.OrbifoldChart.unitIntervalLeftLinearAction`,
  `PaperLib.Geometry.OrbifoldChart.unitIntervalRightLinearAction`,
  `PaperLib.Geometry.OrbifoldChartEmbedding.unitIntervalRegularToLeft`,
  `PaperLib.Geometry.OrbifoldChartEmbedding.unitIntervalRegularToRight`: mirror orbifold charts on
  the closed unit interval `[0, 1]` and real-analytic (`C^⊤`) involution overlap embeddings
  `x ↦ √(1 - x²)`.
- `PaperLib.Geometry.OrbifoldChart.cubicRealChart`,
  `PaperLib.Geometry.not_exists_orbifoldChartEmbedding_cubic`: sharpness of `mfderiv_injective` via
  the cubic homeomorphism `t ↦ t^3`.

## References

- I. Satake, *On a generalization of the notion of manifold*, Proc. Nat. Acad. Sci. U.S.A. **42**
  (1956), 359–363.
- A. Adem, J. Leida, and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics **171**, Cambridge University Press, 2007, Chapter 1.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold

namespace PaperLib.Geometry

/-! ### 1. Half-Line Reflection and Regular Orbifold Charts -/

section HalfLineOrbifold

/-- The half-line `[0, ∞)` as a subspace of `ℝ`. -/
abbrev HalfLine : Type := Set.Ici (0 : ℝ)

private def coordToEucl1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ t)

private theorem continuous_eucl10 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))

private theorem continuous_coordToEucl1 : Continuous coordToEucl1 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private def coordToEucl1LM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := coordToEucl1
  map_add' _ _ := by ext i; simp [coordToEucl1]
  map_smul' _ _ := by ext i; simp [coordToEucl1]
  cont := continuous_coordToEucl1

private def eucl10LM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun x := x.ofLp 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eucl10

private def perm2ActInterval (r : ℝ) (g : Equiv.Perm (Fin 2))
    (x : ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1)))) :
    ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1))) :=
  if g = 1 then x
  else ⟨-x.1, by
    have hx : x.1.ofLp 0 ∈ Set.Ioo (-r) r := x.2
    change (-x.1).ofLp 0 ∈ Set.Ioo (-r) r
    have hneg : (-x.1).ofLp 0 = -x.1.ofLp 0 := rfl
    rw [hneg]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩

private theorem perm2ActInterval_one (r : ℝ)
    (x : ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1)))) :
    perm2ActInterval r 1 x = x := by
  simp [perm2ActInterval]

private theorem perm2_mul_eq_one_iff (g₁ g₂ : Equiv.Perm (Fin 2)) :
    (g₁ * g₂ = 1) ↔ ((g₁ = 1) ↔ (g₂ = 1)) := by
  fin_cases g₁ <;> fin_cases g₂ <;> decide

private lemma perm2_eq_of_ne_one {a b : Equiv.Perm (Fin 2)} (ha : a ≠ 1) (hb : b ≠ 1) :
    a = b := by
  revert a b ha hb
  decide

private theorem perm2ActInterval_mul (r : ℝ) (g₁ g₂ : Equiv.Perm (Fin 2))
    (x : ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1)))) :
    perm2ActInterval r (g₁ * g₂) x = perm2ActInterval r g₁ (perm2ActInterval r g₂ x) := by
  have hmul := perm2_mul_eq_one_iff g₁ g₂
  by_cases hg₁ : g₁ = 1 <;> by_cases hg₂ : g₂ = 1
  · simp [perm2ActInterval, hg₁, hg₂]
  · have hg12 : g₁ * g₂ ≠ 1 := fun h ↦ hg₂ ((hmul.mp h).mp hg₁)
    simp [perm2ActInterval, hg₁, hg₂]
  · have hg12 : g₁ * g₂ ≠ 1 := fun h ↦ hg₁ ((hmul.mp h).mpr hg₂)
    simp [perm2ActInterval, hg₁, hg₂]
  · have hg12 : g₁ * g₂ = 1 := hmul.mpr (iff_of_false hg₁ hg₂)
    ext i
    fin_cases i
    simp [perm2ActInterval, hg₁, hg₂, hg12]

@[instance_reducible]
private def instHalfLineOrbifoldMulAction (r : ℝ) :
    MulAction (Equiv.Perm (Fin 2))
      ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
        Set (EuclideanSpace ℝ (Fin 1))) where
  smul := perm2ActInterval r
  one_smul := perm2ActInterval_one r
  mul_smul := perm2ActInterval_mul r

attribute [local instance] instHalfLineOrbifoldMulAction

private theorem perm2ActInterval_faithful (r : ℝ) (hr : 0 < r) :
    FaithfulSMul (Equiv.Perm (Fin 2))
      ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
        Set (EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨fun {g₁ g₂} h ↦ ?_⟩
  let x₀Eucl : EuclideanSpace ℝ (Fin 1) := coordToEucl1 (r / 2)
  have hx₀Mem : x₀Eucl ∈ ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1))) := by
    change (r / 2 : ℝ) ∈ Set.Ioo (-r) r
    exact ⟨by linarith, by linarith⟩
  have h0 := congrArg
    (fun z : ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1))) ↦ z.1.ofLp 0)
    (h ⟨x₀Eucl, hx₀Mem⟩)
  change (perm2ActInterval r g₁ ⟨x₀Eucl, hx₀Mem⟩).1.ofLp 0 =
      (perm2ActInterval r g₂ ⟨x₀Eucl, hx₀Mem⟩).1.ofLp 0 at h0
  by_cases hg₁ : g₁ = 1 <;> by_cases hg₂ : g₂ = 1
  · exact hg₁.trans hg₂.symm
  · simp only [perm2ActInterval, ite_eq_left hg₁, ite_eq_right hg₂] at h0
    change r / 2 = -(r / 2) at h0
    linarith
  · simp only [perm2ActInterval, ite_eq_right hg₁, ite_eq_left hg₂] at h0
    change -(r / 2) = r / 2 at h0
    linarith
  · exact perm2_eq_of_ne_one hg₁ hg₂

private theorem perm2ActInterval_contMDiff (r : ℝ) (g : Equiv.Perm (Fin 2)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ⊤
      (fun x : (⟨{x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r},
          isOpen_Ioo.preimage continuous_eucl10⟩ : Opens (EuclideanSpace ℝ (Fin 1))) ↦
        (⟨(perm2ActInterval r g ⟨x.1, x.2⟩).1,
          (perm2ActInterval r g ⟨x.1, x.2⟩).2⟩ :
            (⟨{x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r},
              isOpen_Ioo.preimage continuous_eucl10⟩ : Opens (EuclideanSpace ℝ (Fin 1))))) := by
  let Uo : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨{x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r},
      isOpen_Ioo.preimage continuous_eucl10⟩
  by_cases hg : g = 1
  · have hid : (fun x : Uo ↦
        (⟨(perm2ActInterval r g ⟨x.1, x.2⟩).1,
          (perm2ActInterval r g ⟨x.1, x.2⟩).2⟩ : Uo)) = _root_.id := by
      ext1 x
      exact Subtype.ext <| by
        change (perm2ActInterval r g ⟨x.1, x.2⟩).1 = x.1
        simp [perm2ActInterval, hg]
    rw [hid]
    exact contMDiff_id
  · refine (TauCeti.ContMDiff.subtypeVal_comp_iff Uo _).mp ?_
    have hneg : (Subtype.val ∘ fun x : Uo ↦
        (⟨(perm2ActInterval r g ⟨x.1, x.2⟩).1,
          (perm2ActInterval r g ⟨x.1, x.2⟩).2⟩ : Uo)) =
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z) ∘ Subtype.val := by
      funext x
      change (perm2ActInterval r g ⟨x.1, x.2⟩).1 = -x.1
      simp [perm2ActInterval, hg]
    rw [hneg]
    exact contDiff_neg.contMDiff.comp contMDiff_subtype_val

private noncomputable def halfLineQuotientHomeomorph (r : ℝ) (hr : 0 < r) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2))
      ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
        Set (EuclideanSpace ℝ (Fin 1)))) ≃ₜ
      ({y : HalfLine | y.1 < r ^ 2} : Set HalfLine) where
  toFun :=
    Quotient.lift
      (fun x ↦
        (⟨⟨(x.1.ofLp 0) ^ 2, sq_nonneg _⟩, by
          have hx : x.1.ofLp 0 ∈ Set.Ioo (-r) r := x.2
          change (x.1.ofLp 0) ^ 2 < r ^ 2
          rw [sq_lt_sq, abs_of_pos hr]
          exact abs_lt.mpr hx⟩ : {y : HalfLine | y.1 < r ^ 2}))
      (by
        rintro x₁ x₂ ⟨g, hg⟩
        subst hg
        ext : 2
        dsimp only
        change (perm2ActInterval r g x₂).1.ofLp 0 ^ 2 = x₂.1.ofLp 0 ^ 2
        by_cases hg1 : g = 1 <;> simp [perm2ActInterval, hg1])
  invFun y :=
    Quotient.mk''
      ⟨coordToEucl1 (Real.sqrt y.1.1), by
        change Real.sqrt y.1.1 ∈ Set.Ioo (-r) r
        have hy0 : 0 ≤ y.1.1 := y.1.2
        have hyr : y.1.1 < r ^ 2 := y.2
        have hsqrt_lt : Real.sqrt y.1.1 < r := by
          have h1 : Real.sqrt y.1.1 < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt hy0 hyr
          rwa [Real.sqrt_sq hr.le] at h1
        have hsqrt_nonneg : 0 ≤ Real.sqrt y.1.1 := Real.sqrt_nonneg _
        exact ⟨by linarith, hsqrt_lt⟩⟩
  left_inv q := by
    refine Quotient.inductionOn' q fun x ↦ ?_
    have hsq : Real.sqrt ((x.1.ofLp 0) ^ 2) = |x.1.ofLp 0| := Real.sqrt_sq_eq_abs _
    rcases le_total 0 (x.1.ofLp 0) with hpos | hneg
    · refine @Quotient.sound' _ (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) _ _
        ⟨1, Subtype.ext ?_⟩
      ext i
      fin_cases i
      dsimp only
      have hsmul : ((1 : Equiv.Perm (Fin 2)) • x) = perm2ActInterval r 1 x := rfl
      rw [hsmul]
      simp [perm2ActInterval, coordToEucl1, hsq, abs_of_nonneg hpos]
    · refine @Quotient.sound' _ (MulAction.orbitRel (Equiv.Perm (Fin 2)) _) _ _
        ⟨Equiv.swap 0 1, Subtype.ext ?_⟩
      ext i
      fin_cases i
      dsimp only
      have hswap : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      have hsmul : (Equiv.swap (0 : Fin 2) 1 • x) = perm2ActInterval r (Equiv.swap 0 1) x := rfl
      rw [hsmul]
      simp [perm2ActInterval, hswap, coordToEucl1, hsq, abs_of_nonpos hneg]
  right_inv y := by
    ext
    simp [coordToEucl1, Real.sq_sqrt y.1.2]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      continuous_subtype_val)).pow 2
  continuous_invFun := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact continuous_coordToEucl1.comp
      (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_subtype_val))

private theorem halfLineQuotientHomeomorph_apply_mk (r : ℝ) (hr : 0 < r)
    (x : ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} :
      Set (EuclideanSpace ℝ (Fin 1)))) :
    ((halfLineQuotientHomeomorph r hr (Quotient.mk'' x)).1 : HalfLine) =
      ⟨(x.1.ofLp 0) ^ 2, sq_nonneg _⟩ :=
  rfl

private def negEucl1Isometry :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := (-·)
  invFun := (-·)
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' m x := (smul_neg m x).symm
  norm_map' := norm_neg

private noncomputable def perm2ReflectionLinearAction :
    Equiv.Perm (Fin 2) →* (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) where
  toFun g := if g = 1 then LinearIsometryEquiv.refl ℝ _ else negEucl1Isometry
  map_one' := by
    change (if (1 : Equiv.Perm (Fin 2)) = 1 then
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) else negEucl1Isometry) = 1
    simp only [↓reduceIte]
    rfl
  map_mul' g₁ g₂ := by
    have hmul := perm2_mul_eq_one_iff g₁ g₂
    ext x i
    change ((if g₁ * g₂ = 1 then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) else
        negEucl1Isometry) x).ofLp i =
      ((if g₁ = 1 then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) else
        negEucl1Isometry)
        ((if g₂ = 1 then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) else
          negEucl1Isometry) x)).ofLp i
    split_ifs <;> simp_all [negEucl1Isometry]

/-- Non-trivial `r > 0`-parameterized reflection orbifold chart of dimension `1` on `[0, ∞)` with
isotropy group `Equiv.Perm (Fin 2)` acting faithfully and orthogonally by reflection `x ↦ ±x` on
`(-r, r)` and projecting via `x ↦ x^2` onto `[0, r^2)`. -/
noncomputable def OrbifoldChart.halfLineReflection (r : ℝ) (hr : 0 < r) :
    OrbifoldChart HalfLine 1 where
  chartSet := {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r}
  isOpen_chartSet := isOpen_Ioo.preimage continuous_eucl10
  IsotropyGroup := Equiv.Perm (Fin 2)
  groupInst := inferInstance
  finiteGroup := inferInstance
  mulAction := instHalfLineOrbifoldMulAction r
  faithfulSMul := perm2ActInterval_faithful r hr
  contMDiff_smul := perm2ActInterval_contMDiff r
  targetSet := {y : HalfLine | y.1 < r ^ 2}
  isOpen_targetSet := isOpen_Iio.preimage continuous_subtype_val
  quotientHomeomorph := halfLineQuotientHomeomorph r hr

/-- The chart domain of `OrbifoldChart.halfLineReflection r hr` is `{x | x.ofLp 0 ∈ (-r, r)}`. -/
@[simp]
theorem OrbifoldChart.halfLineReflection_chartSet (r : ℝ) (hr : 0 < r) :
    (OrbifoldChart.halfLineReflection r hr).chartSet =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-r) r} := by
  dsimp only [OrbifoldChart.halfLineReflection]

/-- The target neighborhood of `OrbifoldChart.halfLineReflection r hr` is `{y | y.1 < r ^ 2}`. -/
@[simp]
theorem OrbifoldChart.halfLineReflection_targetSet (r : ℝ) (hr : 0 < r) :
    (OrbifoldChart.halfLineReflection r hr).targetSet = {y : HalfLine | y.1 < r ^ 2} := by
  dsimp only [OrbifoldChart.halfLineReflection]

/-- Evaluating `(OrbifoldChart.halfLineReflection r hr).proj` at `x` yields
`⟨(x.1.ofLp 0) ^ 2, _⟩`. -/
theorem OrbifoldChart.halfLineReflection_proj_apply (r : ℝ) (hr : 0 < r)
    (x : (OrbifoldChart.halfLineReflection r hr).chartSet) :
    (OrbifoldChart.halfLineReflection r hr).proj x = ⟨(x.1.ofLp 0) ^ 2, sq_nonneg _⟩ := by
  rw [OrbifoldChart.proj_apply]
  exact halfLineQuotientHomeomorph_apply_mk r hr x

/-- The isotropy group of `OrbifoldChart.halfLineReflection r hr` is nontrivial. -/
theorem OrbifoldChart.halfLineReflection_nontrivial (r : ℝ) (hr : 0 < r) :
    Nontrivial (OrbifoldChart.halfLineReflection r hr).IsotropyGroup := by
  change Nontrivial (Equiv.Perm (Fin 2))
  exact ⟨⟨Equiv.swap (0 : Fin 2) 1, 1, by decide⟩⟩

/-- Orthogonal representation of `(OrbifoldChart.halfLineReflection r hr).IsotropyGroup` on `ℝ¹`.
-/
noncomputable def OrbifoldChart.halfLineReflectionLinearAction (r : ℝ) (hr : 0 < r) :
    (OrbifoldChart.halfLineReflection r hr).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  perm2ReflectionLinearAction

/-- Compatibility of `halfLineReflectionLinearAction` with the chart action on `(-r, r)`. -/
theorem OrbifoldChart.halfLineReflectionLinearAction_apply (r : ℝ) (hr : 0 < r)
    (g : (OrbifoldChart.halfLineReflection r hr).IsotropyGroup)
    (x : (OrbifoldChart.halfLineReflection r hr).chartSet) :
    (g • x).1 = OrbifoldChart.halfLineReflectionLinearAction r hr g x.1 := by
  dsimp only [OrbifoldChart.halfLineReflection] at g x ⊢
  change (perm2ActInterval r g x).1 = perm2ReflectionLinearAction g x.1
  by_cases hg : g = 1 <;> simp [perm2ActInterval, perm2ReflectionLinearAction, negEucl1Isometry, hg]

/-- The identity isotropy element acts trivially via `halfLineReflectionLinearAction`. -/
theorem OrbifoldChart.halfLineReflectionLinearAction_one (r : ℝ) (hr : 0 < r) :
    OrbifoldChart.halfLineReflectionLinearAction r hr 1 =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) :=
  map_one (OrbifoldChart.halfLineReflectionLinearAction r hr)

/-- Any non-identity element of `(OrbifoldChart.halfLineReflection r hr).IsotropyGroup` acts as
negation via `halfLineReflectionLinearAction`. -/
theorem OrbifoldChart.halfLineReflectionLinearAction_of_ne_one (r : ℝ) (hr : 0 < r)
    {g : (OrbifoldChart.halfLineReflection r hr).IsotropyGroup} (hg : g ≠ 1)
    (x : EuclideanSpace ℝ (Fin 1)) :
    OrbifoldChart.halfLineReflectionLinearAction r hr g x = -x := by
  let g' : Equiv.Perm (Fin 2) := g
  have hg' : g' ≠ 1 := hg
  change (if g' = 1 then
    LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) else negEucl1Isometry) x = -x
  rw [ite_eq_right hg']
  rfl

private theorem halfLine_mem_of_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x.ofLp 0 ∈ Set.Ioo (-r₁) r₁) :
    x.ofLp 0 ∈ Set.Ioo (-r₂) r₂ :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Real-analytic (`C^⊤`) `Equiv.Perm (Fin 2)`-equivariant orbifold chart embedding
`(-r₁, r₁) ↪ (-r₂, r₂)` between half-line reflection orbifold charts whenever `0 < r₁ ≤ r₂`. -/
noncomputable def OrbifoldChartEmbedding.halfLineReflectionInclusion
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≤ r₂) :
    OrbifoldChartEmbedding (OrbifoldChart.halfLineReflection r₁ hr₁)
      (OrbifoldChart.halfLineReflection r₂ hr₂) where
  toFun x := ⟨x.1, halfLine_mem_of_le hr x.2⟩
  contMDiff := by
    change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ⊤
      (fun (x : (OrbifoldChart.halfLineReflection r₁ hr₁).chartOpens) ↦
        (⟨x.1, halfLine_mem_of_le hr x.2⟩ :
          (OrbifoldChart.halfLineReflection r₂ hr₂).chartOpens))
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff
      (OrbifoldChart.halfLineReflection r₂ hr₂).chartOpens _).mp contMDiff_subtype_val
  mfderiv_injective x := by
    intro v w hvw
    have hsub : (OrbifoldChart.halfLineReflection r₁ hr₁).chartOpens ≤
        (OrbifoldChart.halfLineReflection r₂ hr₂).chartOpens :=
      fun _ hx ↦ halfLine_mem_of_le hr hx
    have h1 := TauCeti.Manifold.mfderiv_inclusion_apply hsub x v
    have h2 := TauCeti.Manifold.mfderiv_inclusion_apply hsub x w
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (TopologicalSpace.Opens.inclusion hsub) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (TopologicalSpace.Opens.inclusion hsub) x w at hvw
    rw [h1, h2] at hvw
    exact hvw
  isEmbedding := IsEmbedding.inclusion (fun _ hx ↦ halfLine_mem_of_le hr hx)
  proj_apply x := by
    rw [OrbifoldChart.halfLineReflection_proj_apply, OrbifoldChart.halfLineReflection_proj_apply]
  equivariant := by
    refine ⟨MonoidHom.id _, Function.injective_id, fun g x ↦ ?_, fun h _ _ ↦ ⟨h, rfl⟩⟩
    apply Subtype.ext
    dsimp only [OrbifoldChart.halfLineReflection] at g x ⊢
    change (perm2ActInterval r₁ g x).1 = (perm2ActInterval r₂ g ⟨x.1, _⟩).1
    by_cases hg : g = 1 <;> simp [perm2ActInterval, hg]

/-- Evaluating `halfLineReflectionInclusion` at `x` preserves its underlying Euclidean vector. -/
@[simp, grind =]
theorem OrbifoldChartEmbedding.halfLineReflectionInclusion_apply
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≤ r₂)
    (x : (OrbifoldChart.halfLineReflection r₁ hr₁).chartSet) :
    (OrbifoldChartEmbedding.halfLineReflectionInclusion hr₁ hr₂ hr x).1 = x.1 := by
  rfl

private noncomputable def regularHalfLineQuotientHomeomorph (r : ℝ) (hr : 0 < r) :
    Quotient (MulAction.orbitRel PUnit.{1}
      ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) r} :
        Set (EuclideanSpace ℝ (Fin 1)))) ≃ₜ
      ({y : HalfLine | 0 < y.1 ∧ y.1 < r ^ 2} : Set HalfLine) where
  toFun :=
    Quotient.lift
      (fun x ↦
        (⟨⟨(x.1.ofLp 0) ^ 2, sq_nonneg _⟩, by
          have hx : x.1.ofLp 0 ∈ Set.Ioo (0 : ℝ) r := x.2
          refine ⟨sq_pos_of_pos hx.1, ?_⟩
          nlinarith [hx.1, hx.2]⟩ : {y : HalfLine | 0 < y.1 ∧ y.1 < r ^ 2}))
      (fun _ _ ⟨_, h⟩ ↦ by subst h; rfl)
  invFun y :=
    Quotient.mk''
      ⟨coordToEucl1 (Real.sqrt y.1.1), by
        change Real.sqrt y.1.1 ∈ Set.Ioo (0 : ℝ) r
        refine ⟨Real.sqrt_pos.mpr y.2.1, ?_⟩
        have h1 : Real.sqrt y.1.1 < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt y.1.2 y.2.2
        rwa [Real.sqrt_sq hr.le] at h1⟩
  left_inv q := Quotient.inductionOn' q fun x ↦
    @Quotient.sound' _ (MulAction.orbitRel PUnit.{1} _) _ _ <| by
      refine ⟨PUnit.unit, Subtype.ext ?_⟩
      ext i
      fin_cases i
      have hx0 : 0 ≤ x.1.ofLp 0 := le_of_lt x.2.1
      simp [coordToEucl1, Real.sqrt_sq hx0]
  right_inv y := by
    ext
    simp [coordToEucl1, Real.sq_sqrt y.1.2]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      continuous_subtype_val)).pow 2
  continuous_invFun := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact continuous_coordToEucl1.comp
      (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_subtype_val))

private theorem regularHalfLineQuotientHomeomorph_apply_mk (r : ℝ) (hr : 0 < r)
    (x : ({x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) r} :
      Set (EuclideanSpace ℝ (Fin 1)))) :
    ((regularHalfLineQuotientHomeomorph r hr (Quotient.mk'' x)).1 : HalfLine) =
      ⟨(x.1.ofLp 0) ^ 2, sq_nonneg _⟩ :=
  rfl

/-- Trivial-group manifold chart on the regular locus `(0, r^2) ⊆ [0, ∞)` modeled on `(0, r) ⊆ ℝ¹`
via `x ↦ x^2`. -/
noncomputable def OrbifoldChart.halfLineRegular (r : ℝ) (hr : 0 < r) :
    OrbifoldChart HalfLine 1 where
  chartSet := {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) r}
  isOpen_chartSet := isOpen_Ioo.preimage continuous_eucl10
  IsotropyGroup := PUnit.{1}
  groupInst := inferInstance
  finiteGroup := inferInstance
  mulAction :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  faithfulSMul := ⟨fun {a b} _ ↦ Subsingleton.elim (α := PUnit) a b⟩
  contMDiff_smul _ := contMDiff_id
  targetSet := {y : HalfLine | 0 < y.1 ∧ y.1 < r ^ 2}
  isOpen_targetSet := (isOpen_Ioi.inter isOpen_Iio).preimage continuous_subtype_val
  quotientHomeomorph := regularHalfLineQuotientHomeomorph r hr

/-- The chart domain of `OrbifoldChart.halfLineRegular r hr` is `{x | x.ofLp 0 ∈ (0, r)}`. -/
@[simp]
theorem OrbifoldChart.halfLineRegular_chartSet (r : ℝ) (hr : 0 < r) :
    (OrbifoldChart.halfLineRegular r hr).chartSet =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) r} := by
  rfl

/-- The target neighborhood of `OrbifoldChart.halfLineRegular r hr` is
`{y : HalfLine | 0 < y.1 ∧ y.1 < r ^ 2}`. -/
@[simp]
theorem OrbifoldChart.halfLineRegular_targetSet (r : ℝ) (hr : 0 < r) :
    (OrbifoldChart.halfLineRegular r hr).targetSet =
      {y : HalfLine | 0 < y.1 ∧ y.1 < r ^ 2} := by
  rfl

/-- The isotropy group of `OrbifoldChart.halfLineRegular r hr` is a subsingleton. -/
theorem OrbifoldChart.halfLineRegular_subsingleton (r : ℝ) (hr : 0 < r) :
    Subsingleton (OrbifoldChart.halfLineRegular r hr).IsotropyGroup := by
  change Subsingleton PUnit.{1}
  infer_instance

/-- Evaluating `(OrbifoldChart.halfLineRegular r hr).proj` at `x` yields `⟨(x.1.ofLp 0) ^ 2, _⟩`.
-/
theorem OrbifoldChart.halfLineRegular_proj_apply (r : ℝ) (hr : 0 < r)
    (x : (OrbifoldChart.halfLineRegular r hr).chartSet) :
    (OrbifoldChart.halfLineRegular r hr).proj x = ⟨(x.1.ofLp 0) ^ 2, sq_nonneg _⟩ := by
  rw [OrbifoldChart.proj_apply]
  exact regularHalfLineQuotientHomeomorph_apply_mk r hr x

private theorem regular_mem_reflection {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x.ofLp 0 ∈ Set.Ioo (0 : ℝ) r₁) :
    x.ofLp 0 ∈ Set.Ioo (-r₂) r₂ :=
  ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩

/-- Real-analytic (`C^⊤`) orbifold chart embedding `(0, r₁) ↪ (-r₂, r₂)` from the regular locus
chart into the `Equiv.Perm (Fin 2)` reflection orbifold chart on `[0, ∞)` whenever
`0 < r₁ ≤ r₂`. -/
noncomputable def OrbifoldChartEmbedding.halfLineRegularToReflection
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≤ r₂) :
    OrbifoldChartEmbedding (OrbifoldChart.halfLineRegular r₁ hr₁)
      (OrbifoldChart.halfLineReflection r₂ hr₂) where
  toFun x := ⟨x.1, regular_mem_reflection hr x.2⟩
  contMDiff := by
    change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ⊤
      (fun (x : (OrbifoldChart.halfLineRegular r₁ hr₁).chartOpens) ↦
        (⟨x.1, regular_mem_reflection hr x.2⟩ :
          (OrbifoldChart.halfLineReflection r₂ hr₂).chartOpens))
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff
      (OrbifoldChart.halfLineReflection r₂ hr₂).chartOpens _).mp contMDiff_subtype_val
  mfderiv_injective x := by
    intro v w hvw
    have hsub : (OrbifoldChart.halfLineRegular r₁ hr₁).chartOpens ≤
        (OrbifoldChart.halfLineReflection r₂ hr₂).chartOpens :=
      fun _ hx ↦ regular_mem_reflection hr hx
    have h1 := TauCeti.Manifold.mfderiv_inclusion_apply hsub x v
    have h2 := TauCeti.Manifold.mfderiv_inclusion_apply hsub x w
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (TopologicalSpace.Opens.inclusion hsub) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (TopologicalSpace.Opens.inclusion hsub) x w at hvw
    rw [h1, h2] at hvw
    exact hvw
  isEmbedding := IsEmbedding.inclusion (fun _ hx ↦ regular_mem_reflection hr hx)
  proj_apply x := by
    rw [OrbifoldChart.halfLineReflection_proj_apply, OrbifoldChart.halfLineRegular_proj_apply]
  equivariant := by
    refine ⟨1, ?_, fun g x ↦ ?_, fun h x hh ↦ ?_⟩
    · intro a b _
      dsimp only [OrbifoldChart.halfLineRegular] at a b
      exact Subsingleton.elim a b
    · dsimp only [OrbifoldChart.halfLineRegular, OrbifoldChart.halfLineReflection] at g x ⊢
      cases g
      apply Subtype.ext
      change x.1 = (perm2ActInterval r₂ (1 : Equiv.Perm (Fin 2)) ⟨x.1, _⟩).1
      simp [perm2ActInterval]
    · dsimp only [OrbifoldChart.halfLineRegular, OrbifoldChart.halfLineReflection] at h x hh ⊢
      by_cases hh1 : h = 1
      · exact ⟨PUnit.unit, hh1.symm⟩
      · exfalso
        have hcoord := congrArg (fun z : {y : EuclideanSpace ℝ (Fin 1) |
            y.ofLp 0 ∈ Set.Ioo (-r₂) r₂} ↦ z.1.ofLp 0) hh
        change (perm2ActInterval r₂ h ⟨x.1, regular_mem_reflection hr x.2⟩).1.ofLp 0 =
            x.1.ofLp 0 at hcoord
        simp only [perm2ActInterval, ite_eq_right hh1] at hcoord
        change -x.1.ofLp 0 = x.1.ofLp 0 at hcoord
        have hxpos : 0 < x.1.ofLp 0 := x.2.1
        linarith

/-- Evaluating `halfLineRegularToReflection` at `x` preserves its underlying Euclidean vector.
-/
@[simp, grind =]
theorem OrbifoldChartEmbedding.halfLineRegularToReflection_apply
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ ≤ r₂)
    (x : (OrbifoldChart.halfLineRegular r₁ hr₁).chartSet) :
    (OrbifoldChartEmbedding.halfLineRegularToReflection hr₁ hr₂ hr x).1 = x.1 := by
  rfl

end HalfLineOrbifold

/-! ### 2. Unit-Interval Mirror Charts and Cubic Sharpness Witness -/

section UnitIntervalOrbifold

private def halfLineLtOneToIcc :
    ({y : HalfLine | y.1 < 1 ^ 2} : Set HalfLine) ≃ₜ
      ({y : Set.Icc (0 : ℝ) 1 | y.1 < 1} : Set (Set.Icc (0 : ℝ) 1)) where
  toFun y :=
    let hy : y.1.1 < 1 := by have h := y.2; norm_num at h; exact h
    ⟨⟨y.1.1, y.1.2, le_of_lt hy⟩, hy⟩
  invFun y := ⟨⟨y.1.1, y.1.2.1⟩, by have h := y.2; change y.1.1 < 1 ^ 2; norm_num; exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      fun x ↦ by have h := x.2; norm_num at h; exact h
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      fun x ↦ by have h := x.2; change x.1.1 < 1 ^ 2; norm_num; exact h

private def iccLtOneToGtZero :
    ({y : Set.Icc (0 : ℝ) 1 | y.1 < 1} : Set (Set.Icc (0 : ℝ) 1)) ≃ₜ
      ({y : Set.Icc (0 : ℝ) 1 | 0 < y.1} : Set (Set.Icc (0 : ℝ) 1)) where
  toFun y := ⟨⟨1 - y.1.1, sub_nonneg.mpr y.1.2.2, sub_le_self 1 y.1.2.1⟩, sub_pos.mpr y.2⟩
  invFun y := ⟨⟨1 - y.1.1, sub_nonneg.mpr y.1.2.2, sub_le_self 1 y.1.2.1⟩, sub_lt_self 1 y.2⟩
  left_inv y := by ext : 2; dsimp only; ring
  right_inv y := by ext : 2; dsimp only; ring
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)) _) _
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)) _) _

private def halfLineOpenToIccOpen :
    ({y : HalfLine | 0 < y.1 ∧ y.1 < 1 ^ 2} : Set HalfLine) ≃ₜ
      ({y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < 1} : Set (Set.Icc (0 : ℝ) 1)) where
  toFun y :=
    let hy2 : y.1.1 < 1 := by have h := y.2.2; norm_num at h; exact h
    ⟨⟨y.1.1, y.1.2, le_of_lt hy2⟩, ⟨y.2.1, hy2⟩⟩
  invFun y :=
    ⟨⟨y.1.1, y.1.2.1⟩, ⟨y.2.1, by have h := y.2.2; change y.1.1 < 1 ^ 2; norm_num; exact h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      fun x ↦ ⟨x.2.1, by have h := x.2.2; norm_num at h; exact h⟩
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      fun x ↦ ⟨x.2.1, by have h := x.2.2; change x.1.1 < 1 ^ 2; norm_num; exact h⟩

/-- Non-trivial left mirror orbifold chart of dimension `1` on `[0, 1]` with isotropy group
`Equiv.Perm (Fin 2)` acting by reflection `x ↦ ±x` on `(-1, 1)` and projecting via `x ↦ x^2`
onto `[0, 1)`. -/
noncomputable def OrbifoldChart.unitIntervalLeftChart :
    OrbifoldChart (Set.Icc (0 : ℝ) 1) 1 :=
  let base := OrbifoldChart.halfLineReflection 1 zero_lt_one
  { chartSet := base.chartSet
    isOpen_chartSet := base.isOpen_chartSet
    IsotropyGroup := Equiv.Perm (Fin 2)
    groupInst := base.groupInst
    finiteGroup := base.finiteGroup
    mulAction := base.mulAction
    faithfulSMul := base.faithfulSMul
    contMDiff_smul := base.contMDiff_smul
    targetSet := {y : Set.Icc (0 : ℝ) 1 | y.1 < 1}
    isOpen_targetSet := isOpen_Iio.preimage continuous_subtype_val
    quotientHomeomorph := base.quotientHomeomorph.trans halfLineLtOneToIcc }

/-- Non-trivial right mirror orbifold chart of dimension `1` on `[0, 1]` with isotropy group
`Equiv.Perm (Fin 2)` acting by reflection `x ↦ ±x` on `(-1, 1)` and projecting via
`x ↦ 1 - x^2` onto `(0, 1]`. -/
noncomputable def OrbifoldChart.unitIntervalRightChart :
    OrbifoldChart (Set.Icc (0 : ℝ) 1) 1 :=
  let base := OrbifoldChart.halfLineReflection 1 zero_lt_one
  { chartSet := base.chartSet
    isOpen_chartSet := base.isOpen_chartSet
    IsotropyGroup := Equiv.Perm (Fin 2)
    groupInst := base.groupInst
    finiteGroup := base.finiteGroup
    mulAction := base.mulAction
    faithfulSMul := base.faithfulSMul
    contMDiff_smul := base.contMDiff_smul
    targetSet := {y : Set.Icc (0 : ℝ) 1 | 0 < y.1}
    isOpen_targetSet := isOpen_Ioi.preimage continuous_subtype_val
    quotientHomeomorph :=
      (base.quotientHomeomorph.trans halfLineLtOneToIcc).trans iccLtOneToGtZero }

/-- Trivial-group manifold chart on `(0, 1) ⊆ [0, 1]` modeled on `(0, 1) ⊆ ℝ¹` via
`x ↦ x^2`. -/
noncomputable def OrbifoldChart.unitIntervalRegularChart :
    OrbifoldChart (Set.Icc (0 : ℝ) 1) 1 :=
  let base := OrbifoldChart.halfLineRegular 1 zero_lt_one
  { chartSet := base.chartSet
    isOpen_chartSet := base.isOpen_chartSet
    IsotropyGroup := PUnit.{1}
    groupInst := base.groupInst
    finiteGroup := base.finiteGroup
    mulAction := base.mulAction
    faithfulSMul := base.faithfulSMul
    contMDiff_smul := base.contMDiff_smul
    targetSet := {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < 1}
    isOpen_targetSet := (isOpen_Ioi.inter isOpen_Iio).preimage continuous_subtype_val
    quotientHomeomorph := base.quotientHomeomorph.trans halfLineOpenToIccOpen }

/-- Evaluating `unitIntervalLeftChart.proj x` yields `(x.1.ofLp 0) ^ 2`. -/
theorem OrbifoldChart.unitIntervalLeftChart_proj_val
    (x : OrbifoldChart.unitIntervalLeftChart.chartSet) :
    (OrbifoldChart.unitIntervalLeftChart.proj x).1 = (x.1.ofLp 0) ^ 2 := by
  rw [OrbifoldChart.proj_apply]
  dsimp only [OrbifoldChart.unitIntervalLeftChart, OrbifoldChart.halfLineReflection,
    halfLineLtOneToIcc]
  exact congrArg (fun y : HalfLine ↦ y.1) (halfLineQuotientHomeomorph_apply_mk 1 zero_lt_one x)

/-- Evaluating `unitIntervalRightChart.proj x` yields `1 - (x.1.ofLp 0) ^ 2`. -/
theorem OrbifoldChart.unitIntervalRightChart_proj_val
    (x : OrbifoldChart.unitIntervalRightChart.chartSet) :
    (OrbifoldChart.unitIntervalRightChart.proj x).1 = 1 - (x.1.ofLp 0) ^ 2 := by
  rw [OrbifoldChart.proj_apply]
  dsimp only [OrbifoldChart.unitIntervalRightChart, OrbifoldChart.halfLineReflection,
    halfLineLtOneToIcc, iccLtOneToGtZero]
  have h := congrArg (fun y : HalfLine ↦ y.1) (halfLineQuotientHomeomorph_apply_mk 1 zero_lt_one x)
  change 1 - (halfLineQuotientHomeomorph 1 zero_lt_one (Quotient.mk'' x)).1.1 =
    1 - (x.1.ofLp 0) ^ 2
  rw [h]

/-- Evaluating `unitIntervalRegularChart.proj x` yields `(x.1.ofLp 0) ^ 2`. -/
theorem OrbifoldChart.unitIntervalRegularChart_proj_val
    (x : OrbifoldChart.unitIntervalRegularChart.chartSet) :
    (OrbifoldChart.unitIntervalRegularChart.proj x).1 = (x.1.ofLp 0) ^ 2 := by
  rw [OrbifoldChart.proj_apply]
  dsimp only [OrbifoldChart.unitIntervalRegularChart, OrbifoldChart.halfLineRegular]
  exact congrArg (fun y : HalfLine ↦ y.1)
    (regularHalfLineQuotientHomeomorph_apply_mk 1 zero_lt_one x)

/-- Real-analytic (`C^⊤`) orbifold chart embedding `(0, 1) ↪ (-1, 1)` from
`unitIntervalRegularChart` into `unitIntervalLeftChart`. -/
noncomputable def OrbifoldChartEmbedding.unitIntervalRegularToLeft :
    OrbifoldChartEmbedding OrbifoldChart.unitIntervalRegularChart
      OrbifoldChart.unitIntervalLeftChart :=
  let baseEmb := OrbifoldChartEmbedding.halfLineRegularToReflection zero_lt_one zero_lt_one le_rfl
  { toFun := baseEmb.toFun
    contMDiff := baseEmb.contMDiff
    mfderiv_injective := baseEmb.mfderiv_injective
    isEmbedding := baseEmb.isEmbedding
    proj_apply := fun x ↦ by
      apply Subtype.ext
      change (OrbifoldChart.unitIntervalLeftChart.proj
          ⟨x.1, regular_mem_reflection le_rfl x.2⟩).1 =
        (OrbifoldChart.unitIntervalRegularChart.proj x).1
      rw [OrbifoldChart.unitIntervalLeftChart_proj_val,
        OrbifoldChart.unitIntervalRegularChart_proj_val]
    equivariant := baseEmb.equivariant }

/-- Evaluating `unitIntervalRegularToLeft` at `x` preserves its underlying Euclidean vector. -/
@[simp, grind =]
theorem OrbifoldChartEmbedding.unitIntervalRegularToLeft_apply
    (x : OrbifoldChart.unitIntervalRegularChart.chartSet) :
    (OrbifoldChartEmbedding.unitIntervalRegularToLeft x).1 = x.1 := by
  rfl

private noncomputable def openUnitFlipFun (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  coordToEucl1LM (Real.sqrt (1 - (eucl10LM x) ^ 2))

private lemma openUnitFlipFun_mem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (OrbifoldChart.halfLineRegular 1 zero_lt_one).chartSet) :
    openUnitFlipFun x ∈ (OrbifoldChart.halfLineRegular 1 zero_lt_one).chartSet := by
  have hx' : x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 := hx
  change (coordToEucl1 (Real.sqrt (1 - (x.ofLp 0) ^ 2))).ofLp 0 ∈ Set.Ioo (0 : ℝ) 1
  change Real.sqrt (1 - (x.ofLp 0) ^ 2) ∈ Set.Ioo (0 : ℝ) 1
  have h1 : 0 < 1 - (x.ofLp 0) ^ 2 := by nlinarith [hx'.1, hx'.2]
  have h2 : 1 - (x.ofLp 0) ^ 2 < 1 := by nlinarith [hx'.1, hx'.2]
  refine ⟨Real.sqrt_pos.mpr h1, ?_⟩
  have hs := Real.sqrt_lt_sqrt h1.le h2
  rwa [Real.sqrt_one] at hs

private lemma openUnitFlipFun_involutive {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (OrbifoldChart.halfLineRegular 1 zero_lt_one).chartSet) :
    openUnitFlipFun (openUnitFlipFun x) = x := by
  ext i
  fin_cases i
  have hx' : x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 := hx
  change Real.sqrt (1 - (Real.sqrt (1 - (x.ofLp 0) ^ 2)) ^ 2) = x.ofLp 0
  rw [Real.sq_sqrt (by nlinarith [hx'.1, hx'.2])]
  have hsub : 1 - (1 - (x.ofLp 0) ^ 2) = (x.ofLp 0) ^ 2 := by ring
  rw [hsub, Real.sqrt_sq hx'.1.le]

private lemma openUnitFlipFun_contDiffAt {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (OrbifoldChart.halfLineRegular 1 zero_lt_one).chartSet) :
    ContDiffAt ℝ ⊤ openUnitFlipFun x := by
  have hx' : x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 := hx
  have hpos : 1 - (eucl10LM x) ^ 2 ≠ 0 := by
    change 1 - (x.ofLp 0) ^ 2 ≠ 0
    exact ne_of_gt (by nlinarith [hx'.1, hx'.2])
  have h1 : ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (eucl10LM z) ^ 2) x :=
    contDiffAt_const.sub ((eucl10LM.contDiff.contDiffAt).pow 2)
  have h2 : ContDiffAt ℝ ⊤
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (1 - (eucl10LM z) ^ 2)) x :=
    (Real.contDiffAt_sqrt hpos).comp x h1
  exact (coordToEucl1LM.contDiff.contDiffAt).comp x h2

private noncomputable def openUnitFlipHomeo :
    OrbifoldChart.unitIntervalRegularChart.chartSet ≃ₜ
      OrbifoldChart.unitIntervalRegularChart.chartSet where
  toFun x := ⟨openUnitFlipFun x.1, openUnitFlipFun_mem x.2⟩
  invFun x := ⟨openUnitFlipFun x.1, openUnitFlipFun_mem x.2⟩
  left_inv x := Subtype.ext (openUnitFlipFun_involutive x.2)
  right_inv x := Subtype.ext (openUnitFlipFun_involutive x.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (openUnitFlipFun_contDiffAt x.2).continuousAt.comp continuous_subtype_val.continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (openUnitFlipFun_contDiffAt x.2).continuousAt.comp continuous_subtype_val.continuousAt

/-- Real-analytic (`C^⊤`) involution orbifold chart embedding `x ↦ √(1 - x²)` from
`unitIntervalRegularChart` into `unitIntervalRightChart`. -/
noncomputable def OrbifoldChartEmbedding.unitIntervalRegularToRight :
    OrbifoldChartEmbedding OrbifoldChart.unitIntervalRegularChart
      OrbifoldChart.unitIntervalRightChart where
  toFun x := ⟨openUnitFlipFun x.1, regular_mem_reflection le_rfl (openUnitFlipFun_mem x.2)⟩
  contMDiff := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff
      OrbifoldChart.unitIntervalRightChart.chartOpens _).mp ?_
    intro x
    exact (openUnitFlipFun_contDiffAt x.2).contMDiffAt.comp x (contMDiff_subtype_val x)
  mfderiv_injective x := by
    let f_op : OrbifoldChart.unitIntervalRegularChart.chartOpens →
        OrbifoldChart.unitIntervalRightChart.chartOpens := fun y ↦
      ⟨openUnitFlipFun y.1, regular_mem_reflection le_rfl (openUnitFlipFun_mem y.2)⟩
    have hinv_nhds : (openUnitFlipFun ∘ openUnitFlipFun) =ᶠ[𝓝 x.1] _root_.id := by
      refine Filter.eventuallyEq_of_mem
        ((OrbifoldChart.halfLineRegular 1 zero_lt_one).isOpen_chartSet.mem_nhds x.2) fun w hw ↦ ?_
      exact openUnitFlipFun_involutive hw
    have hid : fderiv ℝ (openUnitFlipFun ∘ openUnitFlipFun) x.1 = ContinuousLinearMap.id ℝ _ := by
      rw [hinv_nhds.fderiv_eq, fderiv_id]
    have hdiff1 : DifferentiableAt ℝ openUnitFlipFun x.1 :=
      (openUnitFlipFun_contDiffAt x.2).differentiableAt (by simp)
    have hdiff2 : DifferentiableAt ℝ openUnitFlipFun (openUnitFlipFun x.1) :=
      (openUnitFlipFun_contDiffAt (openUnitFlipFun_mem x.2)).differentiableAt (by simp)
    rw [fderiv_comp x.1 hdiff2 hdiff1] at hid
    intro v w hvw
    have hvw1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (Subtype.val ∘ f_op) x) v =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (Subtype.val ∘ f_op) x) w := by
      rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
        TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
      exact hvw
    have hvw2 : fderiv ℝ openUnitFlipFun x.1 v = fderiv ℝ openUnitFlipFun x.1 w := by
      change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (openUnitFlipFun ∘ Subtype.val) x) v =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (openUnitFlipFun ∘ Subtype.val) x) w at hvw1
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
        TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv] at hvw1
      exact hvw1
    have hvw3 := congrArg (fderiv ℝ openUnitFlipFun (openUnitFlipFun x.1)) hvw2
    change ((fderiv ℝ openUnitFlipFun (openUnitFlipFun x.1)).comp
        (fderiv ℝ openUnitFlipFun x.1)) v =
      ((fderiv ℝ openUnitFlipFun (openUnitFlipFun x.1)).comp
        (fderiv ℝ openUnitFlipFun x.1)) w at hvw3
    rw [hid] at hvw3
    exact hvw3
  isEmbedding :=
    (IsEmbedding.inclusion (fun _ hx ↦ regular_mem_reflection le_rfl hx)).comp
      openUnitFlipHomeo.isEmbedding
  proj_apply x := by
    apply Subtype.ext
    rw [OrbifoldChart.unitIntervalRightChart_proj_val,
      OrbifoldChart.unitIntervalRegularChart_proj_val]
    have hx : x.1.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 := x.2
    change 1 - (Real.sqrt (1 - (x.1.ofLp 0) ^ 2)) ^ 2 = (x.1.ofLp 0) ^ 2
    rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    ring
  equivariant := by
    refine ⟨1, ?_, fun g x ↦ ?_, fun h x hh ↦ ?_⟩
    · intro a b _
      dsimp only [OrbifoldChart.unitIntervalRegularChart,
        OrbifoldChart.halfLineRegular] at a b
      exact Subsingleton.elim a b
    · dsimp only [OrbifoldChart.unitIntervalRegularChart,
        OrbifoldChart.halfLineRegular,
        OrbifoldChart.unitIntervalRightChart,
        OrbifoldChart.halfLineReflection] at g x ⊢
      cases g
      apply Subtype.ext
      change openUnitFlipFun x.1 =
        (perm2ActInterval 1 (1 : Equiv.Perm (Fin 2)) ⟨openUnitFlipFun x.1, _⟩).1
      simp [perm2ActInterval]
    · dsimp only [OrbifoldChart.unitIntervalRegularChart,
        OrbifoldChart.halfLineRegular,
        OrbifoldChart.unitIntervalRightChart,
        OrbifoldChart.halfLineReflection] at h x hh ⊢
      by_cases hh1 : h = 1
      · exact ⟨PUnit.unit, hh1.symm⟩
      · exfalso
        have hcoord := congrArg (fun z : {y : EuclideanSpace ℝ (Fin 1) |
            y.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1} ↦ z.1.ofLp 0) hh
        change (perm2ActInterval 1 h ⟨openUnitFlipFun x.1,
            regular_mem_reflection le_rfl (openUnitFlipFun_mem x.2)⟩).1.ofLp 0 =
          (openUnitFlipFun x.1).ofLp 0 at hcoord
        simp only [perm2ActInterval, ite_eq_right hh1] at hcoord
        change -(openUnitFlipFun x.1).ofLp 0 = (openUnitFlipFun x.1).ofLp 0 at hcoord
        have hpos : 0 < (openUnitFlipFun x.1).ofLp 0 := (openUnitFlipFun_mem x.2).1
        linarith

/-- Evaluating `unitIntervalRegularToRight` at `x` yields
`WithLp.toLp 2 (fun _ ↦ √(1 - (x.1.ofLp 0) ^ 2))`. -/
@[simp, grind =]
theorem OrbifoldChartEmbedding.unitIntervalRegularToRight_apply
    (x : OrbifoldChart.unitIntervalRegularChart.chartSet) :
    (OrbifoldChartEmbedding.unitIntervalRegularToRight x).1 =
      WithLp.toLp 2 (fun _ ↦ Real.sqrt (1 - (x.1.ofLp 0) ^ 2)) := by
  ext i
  fin_cases i
  rfl

/-- Evaluating the coordinate of `unitIntervalRegularToRight x` yields `√(1 - (x.1.ofLp 0) ^ 2)`.
-/
theorem OrbifoldChartEmbedding.unitIntervalRegularToRight_apply_ofLp
    (x : OrbifoldChart.unitIntervalRegularChart.chartSet) :
    (OrbifoldChartEmbedding.unitIntervalRegularToRight x).1.ofLp 0 =
      Real.sqrt (1 - (x.1.ofLp 0) ^ 2) := by
  rfl

private noncomputable def cubicCube (t : ℝ) : ℝ := t ^ 3

private noncomputable def cbrtReal (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))

private lemma cbrtReal_cubicCube (t : ℝ) : cbrtReal (cubicCube t) = t := by
  dsimp only [cbrtReal, cubicCube]
  by_cases ht : 0 ≤ t
  · have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
    simp only [ht3, ↓reduceIte]
    rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht]
    norm_num
  · have htlt : t < 0 := lt_of_not_ge ht
    have ht3 : ¬ 0 ≤ t ^ 3 := not_le.mpr (by nlinarith [sq_pos_of_neg htlt])
    have hneg : 0 ≤ -t := neg_nonneg.mpr htlt.le
    simp only [ht3, ↓reduceIte]
    have heq : -(t ^ 3) = (-t) ^ 3 := by ring
    rw [heq, ← Real.rpow_natCast (-t) 3, ← Real.rpow_mul hneg]
    norm_num

private lemma cubicCube_cbrtReal (y : ℝ) : cubicCube (cbrtReal y) = y := by
  dsimp only [cbrtReal, cubicCube]
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte]
    rw [← Real.rpow_natCast (y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hy]
    norm_num
  · have hylt : y < 0 := lt_of_not_ge hy
    have hneg : 0 ≤ -y := neg_nonneg.mpr hylt.le
    simp only [hy, ↓reduceIte]
    have heq : (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) := by ring
    rw [heq, ← Real.rpow_natCast ((-y) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hneg]
    norm_num

private lemma cubicCube_strictMono : StrictMono cubicCube := fun a b hab ↦ by
  dsimp only [cubicCube]
  by_cases h0 : (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
    have hb : b = 0 := by nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
    linarith
  · have hpos : 0 < (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hfact : b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + 3 / 4 * a ^ 2) := by ring
    nlinarith [mul_pos (sub_pos.mpr hab) hpos]

private noncomputable def cubicRealHomeo : ℝ ≃ₜ ℝ :=
  OrderIso.toHomeomorph
    { toFun := cubicCube
      invFun := cbrtReal
      left_inv := cbrtReal_cubicCube
      right_inv := cubicCube_cbrtReal
      map_rel_iff' := cubicCube_strictMono.le_iff_le }

private noncomputable def cubicEuclHomeo :
    (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ≃ₜ
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) where
  toFun x := ⟨coordToEucl1LM (cubicRealHomeo (eucl10LM x.1)), trivial⟩
  invFun y := ⟨coordToEucl1LM (cubicRealHomeo.symm (eucl10LM y.1)), trivial⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    exact cubicRealHomeo.left_inv (x.1.ofLp 0)
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i
    exact cubicRealHomeo.right_inv (y.1.ofLp 0)
  continuous_toFun :=
    Continuous.subtype_mk
      (coordToEucl1LM.continuous.comp
        ((cubicRealHomeo.continuous.comp eucl10LM.continuous).comp continuous_subtype_val)) _
  continuous_invFun :=
    Continuous.subtype_mk
      (coordToEucl1LM.continuous.comp
        ((cubicRealHomeo.continuous_symm.comp eucl10LM.continuous).comp continuous_subtype_val)) _

/-- Trivial-group `1`-dimensional orbifold chart on `ℝ¹` whose projection is the cubic
homeomorphism `t ↦ t^3`. -/
noncomputable def OrbifoldChart.cubicRealChart :
    OrbifoldChart (EuclideanSpace ℝ (Fin 1)) 1 where
  chartSet := Set.univ
  isOpen_chartSet := isOpen_univ
  IsotropyGroup := PUnit.{1}
  groupInst := inferInstance
  finiteGroup := inferInstance
  mulAction :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  faithfulSMul := ⟨fun {a b} _ ↦ Subsingleton.elim (α := PUnit) a b⟩
  contMDiff_smul _ := contMDiff_id
  targetSet := Set.univ
  isOpen_targetSet := isOpen_univ
  quotientHomeomorph :=
    let qh : Quotient (MulAction.orbitRel PUnit.{1}
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) ≃ₜ
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
      { toFun := Quotient.lift (fun x ↦ x) fun _ _ ⟨_, h⟩ ↦ h.symm
        invFun := Quotient.mk''
        left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
        right_inv _ := rfl
        continuous_toFun := continuous_id.quotient_lift _
        continuous_invFun := continuous_quotient_mk' }
    qh.trans cubicEuclHomeo

/-- The chart domain of `unitIntervalLeftChart` is `{x | x.ofLp 0 ∈ (-1, 1)}`. -/
@[simp]
theorem OrbifoldChart.unitIntervalLeftChart_chartSet :
    OrbifoldChart.unitIntervalLeftChart.chartSet =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1} := by
  dsimp only [OrbifoldChart.unitIntervalLeftChart, OrbifoldChart.halfLineReflection]

/-- The chart domain of `unitIntervalRightChart` is `{x | x.ofLp 0 ∈ (-1, 1)}`. -/
@[simp]
theorem OrbifoldChart.unitIntervalRightChart_chartSet :
    OrbifoldChart.unitIntervalRightChart.chartSet =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1} := by
  dsimp only [OrbifoldChart.unitIntervalRightChart, OrbifoldChart.halfLineReflection]

/-- The chart domain of `unitIntervalRegularChart` is `{x | x.ofLp 0 ∈ (0, 1)}`. -/
@[simp]
theorem OrbifoldChart.unitIntervalRegularChart_chartSet :
    OrbifoldChart.unitIntervalRegularChart.chartSet =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} := by
  dsimp only [OrbifoldChart.unitIntervalRegularChart, OrbifoldChart.halfLineRegular]

/-- The target neighborhood of `unitIntervalLeftChart` is `[0, 1)`. -/
@[simp]
theorem OrbifoldChart.unitIntervalLeftChart_targetSet :
    OrbifoldChart.unitIntervalLeftChart.targetSet =
      {y : Set.Icc (0 : ℝ) 1 | y.1 < 1} := by
  dsimp only [OrbifoldChart.unitIntervalLeftChart]

/-- The target neighborhood of `unitIntervalRightChart` is `(0, 1]`. -/
@[simp]
theorem OrbifoldChart.unitIntervalRightChart_targetSet :
    OrbifoldChart.unitIntervalRightChart.targetSet =
      {y : Set.Icc (0 : ℝ) 1 | 0 < y.1} := by
  dsimp only [OrbifoldChart.unitIntervalRightChart]

/-- The target neighborhood of `unitIntervalRegularChart` is `(0, 1)`. -/
@[simp]
theorem OrbifoldChart.unitIntervalRegularChart_targetSet :
    OrbifoldChart.unitIntervalRegularChart.targetSet =
      {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < 1} := by
  dsimp only [OrbifoldChart.unitIntervalRegularChart]

/-- The isotropy action on `unitIntervalLeftChart.chartSet` is faithful. -/
theorem OrbifoldChart.unitIntervalLeftChart_faithfulSMul :
    FaithfulSMul OrbifoldChart.unitIntervalLeftChart.IsotropyGroup
      OrbifoldChart.unitIntervalLeftChart.chartSet :=
  OrbifoldChart.unitIntervalLeftChart.faithfulSMul

/-- The isotropy action on `unitIntervalRightChart.chartSet` is faithful. -/
theorem OrbifoldChart.unitIntervalRightChart_faithfulSMul :
    FaithfulSMul OrbifoldChart.unitIntervalRightChart.IsotropyGroup
      OrbifoldChart.unitIntervalRightChart.chartSet :=
  OrbifoldChart.unitIntervalRightChart.faithfulSMul

/-- The isotropy group of `unitIntervalLeftChart` is nontrivial. -/
theorem OrbifoldChart.unitIntervalLeftChart_nontrivial :
    Nontrivial OrbifoldChart.unitIntervalLeftChart.IsotropyGroup :=
  OrbifoldChart.halfLineReflection_nontrivial 1 zero_lt_one

/-- The isotropy group of `unitIntervalRightChart` is nontrivial. -/
theorem OrbifoldChart.unitIntervalRightChart_nontrivial :
    Nontrivial OrbifoldChart.unitIntervalRightChart.IsotropyGroup :=
  OrbifoldChart.halfLineReflection_nontrivial 1 zero_lt_one

/-- The isotropy group of `unitIntervalRegularChart` is a subsingleton. -/
theorem OrbifoldChart.unitIntervalRegularChart_subsingleton :
    Subsingleton OrbifoldChart.unitIntervalRegularChart.IsotropyGroup := by
  change Subsingleton PUnit.{1}
  infer_instance

/-- Orthogonal representation of `unitIntervalLeftChart.IsotropyGroup` on `ℝ¹`. -/
noncomputable def OrbifoldChart.unitIntervalLeftLinearAction :
    OrbifoldChart.unitIntervalLeftChart.IsotropyGroup →*
      (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  OrbifoldChart.halfLineReflectionLinearAction 1 zero_lt_one

/-- Compatibility of `unitIntervalLeftLinearAction` with the chart action. -/
theorem OrbifoldChart.unitIntervalLeftLinearAction_apply
    (g : OrbifoldChart.unitIntervalLeftChart.IsotropyGroup)
    (x : OrbifoldChart.unitIntervalLeftChart.chartSet) :
    (g • x).1 = OrbifoldChart.unitIntervalLeftLinearAction g x.1 :=
  OrbifoldChart.halfLineReflectionLinearAction_apply 1 zero_lt_one g x

/-- The identity isotropy element acts trivially via `unitIntervalLeftLinearAction`. -/
theorem OrbifoldChart.unitIntervalLeftLinearAction_one :
    OrbifoldChart.unitIntervalLeftLinearAction 1 =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) :=
  OrbifoldChart.halfLineReflectionLinearAction_one 1 zero_lt_one

/-- Any non-identity element of `unitIntervalLeftChart.IsotropyGroup` acts as negation via
`unitIntervalLeftLinearAction`. -/
theorem OrbifoldChart.unitIntervalLeftLinearAction_of_ne_one
    {g : OrbifoldChart.unitIntervalLeftChart.IsotropyGroup} (hg : g ≠ 1)
    (x : EuclideanSpace ℝ (Fin 1)) :
    OrbifoldChart.unitIntervalLeftLinearAction g x = -x :=
  OrbifoldChart.halfLineReflectionLinearAction_of_ne_one 1 zero_lt_one hg x

/-- Orthogonal representation of `unitIntervalRightChart.IsotropyGroup` on `ℝ¹`. -/
noncomputable def OrbifoldChart.unitIntervalRightLinearAction :
    OrbifoldChart.unitIntervalRightChart.IsotropyGroup →*
      (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  OrbifoldChart.halfLineReflectionLinearAction 1 zero_lt_one

/-- Compatibility of `unitIntervalRightLinearAction` with the chart action. -/
theorem OrbifoldChart.unitIntervalRightLinearAction_apply
    (g : OrbifoldChart.unitIntervalRightChart.IsotropyGroup)
    (x : OrbifoldChart.unitIntervalRightChart.chartSet) :
    (g • x).1 = OrbifoldChart.unitIntervalRightLinearAction g x.1 :=
  OrbifoldChart.halfLineReflectionLinearAction_apply 1 zero_lt_one g x

/-- The identity isotropy element acts trivially via `unitIntervalRightLinearAction`. -/
theorem OrbifoldChart.unitIntervalRightLinearAction_one :
    OrbifoldChart.unitIntervalRightLinearAction 1 =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) :=
  OrbifoldChart.halfLineReflectionLinearAction_one 1 zero_lt_one

/-- Any non-identity element of `unitIntervalRightChart.IsotropyGroup` acts as negation via
`unitIntervalRightLinearAction`. -/
theorem OrbifoldChart.unitIntervalRightLinearAction_of_ne_one
    {g : OrbifoldChart.unitIntervalRightChart.IsotropyGroup} (hg : g ≠ 1)
    (x : EuclideanSpace ℝ (Fin 1)) :
    OrbifoldChart.unitIntervalRightLinearAction g x = -x :=
  OrbifoldChart.halfLineReflectionLinearAction_of_ne_one 1 zero_lt_one hg x

/-- The chart domain of `cubicRealChart` is `Set.univ`. -/
@[simp]
theorem OrbifoldChart.cubicRealChart_chartSet :
    OrbifoldChart.cubicRealChart.chartSet = Set.univ := by
  dsimp only [OrbifoldChart.cubicRealChart]

/-- The target neighborhood of `cubicRealChart` is `Set.univ`. -/
@[simp]
theorem OrbifoldChart.cubicRealChart_targetSet :
    OrbifoldChart.cubicRealChart.targetSet = Set.univ := by
  dsimp only [OrbifoldChart.cubicRealChart]

/-- The isotropy group of `cubicRealChart` is a subsingleton. -/
theorem OrbifoldChart.cubicRealChart_subsingleton :
    Subsingleton OrbifoldChart.cubicRealChart.IsotropyGroup := by
  change Subsingleton PUnit.{1}
  infer_instance

/-- Evaluating `cubicRealChart.proj x` yields `WithLp.toLp 2 (fun _ ↦ (x.1.ofLp 0) ^ 3)`. -/
theorem OrbifoldChart.cubicRealChart_proj_apply
    (x : OrbifoldChart.cubicRealChart.chartSet) :
    OrbifoldChart.cubicRealChart.proj x = WithLp.toLp 2 (fun _ ↦ (x.1.ofLp 0) ^ 3) := by
  rw [OrbifoldChart.proj_apply]
  change (cubicEuclHomeo x).1 = _
  rfl

/-- Sharpness of `mfderiv_injective` on `OrbifoldChartEmbedding`: although `t ↦ t^3` is a
real-analytic (`C^⊤`) homeomorphism intertwining `cubicRealChart.proj` and the identity chart
projection of `OrbifoldChart.ofOpenEuclidean Set.univ isOpen_univ`, no `OrbifoldChartEmbedding`
exists between them because the differential vanishes at `0`. -/
theorem not_exists_orbifoldChartEmbedding_cubic :
    ¬ Nonempty (OrbifoldChartEmbedding OrbifoldChart.cubicRealChart
      (OrbifoldChart.ofOpenEuclidean (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) isOpen_univ)) := by
  rintro ⟨f⟩
  let C₁ := OrbifoldChart.cubicRealChart
  let C₂ := OrbifoldChart.ofOpenEuclidean (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) isOpen_univ
  let f_op : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f y).1, (f y).2⟩
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ coordToEucl1LM ((eucl10LM z) ^ 3)
  have hcomp : (Subtype.val : C₂.chartOpens → EuclideanSpace ℝ (Fin 1)) ∘ f_op =
      h ∘ (Subtype.val : C₁.chartOpens → EuclideanSpace ℝ (Fin 1)) := by
    ext y i
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p.ofLp i) (f.proj_apply y)
  have hu : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hu' : HasFDerivAt (fun t : ℝ ↦ t ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using hu.hasFDerivAt
  have hh1 : HasFDerivAt ((fun t : ℝ ↦ t ^ 3) ∘ ⇑eucl10LM)
      ((0 : ℝ →L[ℝ] ℝ).comp eucl10LM) 0 :=
    hu'.comp 0 eucl10LM.hasFDerivAt
  have hh0 : HasFDerivAt h (coordToEucl1LM.comp ((0 : ℝ →L[ℝ] ℝ).comp eucl10LM)) 0 :=
    coordToEucl1LM.hasFDerivAt.comp 0 hh1
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at hh0
  have hfderiv0 : fderiv ℝ h 0 = 0 := hh0.fderiv
  let x₀ : C₁.chartOpens := ⟨0, trivial⟩
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x₀ := coordToEucl1LM 1
  have hv_ne : v ≠ 0 := by
    intro hv
    have hv0 := congrArg eucl10LM hv
    change (1 : ℝ) = 0 at hv0
    norm_num at hv0
  have heval (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x₀) :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) f_op x₀) u = 0 := by
    have h1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (Subtype.val ∘ f_op) x₀) u =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) f_op x₀) u :=
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply u
    have h2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (h ∘ Subtype.val) x₀) u =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          h (x₀ : EuclideanSpace ℝ (Fin 1))) u :=
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply u
    have h0' : (x₀ : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
    rw [hcomp] at h1
    rw [← h1, h2, h0', mfderiv_eq_fderiv, hfderiv0]
    rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rfl
  exact hv_ne (f.mfderiv_injective x₀ ((heval v).trans (heval 0).symm))

end UnitIntervalOrbifold

end PaperLib.Geometry
