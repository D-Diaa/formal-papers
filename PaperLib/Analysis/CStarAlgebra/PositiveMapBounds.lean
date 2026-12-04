module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Positive Linear Maps Between Unital C⋆-Algebras and Kraus Channels

Elementary order-theoretic and star-preservation properties of positive linear maps between
unital complex C⋆-algebras, Loewner interval preservation for unital positive maps and convex
combinations thereof, and explicit Kraus-form positive linear maps on Hilbert-space operators.

## Main declarations

- `PositiveLinearMap.map_isSelfAdjoint`: positive `ℂ`-linear maps send self-adjoint elements to
  self-adjoint elements.
- `PositiveLinearMap.map_star`: positive `ℂ`-linear maps preserve `star`.
- `PositiveLinearMap.map_smul_one_le`, `PositiveLinearMap.map_le_smul_one`,
  `PositiveLinearMap.map_loewner_interval`: unital positive linear maps preserve scalar Loewner
  bounds `m • 1 ≤ x ≤ M • 1`.
- `PositiveLinearMap.weightedSum_isSelfAdjoint`, `PositiveLinearMap.weightedSum_loewner_interval`:
  convex combinations of unital positive linear maps preserve self-adjointness and Loewner
  intervals.
- `PositiveLinearMap.cstarKrausMap`: Kraus map `x ↦ ∑ i, star (v i) * x * v i` on a unital
  C⋆-algebra.
- `PositiveLinearMap.krausMap`: Kraus map `X ↦ ∑ i, (V i).adjoint ∘L X ∘L V i` between bounded
  operators on Hilbert spaces `H` and `K`, together with unitality under
  `∑ i, (V i).adjoint ∘L V i = 1`.
-/

public section

namespace PositiveLinearMap

section CStarAlgebra

open scoped ComplexStarModule

section BasicOrder

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

omit [PartialOrder A] in
private lemma real_smul_one_eq (r : ℝ) : (r • (1 : A)) = (r : ℂ) • (1 : A) := by
  rw [← Complex.coe_smul]

/-- A unital positive linear map preserves scalar lower bounds `m • 1 ≤ x`. -/
theorem map_smul_one_le (Φ : A →ₚ[ℂ] B) (h1 : Φ 1 = 1) {m : ℝ} {x : A}
    (hm : m • (1 : A) ≤ x) : m • (1 : B) ≤ Φ x := by
  have hle : Φ (m • (1 : A)) ≤ Φ x := OrderHomClass.mono Φ hm
  rw [real_smul_one_eq (A := A), map_smul, h1, ← real_smul_one_eq (A := B)] at hle
  exact hle

/-- A unital positive linear map preserves scalar upper bounds `x ≤ M • 1`. -/
theorem map_le_smul_one (Φ : A →ₚ[ℂ] B) (h1 : Φ 1 = 1) {M : ℝ} {x : A}
    (hM : x ≤ M • (1 : A)) : Φ x ≤ M • (1 : B) := by
  have hle : Φ x ≤ Φ (M • (1 : A)) := OrderHomClass.mono Φ hM
  rw [real_smul_one_eq (A := A), map_smul, h1, ← real_smul_one_eq (A := B)] at hle
  exact hle

/-- A unital positive linear map preserves two-sided Loewner scalar intervals
`m • 1 ≤ x ≤ M • 1`. -/
theorem map_loewner_interval (Φ : A →ₚ[ℂ] B) (h1 : Φ 1 = 1) {m M : ℝ} {x : A}
    (hlo : m • (1 : A) ≤ x) (hhi : x ≤ M • (1 : A)) :
    m • (1 : B) ≤ Φ x ∧ Φ x ≤ M • (1 : B) :=
  ⟨Φ.map_smul_one_le h1 hlo, Φ.map_le_smul_one h1 hhi⟩

/-- A convex combination of unital positive linear maps preserves two-sided Loewner scalar
intervals `m • 1 ≤ x i ≤ M • 1`. -/
theorem weightedSum_loewner_interval [StarOrderedRing B] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (Φ : ι → A →ₚ[ℂ] B) (h1 : ∀ i ∈ s, Φ i 1 = 1) (x : ι → A) {m M : ℝ}
    (hx : ∀ i ∈ s, m • (1 : A) ≤ x i ∧ x i ≤ M • (1 : A)) :
    m • (1 : B) ≤ ∑ i ∈ s, w i • Φ i (x i) ∧ ∑ i ∈ s, w i • Φ i (x i) ≤ M • (1 : B) := by
  have hlo : ∑ i ∈ s, w i • (m • (1 : B)) ≤ ∑ i ∈ s, w i • Φ i (x i) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact smul_le_smul_of_nonneg_left ((Φ i).map_smul_one_le (h1 i hi) (hx i hi).1)
      (hw_nonneg i hi)
  have hhi : ∑ i ∈ s, w i • Φ i (x i) ≤ ∑ i ∈ s, w i • (M • (1 : B)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact smul_le_smul_of_nonneg_left ((Φ i).map_le_smul_one (h1 i hi) (hx i hi).2)
      (hw_nonneg i hi)
  have hsum_lo : ∑ i ∈ s, w i • (m • (1 : B)) = m • (1 : B) := by
    rw [← Finset.sum_smul, hw_sum, one_smul]
  have hsum_hi : ∑ i ∈ s, w i • (M • (1 : B)) = M • (1 : B) := by
    rw [← Finset.sum_smul, hw_sum, one_smul]
  exact ⟨hsum_lo ▸ hlo, hsum_hi ▸ hhi⟩

end BasicOrder

section StarOrder

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A positive `ℂ`-linear map between unital C⋆-algebras maps self-adjoint elements to
self-adjoint elements. -/
theorem map_isSelfAdjoint (Φ : A →ₚ[ℂ] B) {x : A} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (Φ x) := by
  have hpos : 0 ≤ Φ x⁺ := Φ.map_nonneg (CFC.posPart_nonneg x)
  have hneg : 0 ≤ Φ x⁻ := Φ.map_nonneg (CFC.negPart_nonneg x)
  have hsub : x = x⁺ - x⁻ := (CFC.posPart_sub_negPart x hx).symm
  rw [hsub, map_sub]
  exact hpos.isSelfAdjoint.sub hneg.isSelfAdjoint

/-- A positive `ℂ`-linear map between unital C⋆-algebras commutes with `star`. -/
theorem map_star (Φ : A →ₚ[ℂ] B) (x : A) : Φ (star x) = star (Φ x) := by
  have hdecomp : x = (ℜ x : A) + Complex.I • (ℑ x : A) := (realPart_add_I_smul_imaginaryPart x).symm
  have hre : IsSelfAdjoint (ℜ x : A) := (ℜ x).2
  have him : IsSelfAdjoint (ℑ x : A) := (ℑ x).2
  have h1 : IsSelfAdjoint (Φ (ℜ x : A)) := Φ.map_isSelfAdjoint hre
  have h2 : IsSelfAdjoint (Φ (ℑ x : A)) := Φ.map_isSelfAdjoint him
  calc Φ (star x)
      = Φ (star ((ℜ x : A) + Complex.I • (ℑ x : A))) := by rw [← hdecomp]
    _ = Φ ((ℜ x : A) + (-Complex.I) • (ℑ x : A)) := by
        simp [hre.star_eq, him.star_eq, star_smul]
    _ = Φ (ℜ x : A) + (-Complex.I) • Φ (ℑ x : A) := by
        rw [map_add, map_smul]
    _ = star (Φ (ℜ x : A)) + star (Complex.I • Φ (ℑ x : A)) := by
        rw [h1.star_eq, star_smul, Complex.star_def, Complex.conj_I, h2.star_eq]
    _ = star (Φ ((ℜ x : A) + Complex.I • (ℑ x : A))) := by
        rw [map_add, map_smul, star_add]
    _ = star (Φ x) := by rw [← hdecomp]

/-- A real-weighted sum of positive linear maps applied to self-adjoint operators is
self-adjoint. -/
theorem weightedSum_isSelfAdjoint {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Φ : ι → A →ₚ[ℂ] B) (x : ι → A) (hx : ∀ i ∈ s, IsSelfAdjoint (x i)) :
    IsSelfAdjoint (∑ i ∈ s, w i • Φ i (x i)) := by
  classical
  refine Finset.sum_induction _ (fun y ↦ IsSelfAdjoint y) (fun _ _ ha hb ↦ ha.add hb)
    (IsSelfAdjoint.zero B) fun i hi ↦ ?_
  rw [← Complex.coe_smul (w i) (Φ i (x i))]
  have hsmul : IsSelfAdjoint ((w i : ℂ) • Φ i (x i)) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      (Φ i |>.map_isSelfAdjoint (hx i hi)).star_eq]
  exact hsmul

end StarOrder

section CStarKraus

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Kraus conjugation map `x ↦ ∑ i ∈ s, star (v i) * x * v i` on a unital C⋆-algebra as a
positive `ℂ`-linear map. -/
noncomputable def cstarKrausMap {ι : Type*} (s : Finset ι) (v : ι → A) : A →ₚ[ℂ] A where
  toFun x := ∑ i ∈ s, star (v i) * x * v i
  map_add' x y := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  monotone' x y hxy := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact star_left_conjugate_le_conjugate hxy (v i)

/-- Evaluation formula for `PositiveLinearMap.cstarKrausMap`. -/
@[simp]
theorem cstarKrausMap_apply {ι : Type*} (s : Finset ι) (v : ι → A) (x : A) :
    cstarKrausMap s v x = ∑ i ∈ s, star (v i) * x * v i := by rfl

/-- Value of `PositiveLinearMap.cstarKrausMap` at `1`. -/
theorem cstarKrausMap_one {ι : Type*} (s : Finset ι) (v : ι → A) :
    cstarKrausMap s v 1 = ∑ i ∈ s, star (v i) * v i := by
  simp [cstarKrausMap_apply]

end CStarKraus

end CStarAlgebra

section HilbertOperators

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Kraus conjugation map `X ↦ ∑ i ∈ s, (V i).adjoint ∘L X ∘L V i` from bounded operators on
`H` to bounded operators on `K` as a positive `ℂ`-linear map. -/
noncomputable def krausMap {ι : Type*} (s : Finset ι) (V : ι → K →L[ℂ] H) :
    (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K) where
  toFun X := ∑ i ∈ s, (V i).adjoint ∘L X ∘L V i
  map_add' X Y := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      Finset.smul_sum]
  monotone' X Y hXY := by
    rw [ContinuousLinearMap.le_def] at hXY ⊢
    have hsum : ∑ i ∈ s, (V i).adjoint ∘L Y ∘L V i - ∑ i ∈ s, (V i).adjoint ∘L X ∘L V i =
        ∑ i ∈ s, (V i).adjoint ∘L (Y - X) ∘L V i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [hsum]
    refine ContinuousLinearMap.isPositive_sum s fun i _ ↦ ?_
    exact hXY.adjoint_conj (V i)

/-- Evaluation formula for `PositiveLinearMap.krausMap`. -/
@[simp]
theorem krausMap_apply {ι : Type*} (s : Finset ι) (V : ι → K →L[ℂ] H) (X : H →L[ℂ] H) :
    krausMap s V X = ∑ i ∈ s, (V i).adjoint ∘L X ∘L V i := by rfl

/-- Value of `PositiveLinearMap.krausMap` at `1`. -/
theorem krausMap_one {ι : Type*} (s : Finset ι) (V : ι → K →L[ℂ] H) :
    krausMap s V 1 = ∑ i ∈ s, (V i).adjoint ∘L V i := by
  simp [krausMap_apply, ContinuousLinearMap.one_def]

end HilbertOperators

end PositiveLinearMap
