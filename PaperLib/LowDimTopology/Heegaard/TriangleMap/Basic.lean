module

public import TauCeti.LowDimTopology.Heegaard.Triple

import Mathlib.Algebra.BigOperators.Field

/-!
# Corner Point Measures, Corner Counts, and Combinatorial Euler Measure

This module develops the linear combinatorial invariants on a pointed Heegaard triple region system
`T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint`:

1. **Corner neighborhoods and point measures**: four-corner neighborhoods (`cornerRegionAB`,
   `cornerRegionBC`, `cornerRegionAC`), four-corner point measures (`pointMeasureAB`,
   `pointMeasureBC`, `pointMeasureAC`) with curve-switching identities (`pointMeasureAB_apply_beta`,
   `pointMeasureBC_apply_gamma`, `pointMeasureAC_apply_gamma`), `1 / 4`-integrality, and generator
   point measures (`generatorPointMeasureAB`, `generatorPointMeasureBC`, `generatorPointMeasureAC`)
   with pairing formulas against `generatorChain`.
2. **Corner counts and Euler measure**: region corner counts `tripleCornerCount` and the
   combinatorial Euler measure `tripleEulerMeasure χ`, together with its decomposition into
   `∑ r, χ r * D r` minus the sum of all crossing point measures, evaluation on the constant
   domain `1`, and `1 / 4`-integrality.

## Main declarations

In `HeegaardTripleRegionSystem`:
- `cornerRegionAB`, `cornerRegionBC`, `cornerRegionAC`.
- `pointMeasureAB`, `pointMeasureBC`, `pointMeasureAC`, `pointMeasureAB_apply_beta`,
  `pointMeasureBC_apply_gamma`, `pointMeasureAC_apply_gamma`.
- `generatorPointMeasureAB`, `generatorPointMeasureBC`, `generatorPointMeasureAC`.
- `tripleCornerCount`, `tripleEulerMeasure`, `tripleEulerMeasure_eq_sub_sum_pointMeasure`,
  `tripleEulerMeasure_one`.
-/

@[expose] public section

open Finset TauCeti
open TauCeti.HeegaardTripleRegionSystem (IsCrossingCompatible isCrossingCompatible_iff)

namespace HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

section PointMeasure

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

private theorem crossingCompatible_sum_curveCorners {A B : Type*} {aNext : Equiv.Perm A}
    {aLeft aRight : A → Region} {bNext : Equiv.Perm B} {bLeft bRight : B → Region} {a₀ : A} {b₀ : B}
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) (D : Region → ℤ) :
    ((D (aLeft (aNext.symm a₀)) : ℚ) + D (aRight (aNext.symm a₀)) + D (aLeft a₀) + D (aRight a₀)) /
        4 =
      ((D (bLeft (bNext.symm b₀)) : ℚ) + D (bRight (bNext.symm b₀)) + D (bLeft b₀) +
        D (bRight b₀)) / 4 := by
  rcases isCrossingCompatible_iff.mp h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
    · rw [h₁, h₂, h₃, h₄]; ring

/-- The four regions with a corner at `p : PointAB` (`α ∩ β`), read along `α` at `Sum.inl p`. -/
def cornerRegionAB (p : PointAB) : Fin 4 → Region :=
  ![T.alphaLeft (T.alphaNext.symm (.inl p)), T.alphaRight (T.alphaNext.symm (.inl p)),
    T.alphaLeft (.inl p), T.alphaRight (.inl p)]

/-- The four regions with a corner at `p : PointBC` (`β ∩ γ`), read along `β` at `Sum.inr p`. -/
def cornerRegionBC (p : PointBC) : Fin 4 → Region :=
  ![T.betaLeft (T.betaNext.symm (.inr p)), T.betaRight (T.betaNext.symm (.inr p)),
    T.betaLeft (.inr p), T.betaRight (.inr p)]

/-- The four regions with a corner at `p : PointAC` (`α ∩ γ`), read along `α` at `Sum.inr p`. -/
def cornerRegionAC (p : PointAC) : Fin 4 → Region :=
  ![T.alphaLeft (T.alphaNext.symm (.inr p)), T.alphaRight (T.alphaNext.symm (.inr p)),
    T.alphaLeft (.inr p), T.alphaRight (.inr p)]

/-- Defining formula for `cornerRegionAB`. -/
theorem cornerRegionAB_def (p : PointAB) :
    cornerRegionAB T p = ![T.alphaLeft (T.alphaNext.symm (.inl p)),
      T.alphaRight (T.alphaNext.symm (.inl p)), T.alphaLeft (.inl p), T.alphaRight (.inl p)] := rfl

/-- Defining formula for `cornerRegionBC`. -/
theorem cornerRegionBC_def (p : PointBC) :
    cornerRegionBC T p = ![T.betaLeft (T.betaNext.symm (.inr p)),
      T.betaRight (T.betaNext.symm (.inr p)), T.betaLeft (.inr p), T.betaRight (.inr p)] := rfl

/-- Defining formula for `cornerRegionAC`. -/
theorem cornerRegionAC_def (p : PointAC) :
    cornerRegionAC T p = ![T.alphaLeft (T.alphaNext.symm (.inr p)),
      T.alphaRight (T.alphaNext.symm (.inr p)), T.alphaLeft (.inr p), T.alphaRight (.inr p)] := rfl

/-- Four-corner point measure at `α ∩ β` crossings, read along `α`. -/
def pointMeasureAB : (Region → ℤ) →+ PointAB → ℚ where
  toFun D p := (∑ i, (D (cornerRegionAB T p i) : ℚ)) / 4
  map_zero' := by ext; simp
  map_add' D E := by ext; simp [sum_add_distrib, add_div]

/-- Four-corner point measure at `β ∩ γ` crossings, read along `β`. -/
def pointMeasureBC : (Region → ℤ) →+ PointBC → ℚ where
  toFun D p := (∑ i, (D (cornerRegionBC T p i) : ℚ)) / 4
  map_zero' := by ext; simp
  map_add' D E := by ext; simp [sum_add_distrib, add_div]

/-- Four-corner point measure at `α ∩ γ` crossings, read along `α`. -/
def pointMeasureAC : (Region → ℤ) →+ PointAC → ℚ where
  toFun D p := (∑ i, (D (cornerRegionAC T p i) : ℚ)) / 4
  map_zero' := by ext; simp
  map_add' D E := by ext; simp [sum_add_distrib, add_div]

/-- Sum-over-corners expression for `pointMeasureAB`. -/
theorem pointMeasureAB_apply_eq_sum (D : Region → ℤ) (p : PointAB) :
    pointMeasureAB T D p = (∑ i, (D (cornerRegionAB T p i) : ℚ)) / 4 := rfl

/-- Sum-over-corners expression for `pointMeasureBC`. -/
theorem pointMeasureBC_apply_eq_sum (D : Region → ℤ) (p : PointBC) :
    pointMeasureBC T D p = (∑ i, (D (cornerRegionBC T p i) : ℚ)) / 4 := rfl

/-- Sum-over-corners expression for `pointMeasureAC`. -/
theorem pointMeasureAC_apply_eq_sum (D : Region → ℤ) (p : PointAC) :
    pointMeasureAC T D p = (∑ i, (D (cornerRegionAC T p i) : ℚ)) / 4 := rfl

/-- Explicit four-corner average formula for `pointMeasureAB` read along `α`. -/
@[simp, grind =] theorem pointMeasureAB_apply (D : Region → ℤ) (p : PointAB) :
    pointMeasureAB T D p = ((D (T.alphaLeft (T.alphaNext.symm (.inl p))) : ℚ) +
      D (T.alphaRight (T.alphaNext.symm (.inl p))) + D (T.alphaLeft (.inl p)) +
      D (T.alphaRight (.inl p))) / 4 := by
  simp [pointMeasureAB_apply_eq_sum, cornerRegionAB_def, Fin.sum_univ_four]

/-- Explicit four-corner average formula for `pointMeasureBC` read along `β`. -/
@[simp, grind =] theorem pointMeasureBC_apply (D : Region → ℤ) (p : PointBC) :
    pointMeasureBC T D p = ((D (T.betaLeft (T.betaNext.symm (.inr p))) : ℚ) +
      D (T.betaRight (T.betaNext.symm (.inr p))) + D (T.betaLeft (.inr p)) +
      D (T.betaRight (.inr p))) / 4 := by
  simp [pointMeasureBC_apply_eq_sum, cornerRegionBC_def, Fin.sum_univ_four]

/-- Explicit four-corner average formula for `pointMeasureAC` read along `α`. -/
@[simp, grind =] theorem pointMeasureAC_apply (D : Region → ℤ) (p : PointAC) :
    pointMeasureAC T D p = ((D (T.alphaLeft (T.alphaNext.symm (.inr p))) : ℚ) +
      D (T.alphaRight (T.alphaNext.symm (.inr p))) + D (T.alphaLeft (.inr p)) +
      D (T.alphaRight (.inr p))) / 4 := by
  simp [pointMeasureAC_apply_eq_sum, cornerRegionAC_def, Fin.sum_univ_four]

/-- Reading `pointMeasureAB` along the `β`-arcs at `Sum.inl p`. -/
theorem pointMeasureAB_apply_beta (D : Region → ℤ) (p : PointAB) :
    pointMeasureAB T D p = ((D (T.betaLeft (T.betaNext.symm (.inl p))) : ℚ) +
      D (T.betaRight (T.betaNext.symm (.inl p))) + D (T.betaLeft (.inl p)) +
      D (T.betaRight (.inl p))) / 4 :=
  (pointMeasureAB_apply T D p).trans <|
    crossingCompatible_sum_curveCorners (T.crossing_alphaBeta p) D

/-- Reading `pointMeasureBC` along the `γ`-arcs at `Sum.inl p`. -/
theorem pointMeasureBC_apply_gamma (D : Region → ℤ) (p : PointBC) :
    pointMeasureBC T D p = ((D (T.gammaLeft (T.gammaNext.symm (.inl p))) : ℚ) +
      D (T.gammaRight (T.gammaNext.symm (.inl p))) + D (T.gammaLeft (.inl p)) +
      D (T.gammaRight (.inl p))) / 4 :=
  (pointMeasureBC_apply T D p).trans <|
    crossingCompatible_sum_curveCorners (T.crossing_betaGamma p) D

/-- Reading `pointMeasureAC` along the `γ`-arcs at `Sum.inr p`. -/
theorem pointMeasureAC_apply_gamma (D : Region → ℤ) (p : PointAC) :
    pointMeasureAC T D p = ((D (T.gammaLeft (T.gammaNext.symm (.inr p))) : ℚ) +
      D (T.gammaRight (T.gammaNext.symm (.inr p))) + D (T.gammaLeft (.inr p)) +
      D (T.gammaRight (.inr p))) / 4 :=
  (pointMeasureAC_apply T D p).trans <|
    crossingCompatible_sum_curveCorners (T.crossing_alphaGamma p) D

/-- The point measure `pointMeasureAB` of the constant domain `1` is identically `1`. -/
@[simp] theorem pointMeasureAB_one : pointMeasureAB T 1 = 1 := by
  ext p; simp only [pointMeasureAB_apply, Pi.one_apply, Int.cast_one]; norm_num

/-- The point measure `pointMeasureBC` of the constant domain `1` is identically `1`. -/
@[simp] theorem pointMeasureBC_one : pointMeasureBC T 1 = 1 := by
  ext p; simp only [pointMeasureBC_apply, Pi.one_apply, Int.cast_one]; norm_num

/-- The point measure `pointMeasureAC` of the constant domain `1` is identically `1`. -/
@[simp] theorem pointMeasureAC_one : pointMeasureAC T 1 = 1 := by
  ext p; simp only [pointMeasureAC_apply, Pi.one_apply, Int.cast_one]; norm_num

private theorem div_four_sum_mem_zmultiples (c : Fin 4 → Region) (D : Region → ℤ) :
    (∑ i, (D (c i) : ℚ)) / 4 ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  AddSubgroup.mem_zmultiples_iff.mpr ⟨∑ i, D (c i), by
    rw [zsmul_eq_mul, div_eq_mul_inv, Int.cast_sum]⟩

/-- Each `pointMeasureAB D p` lies in `(1 / 4) ℤ`. -/
theorem pointMeasureAB_apply_mem_zmultiples_inv_four (D : Region → ℤ) (p : PointAB) :
    pointMeasureAB T D p ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  div_four_sum_mem_zmultiples (cornerRegionAB T p) D

/-- Each `pointMeasureBC D p` lies in `(1 / 4) ℤ`. -/
theorem pointMeasureBC_apply_mem_zmultiples_inv_four (D : Region → ℤ) (p : PointBC) :
    pointMeasureBC T D p ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  div_four_sum_mem_zmultiples (cornerRegionBC T p) D

/-- Each `pointMeasureAC D p` lies in `(1 / 4) ℤ`. -/
theorem pointMeasureAC_apply_mem_zmultiples_inv_four (D : Region → ℤ) (p : PointAC) :
    pointMeasureAC T D p ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  div_four_sum_mem_zmultiples (cornerRegionAC T p) D

/-- Generator point measure `n_x(D)` at a generator `x` of `(Σ, α, β)`. -/
def generatorPointMeasureAB (x : T.alphaBeta.Generator) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ i, pointMeasureAB T D (T.alphaBeta.point x i)
  map_zero' := by simp
  map_add' D E := by simp only [map_add, Pi.add_apply, sum_add_distrib]

/-- Generator point measure `n_y(D)` at a generator `y` of `(Σ, β, γ)`. -/
def generatorPointMeasureBC (y : T.betaGamma.Generator) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ i, pointMeasureBC T D (T.betaGamma.point y i)
  map_zero' := by simp
  map_add' D E := by simp only [map_add, Pi.add_apply, sum_add_distrib]

/-- Generator point measure `n_w(D)` at a generator `w` of `(Σ, α, γ)`. -/
def generatorPointMeasureAC (w : T.alphaGamma.Generator) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ i, pointMeasureAC T D (T.alphaGamma.point w i)
  map_zero' := by simp
  map_add' D E := by simp only [map_add, Pi.add_apply, sum_add_distrib]

/-- Evaluation formula for `generatorPointMeasureAB x D`. -/
@[simp, grind =] theorem generatorPointMeasureAB_apply (x : T.alphaBeta.Generator)
    (D : Region → ℤ) : generatorPointMeasureAB T x D =
      ∑ i, pointMeasureAB T D (T.alphaBeta.point x i) := rfl

/-- Evaluation formula for `generatorPointMeasureBC y D`. -/
@[simp, grind =] theorem generatorPointMeasureBC_apply (y : T.betaGamma.Generator)
    (D : Region → ℤ) : generatorPointMeasureBC T y D =
      ∑ i, pointMeasureBC T D (T.betaGamma.point y i) := rfl

/-- Evaluation formula for `generatorPointMeasureAC w D`. -/
@[simp, grind =] theorem generatorPointMeasureAC_apply (w : T.alphaGamma.Generator)
    (D : Region → ℤ) : generatorPointMeasureAC T w D =
      ∑ i, pointMeasureAC T D (T.alphaGamma.point w i) := rfl

/-- On the constant domain `1`, `generatorPointMeasureAB` equals the rank `n`. -/
theorem generatorPointMeasureAB_one (x : T.alphaBeta.Generator) :
    generatorPointMeasureAB T x 1 = n := by
  simp only [generatorPointMeasureAB_apply, pointMeasureAB_one, Pi.one_apply, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- On the constant domain `1`, `generatorPointMeasureBC` equals the rank `n`. -/
theorem generatorPointMeasureBC_one (y : T.betaGamma.Generator) :
    generatorPointMeasureBC T y 1 = n := by
  simp only [generatorPointMeasureBC_apply, pointMeasureBC_one, Pi.one_apply, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- On the constant domain `1`, `generatorPointMeasureAC` equals the rank `n`. -/
theorem generatorPointMeasureAC_one (w : T.alphaGamma.Generator) :
    generatorPointMeasureAC T w 1 = n := by
  simp only [generatorPointMeasureAC_apply, pointMeasureAC_one, Pi.one_apply, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Pairing expression for `generatorPointMeasureAB` against `generatorChain x`. -/
theorem generatorPointMeasureAB_eq_sum_generatorChain [Fintype PointAB]
    (x : T.alphaBeta.Generator) (D : Region → ℤ) :
    generatorPointMeasureAB T x D =
      ∑ q, (T.alphaBeta.generatorChain x q : ℚ) * pointMeasureAB T D q := by
  simp_rw [← zsmul_eq_mul]; exact (T.alphaBeta.sum_generatorChain_smul x (pointMeasureAB T D)).symm

/-- Pairing expression for `generatorPointMeasureBC` against `generatorChain y`. -/
theorem generatorPointMeasureBC_eq_sum_generatorChain [Fintype PointBC]
    (y : T.betaGamma.Generator) (D : Region → ℤ) :
    generatorPointMeasureBC T y D =
      ∑ q, (T.betaGamma.generatorChain y q : ℚ) * pointMeasureBC T D q := by
  simp_rw [← zsmul_eq_mul]; exact (T.betaGamma.sum_generatorChain_smul y (pointMeasureBC T D)).symm

/-- Pairing expression for `generatorPointMeasureAC` against `generatorChain w`. -/
theorem generatorPointMeasureAC_eq_sum_generatorChain [Fintype PointAC]
    (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    generatorPointMeasureAC T w D =
      ∑ q, (T.alphaGamma.generatorChain w q : ℚ) * pointMeasureAC T D q := by
  simp_rw [← zsmul_eq_mul]; exact (T.alphaGamma.sum_generatorChain_smul w (pointMeasureAC T D)).symm

/-- `generatorPointMeasureAB x D` lies in `(1 / 4) ℤ`. -/
theorem generatorPointMeasureAB_mem_zmultiples_inv_four (x : T.alphaBeta.Generator)
    (D : Region → ℤ) : generatorPointMeasureAB T x D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [generatorPointMeasureAB_apply]
  exact sum_mem fun i _ ↦ pointMeasureAB_apply_mem_zmultiples_inv_four T D (T.alphaBeta.point x i)

/-- `generatorPointMeasureBC y D` lies in `(1 / 4) ℤ`. -/
theorem generatorPointMeasureBC_mem_zmultiples_inv_four (y : T.betaGamma.Generator)
    (D : Region → ℤ) : generatorPointMeasureBC T y D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [generatorPointMeasureBC_apply]
  exact sum_mem fun i _ ↦ pointMeasureBC_apply_mem_zmultiples_inv_four T D (T.betaGamma.point y i)

/-- `generatorPointMeasureAC w D` lies in `(1 / 4) ℤ`. -/
theorem generatorPointMeasureAC_mem_zmultiples_inv_four (w : T.alphaGamma.Generator)
    (D : Region → ℤ) : generatorPointMeasureAC T w D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) := by
  rw [generatorPointMeasureAC_apply]
  exact sum_mem fun i _ ↦ pointMeasureAC_apply_mem_zmultiples_inv_four T D (T.alphaGamma.point w i)

end PointMeasure

section CornerCount

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [DecidableEq Region]

/-- Total corner count of a region `r` across all four-corner neighborhoods of crossings. -/
def tripleCornerCount (r : Region) : ℕ :=
  #{c : PointAB × Fin 4 | cornerRegionAB T c.1 c.2 = r} +
    #{c : PointBC × Fin 4 | cornerRegionBC T c.1 c.2 = r} +
    #{c : PointAC × Fin 4 | cornerRegionAC T c.1 c.2 = r}

/-- Defining formula for `tripleCornerCount`. -/
theorem tripleCornerCount_def (r : Region) :
    tripleCornerCount T r = #{c : PointAB × Fin 4 | cornerRegionAB T c.1 c.2 = r} +
      #{c : PointBC × Fin 4 | cornerRegionBC T c.1 c.2 = r} +
      #{c : PointAC × Fin 4 | cornerRegionAC T c.1 c.2 = r} := rfl

section EulerMeasure

variable [Fintype Region]

/-- Combinatorial Euler measure `e(D) = ∑_r (χ r - tripleCornerCount r / 4) * D r`. -/
def tripleEulerMeasure (χ : Region → ℤ) : (Region → ℤ) →+ ℚ where
  toFun D := ∑ r, ((χ r : ℚ) - tripleCornerCount T r / 4) * D r
  map_zero' := by simp
  map_add' D E := by simp [mul_add, sum_add_distrib]

/-- Evaluation formula for `tripleEulerMeasure χ D`. -/
@[simp, grind =] theorem tripleEulerMeasure_apply (χ : Region → ℤ) (D : Region → ℤ) :
    tripleEulerMeasure T χ D = ∑ r, ((χ r : ℚ) - tripleCornerCount T r / 4) * D r := rfl

/-- Evaluation of `tripleEulerMeasure` on an elementary region indicator `Pi.single r 1`. -/
theorem tripleEulerMeasure_single (χ : Region → ℤ) (r : Region) :
    tripleEulerMeasure T χ (Pi.single r 1) = χ r - tripleCornerCount T r / 4 := by
  simp [Pi.single_apply]

private theorem sum_card_corner_mul {P : Type*} [Fintype P] (corner : P → Fin 4 → Region)
    (D : Region → ℤ) :
    ∑ r, (#{c : P × Fin 4 | corner c.1 c.2 = r} : ℚ) / 4 * D r =
      ∑ p : P, (∑ i, (D (corner p i) : ℚ)) / 4 := by
  have hfib : ∑ r, (#{c : P × Fin 4 | corner c.1 c.2 = r} : ℚ) * D r =
      ∑ c : P × Fin 4, (D (corner c.1 c.2) : ℚ) := by
    rw [← sum_fiberwise univ (fun c : P × Fin 4 ↦ corner c.1 c.2)]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_congr rfl fun c hc ↦ by rw [(mem_filter.mp hc).2], sum_const, nsmul_eq_mul]
  rw [show ∑ r, (#{c : P × Fin 4 | corner c.1 c.2 = r} : ℚ) / 4 * D r =
      (∑ r, (#{c : P × Fin 4 | corner c.1 c.2 = r} : ℚ) * D r) / 4 by
    rw [sum_div]; exact sum_congr rfl fun r _ ↦ by ring, hfib, Fintype.sum_prod_type, sum_div]

/-- `tripleEulerMeasure` decomposes as `∑ χ(r) D(r)` minus the total point measure across all
`PointAB`, `PointBC`, and `PointAC` crossings. -/
theorem tripleEulerMeasure_eq_sub_sum_pointMeasure (χ : Region → ℤ) (D : Region → ℤ) :
    tripleEulerMeasure T χ D = ∑ r, (χ r : ℚ) * D r - ∑ p, pointMeasureAB T D p -
      ∑ p, pointMeasureBC T D p - ∑ p, pointMeasureAC T D p := by
  rw [tripleEulerMeasure_apply]
  simp only [tripleCornerCount_def, Nat.cast_add, add_div, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib, sum_card_corner_mul, ← pointMeasureAB_apply_eq_sum,
    ← pointMeasureBC_apply_eq_sum, ← pointMeasureAC_apply_eq_sum]; ring

/-- The Euler measure of the whole surface `1` equals `∑ χ(r)` minus `#PointAB + #PointBC +
#PointAC`. -/
theorem tripleEulerMeasure_one (χ : Region → ℤ) :
    tripleEulerMeasure T χ 1 =
      ∑ r, (χ r : ℚ) - (Fintype.card PointAB + Fintype.card PointBC + Fintype.card PointAC) := by
  rw [tripleEulerMeasure_eq_sub_sum_pointMeasure]; simp; ring

/-- `tripleEulerMeasure χ D` lies in `(1 / 4) ℤ`. -/
theorem tripleEulerMeasure_mem_zmultiples_inv_four (χ : Region → ℤ) (D : Region → ℤ) :
    tripleEulerMeasure T χ D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  AddSubgroup.mem_zmultiples_iff.mpr ⟨∑ r, (4 * χ r - tripleCornerCount T r) * D r, by
    rw [tripleEulerMeasure_apply, zsmul_eq_mul]; push_cast; rw [sum_mul]
    exact sum_congr rfl fun r _ ↦ by ring⟩

end EulerMeasure

end CornerCount

end HeegaardTripleRegionSystem

namespace TauCeti.HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

section CompatPointMeasure

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.cornerRegionAB]
abbrev cornerRegionAB (p : PointAB) : Fin 4 → Region :=
  _root_.HeegaardTripleRegionSystem.cornerRegionAB T p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.cornerRegionBC]
abbrev cornerRegionBC (p : PointBC) : Fin 4 → Region :=
  _root_.HeegaardTripleRegionSystem.cornerRegionBC T p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.cornerRegionAC]
abbrev cornerRegionAC (p : PointAC) : Fin 4 → Region :=
  _root_.HeegaardTripleRegionSystem.cornerRegionAC T p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.cornerRegionAB_def]
theorem cornerRegionAB_def (p : PointAB) :
    T.cornerRegionAB p = ![T.alphaLeft (T.alphaNext.symm (.inl p)),
      T.alphaRight (T.alphaNext.symm (.inl p)), T.alphaLeft (.inl p), T.alphaRight (.inl p)] :=
  _root_.HeegaardTripleRegionSystem.cornerRegionAB_def T p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.cornerRegionBC_def]
theorem cornerRegionBC_def (p : PointBC) :
    T.cornerRegionBC p = ![T.betaLeft (T.betaNext.symm (.inr p)),
      T.betaRight (T.betaNext.symm (.inr p)), T.betaLeft (.inr p), T.betaRight (.inr p)] :=
  _root_.HeegaardTripleRegionSystem.cornerRegionBC_def T p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.cornerRegionAC_def]
theorem cornerRegionAC_def (p : PointAC) :
    T.cornerRegionAC p = ![T.alphaLeft (T.alphaNext.symm (.inr p)),
      T.alphaRight (T.alphaNext.symm (.inr p)), T.alphaLeft (.inr p), T.alphaRight (.inr p)] :=
  _root_.HeegaardTripleRegionSystem.cornerRegionAC_def T p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAB]
abbrev pointMeasureAB : (Region → ℤ) →+ PointAB → ℚ :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAB T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureBC]
abbrev pointMeasureBC : (Region → ℤ) →+ PointBC → ℚ :=
  _root_.HeegaardTripleRegionSystem.pointMeasureBC T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAC]
abbrev pointMeasureAC : (Region → ℤ) →+ PointAC → ℚ :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAC T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply_eq_sum]
theorem pointMeasureAB_apply_eq_sum (D : Region → ℤ) (p : PointAB) :
    T.pointMeasureAB D p = (∑ i, (D (T.cornerRegionAB p i) : ℚ)) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply_eq_sum T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply_eq_sum]
theorem pointMeasureBC_apply_eq_sum (D : Region → ℤ) (p : PointBC) :
    T.pointMeasureBC D p = (∑ i, (D (T.cornerRegionBC p i) : ℚ)) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply_eq_sum T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply_eq_sum]
theorem pointMeasureAC_apply_eq_sum (D : Region → ℤ) (p : PointAC) :
    T.pointMeasureAC D p = (∑ i, (D (T.cornerRegionAC p i) : ℚ)) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply_eq_sum T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply]
theorem pointMeasureAB_apply (D : Region → ℤ) (p : PointAB) :
    T.pointMeasureAB D p = ((D (T.alphaLeft (T.alphaNext.symm (.inl p))) : ℚ) +
      D (T.alphaRight (T.alphaNext.symm (.inl p))) + D (T.alphaLeft (.inl p)) +
      D (T.alphaRight (.inl p))) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply]
theorem pointMeasureBC_apply (D : Region → ℤ) (p : PointBC) :
    T.pointMeasureBC D p = ((D (T.betaLeft (T.betaNext.symm (.inr p))) : ℚ) +
      D (T.betaRight (T.betaNext.symm (.inr p))) + D (T.betaLeft (.inr p)) +
      D (T.betaRight (.inr p))) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply]
theorem pointMeasureAC_apply (D : Region → ℤ) (p : PointAC) :
    T.pointMeasureAC D p = ((D (T.alphaLeft (T.alphaNext.symm (.inr p))) : ℚ) +
      D (T.alphaRight (T.alphaNext.symm (.inr p))) + D (T.alphaLeft (.inr p)) +
      D (T.alphaRight (.inr p))) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply_beta]
theorem pointMeasureAB_apply_beta (D : Region → ℤ) (p : PointAB) :
    T.pointMeasureAB D p = ((D (T.betaLeft (T.betaNext.symm (.inl p))) : ℚ) +
      D (T.betaRight (T.betaNext.symm (.inl p))) + D (T.betaLeft (.inl p)) +
      D (T.betaRight (.inl p))) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply_beta T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply_gamma]
theorem pointMeasureBC_apply_gamma (D : Region → ℤ) (p : PointBC) :
    T.pointMeasureBC D p = ((D (T.gammaLeft (T.gammaNext.symm (.inl p))) : ℚ) +
      D (T.gammaRight (T.gammaNext.symm (.inl p))) + D (T.gammaLeft (.inl p)) +
      D (T.gammaRight (.inl p))) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply_gamma T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply_gamma]
theorem pointMeasureAC_apply_gamma (D : Region → ℤ) (p : PointAC) :
    T.pointMeasureAC D p = ((D (T.gammaLeft (T.gammaNext.symm (.inr p))) : ℚ) +
      D (T.gammaRight (T.gammaNext.symm (.inr p))) + D (T.gammaLeft (.inr p)) +
      D (T.gammaRight (.inr p))) / 4 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply_gamma T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAB_one]
theorem pointMeasureAB_one : T.pointMeasureAB 1 = 1 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAB_one T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureBC_one]
theorem pointMeasureBC_one : T.pointMeasureBC 1 = 1 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureBC_one T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAC_one]
theorem pointMeasureAC_one : T.pointMeasureAC 1 = 1 :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAC_one T

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply_mem_zmultiples_inv_four]
theorem pointMeasureAB_apply_mem_zmultiples_inv_four (D : Region → ℤ) (p : PointAB) :
    T.pointMeasureAB D p ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAB_apply_mem_zmultiples_inv_four T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply_mem_zmultiples_inv_four]
theorem pointMeasureBC_apply_mem_zmultiples_inv_four (D : Region → ℤ) (p : PointBC) :
    T.pointMeasureBC D p ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.pointMeasureBC_apply_mem_zmultiples_inv_four T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply_mem_zmultiples_inv_four]
theorem pointMeasureAC_apply_mem_zmultiples_inv_four (D : Region → ℤ) (p : PointAC) :
    T.pointMeasureAC D p ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.pointMeasureAC_apply_mem_zmultiples_inv_four T D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB]
abbrev generatorPointMeasureAB (x : T.alphaBeta.Generator) : (Region → ℤ) →+ ℚ :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB T x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC]
abbrev generatorPointMeasureBC (y : T.betaGamma.Generator) : (Region → ℤ) →+ ℚ :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC T y

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC]
abbrev generatorPointMeasureAC (w : T.alphaGamma.Generator) : (Region → ℤ) →+ ℚ :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC T w

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_apply]
theorem generatorPointMeasureAB_apply (x : T.alphaBeta.Generator) (D : Region → ℤ) :
    T.generatorPointMeasureAB x D = ∑ i, T.pointMeasureAB D (T.alphaBeta.point x i) :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_apply T x D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_apply]
theorem generatorPointMeasureBC_apply (y : T.betaGamma.Generator) (D : Region → ℤ) :
    T.generatorPointMeasureBC y D = ∑ i, T.pointMeasureBC D (T.betaGamma.point y i) :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_apply T y D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_apply]
theorem generatorPointMeasureAC_apply (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    T.generatorPointMeasureAC w D = ∑ i, T.pointMeasureAC D (T.alphaGamma.point w i) :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_apply T w D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_one]
theorem generatorPointMeasureAB_one (x : T.alphaBeta.Generator) :
    T.generatorPointMeasureAB x 1 = n :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_one T x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_one]
theorem generatorPointMeasureBC_one (y : T.betaGamma.Generator) :
    T.generatorPointMeasureBC y 1 = n :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_one T y

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_one]
theorem generatorPointMeasureAC_one (w : T.alphaGamma.Generator) :
    T.generatorPointMeasureAC w 1 = n :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_one T w

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_eq_sum_generatorChain]
theorem generatorPointMeasureAB_eq_sum_generatorChain [Fintype PointAB]
    (x : T.alphaBeta.Generator) (D : Region → ℤ) :
    T.generatorPointMeasureAB x D =
      ∑ q, (T.alphaBeta.generatorChain x q : ℚ) * T.pointMeasureAB D q :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_eq_sum_generatorChain T x D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_eq_sum_generatorChain]
theorem generatorPointMeasureBC_eq_sum_generatorChain [Fintype PointBC]
    (y : T.betaGamma.Generator) (D : Region → ℤ) :
    T.generatorPointMeasureBC y D =
      ∑ q, (T.betaGamma.generatorChain y q : ℚ) * T.pointMeasureBC D q :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_eq_sum_generatorChain T y D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_eq_sum_generatorChain]
theorem generatorPointMeasureAC_eq_sum_generatorChain [Fintype PointAC]
    (w : T.alphaGamma.Generator) (D : Region → ℤ) :
    T.generatorPointMeasureAC w D =
      ∑ q, (T.alphaGamma.generatorChain w q : ℚ) * T.pointMeasureAC D q :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_eq_sum_generatorChain T w D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_mem_zmultiples_inv_four]
theorem generatorPointMeasureAB_mem_zmultiples_inv_four (x : T.alphaBeta.Generator)
    (D : Region → ℤ) : T.generatorPointMeasureAB x D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAB_mem_zmultiples_inv_four T x D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_mem_zmultiples_inv_four]
theorem generatorPointMeasureBC_mem_zmultiples_inv_four (y : T.betaGamma.Generator)
    (D : Region → ℤ) : T.generatorPointMeasureBC y D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureBC_mem_zmultiples_inv_four T y D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_mem_zmultiples_inv_four]
theorem generatorPointMeasureAC_mem_zmultiples_inv_four (w : T.alphaGamma.Generator)
    (D : Region → ℤ) : T.generatorPointMeasureAC w D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.generatorPointMeasureAC_mem_zmultiples_inv_four T w D

end CompatPointMeasure

section CompatCornerCount

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : TauCeti.HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [DecidableEq Region]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleCornerCount]
abbrev tripleCornerCount (r : Region) : ℕ :=
  _root_.HeegaardTripleRegionSystem.tripleCornerCount T r

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleCornerCount_def]
theorem tripleCornerCount_def (r : Region) :
    T.tripleCornerCount r = #{c : PointAB × Fin 4 | T.cornerRegionAB c.1 c.2 = r} +
      #{c : PointBC × Fin 4 | T.cornerRegionBC c.1 c.2 = r} +
      #{c : PointAC × Fin 4 | T.cornerRegionAC c.1 c.2 = r} :=
  _root_.HeegaardTripleRegionSystem.tripleCornerCount_def T r

section CompatEulerMeasure

variable [Fintype Region]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleEulerMeasure]
abbrev tripleEulerMeasure (χ : Region → ℤ) : (Region → ℤ) →+ ℚ :=
  _root_.HeegaardTripleRegionSystem.tripleEulerMeasure T χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_apply]
theorem tripleEulerMeasure_apply (χ : Region → ℤ) (D : Region → ℤ) :
    T.tripleEulerMeasure χ D = ∑ r, ((χ r : ℚ) - T.tripleCornerCount r / 4) * D r :=
  _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_apply T χ D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_single]
theorem tripleEulerMeasure_single (χ : Region → ℤ) (r : Region) :
    T.tripleEulerMeasure χ (Pi.single r 1) = χ r - T.tripleCornerCount r / 4 :=
  _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_single T χ r

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_eq_sub_sum_pointMeasure]
theorem tripleEulerMeasure_eq_sub_sum_pointMeasure (χ : Region → ℤ) (D : Region → ℤ) :
    T.tripleEulerMeasure χ D = ∑ r, (χ r : ℚ) * D r - ∑ p, T.pointMeasureAB D p -
      ∑ p, T.pointMeasureBC D p - ∑ p, T.pointMeasureAC D p :=
  _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_eq_sub_sum_pointMeasure T χ D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_one]
theorem tripleEulerMeasure_one (χ : Region → ℤ) :
    T.tripleEulerMeasure χ 1 =
      ∑ r, (χ r : ℚ) - (Fintype.card PointAB + Fintype.card PointBC + Fintype.card PointAC) :=
  _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_one T χ

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_mem_zmultiples_inv_four]
theorem tripleEulerMeasure_mem_zmultiples_inv_four (χ : Region → ℤ) (D : Region → ℤ) :
    T.tripleEulerMeasure χ D ∈ AddSubgroup.zmultiples (4⁻¹ : ℚ) :=
  _root_.HeegaardTripleRegionSystem.tripleEulerMeasure_mem_zmultiples_inv_four T χ D

end CompatEulerMeasure

end CompatCornerCount

end TauCeti.HeegaardTripleRegionSystem
