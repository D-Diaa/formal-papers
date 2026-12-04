module

public import PaperLib.AlgebraicGeometry.Threefold.WeightedHypersurface
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularElement
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Weighted Polynomial Graded Dimensions, Rational Hilbert Series, and Coordinate-Locus Disjointness

Over a field $K$ and a positive weight tuple $w = (w_0, \dots, w_{n-1}) \in \mathbb{N}_{>0}^n$,
this module develops:

1. **Weighted graded piece bases & exact dimensions**: explicit monomial `Module.Basis` for both
   `MvPolynomial.weightedHomogeneousSubmodule K w d` and its universe-lifted variant
   `weightedGradingSubmodule K w d` indexed by `weightedMonomialFinsetOfWeights w d`, yielding the
   exact `Module.finrank` formula in terms of `weightedMonomialCount`.
2. **Rational Hilbert series in `PowerSeries ℤ`**: the weighted polynomial generating series
   `weightedPolyHilbertSeries ws`, the recurrence `weightedPolyHilbertSeries_cons`, the rational
   product identity `weightedPolyHilbertSeries_mul_prod_eq_one`, hypersurface and codimension-$2$
   complete-intersection Hilbert series, and exact `quotientPiece` dimension formulas.
3. **Coordinate-stratum disjointness criteria**: the coordinate-stratum vanishing ideal
   `coordVanishingIdeal K w S` and specialization `coordRestrict K S` sending `X (.up i)` to `0`
   for `i ∉ S`, showing that if a homogeneous ideal `I` contains polynomials specializing to pure
   nonzero powers `c_j * X (.up j) ^ k_j` for each `j ∈ S` (or a single pure power for
   `S = {j}`), then `V_+(I)` is disjoint from `V_+(coordVanishingIdeal K w S)` in
   `ProjectiveSpectrum` and in `weightedProjScheme K w`.
4. **Concrete `[Nontrivial]` witnesses**: Hilbert-series comparisons between weights `[1, 1, 2, 5]`
   (degree `10`) and `[1, 1, 3, 3]` (degree `9`), quotient graded dimensions, regular-pair
   complete-intersection dimensions, and coordinate-stratum disjointness and non-disjointness
   witnesses over `ℚ`.

## Main declarations

- `AlgebraicGeometry.weightedHomogeneousMonomialBasis`,
  `AlgebraicGeometry.weightedGradingMonomialBasis`,
  `AlgebraicGeometry.finrank_weightedHomogeneousSubmodule`,
  `AlgebraicGeometry.finrank_weightedGradingSubmodule`
- `AlgebraicGeometry.weightedPolyHilbertSeries`,
  `AlgebraicGeometry.weightedPolyHilbertSeries_cons`,
  `AlgebraicGeometry.weightedPolyHilbertSeries_mul_prod_eq_one`,
  `AlgebraicGeometry.weightedHypersurfaceHilbertSeries`,
  `AlgebraicGeometry.weightedCompleteIntersectionHilbertSeries`,
  `AlgebraicGeometry.finrank_quotientPiece_weightedHypersurface`,
  `AlgebraicGeometry.finrank_quotientPiece_weightedCompleteIntersection`
- `AlgebraicGeometry.coordVanishingIdeal`, `AlgebraicGeometry.coordRestrict`,
  `AlgebraicGeometry.disjoint_zeroLocus_coordVanishingIdeal`,
  `AlgebraicGeometry.not_le_coordVanishingIdeal_weightedProjScheme`
-/

@[expose] public section

namespace AlgebraicGeometry

open MvPolynomial TauCeti.GradedAlgebra

universe u

/-! ### 1. Weighted graded piece bases and exact dimensions -/

section WeightedBasis

/-- Equivalence between `Fin n →₀ ℕ` exponent vectors of weighted degree `d` and the finite
exponent set `weightedMonomialFinsetOfWeights w d` for positive weights `∀ i, 1 ≤ w i`. -/
noncomputable def weightedMonomialFinsetEquiv {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) :
    {s : Fin n →₀ ℕ // Finsupp.weight w s = d} ≃ (weightedMonomialFinsetOfWeights w d) where
  toFun s := ⟨fun i ↦ s.1 i, by
    rw [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_apply]
    simpa [Finsupp.weight_eq_sum] using s.2⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm a.1, by
    have ha := (mem_weightedMonomialFinsetOfWeights_iff hw).mp a.2
    rw [weightedDegree_apply] at ha
    simpa [Finsupp.weight_eq_sum] using ha⟩
  left_inv s := Subtype.ext (Finsupp.equivFunOnFinite.left_inv s.1)
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma coe_weightedMonomialFinsetEquiv_apply {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) (s : {s : Fin n →₀ ℕ // Finsupp.weight w s = d}) :
    ((weightedMonomialFinsetEquiv hw d s : weightedMonomialFinsetOfWeights w d) : Fin n → ℕ) =
      fun i ↦ s.1 i := rfl

@[simp, grind =]
lemma coe_weightedMonomialFinsetEquiv_symm_apply {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) (a : weightedMonomialFinsetOfWeights w d) :
    ((weightedMonomialFinsetEquiv hw d).symm a : Fin n →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm a.1 := rfl

/-- Equivalence between `ULift.{u} (Fin n) →₀ ℕ` exponent vectors of weighted degree `d` and
`weightedMonomialFinsetOfWeights w d` for positive weights `∀ i, 1 ≤ w i`. -/
noncomputable def weightedGradingFinsetEquiv {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) :
    {s : ULift.{u} (Fin n) →₀ ℕ //
      Finsupp.weight (fun i : ULift.{u} (Fin n) ↦ w i.down) s = d} ≃
      (weightedMonomialFinsetOfWeights w d) where
  toFun s := ⟨fun i ↦ s.1 (.up i), by
    rw [mem_weightedMonomialFinsetOfWeights_iff hw, weightedDegree_apply]
    have hs := s.2
    rw [Finsupp.weight_eq_sum] at hs
    have hsum : ∑ i : Fin n, s.1 (.up i) * w i =
        ∑ i : ULift.{u} (Fin n), s.1 i * w i.down :=
      Fintype.sum_equiv Equiv.ulift.symm _ _ fun _ ↦ rfl
    simpa [smul_eq_mul] using hsum.trans hs⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun i : ULift.{u} (Fin n) ↦ a.1 i.down), by
    have ha := (mem_weightedMonomialFinsetOfWeights_iff hw).mp a.2
    rw [weightedDegree_apply] at ha
    rw [Finsupp.weight_eq_sum]
    have hsum : ∑ i : ULift.{u} (Fin n),
        Finsupp.equivFunOnFinite.symm (fun j : ULift.{u} (Fin n) ↦ a.1 j.down) i • w i.down =
        ∑ i : Fin n, a.1 i * w i :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ by simp [smul_eq_mul]
    exact hsum.trans ha⟩
  left_inv s := Subtype.ext <| Finsupp.ext fun i ↦ by cases i; simp
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma coe_weightedGradingFinsetEquiv_apply {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) (s : {s : ULift.{u} (Fin n) →₀ ℕ //
      Finsupp.weight (fun i : ULift.{u} (Fin n) ↦ w i.down) s = d}) :
    ((weightedGradingFinsetEquiv.{u} hw d s : weightedMonomialFinsetOfWeights w d) : Fin n → ℕ) =
      fun i ↦ s.1 (.up i) := rfl

@[simp, grind =]
lemma coe_weightedGradingFinsetEquiv_symm_apply {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (d : ℕ) (a : weightedMonomialFinsetOfWeights w d) :
    ((weightedGradingFinsetEquiv.{u} hw d).symm a : ULift.{u} (Fin n) →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm (fun i : ULift.{u} (Fin n) ↦ a.1 i.down) := rfl

/-- Explicit monomial `Module.Basis` of `MvPolynomial.weightedHomogeneousSubmodule K w d` indexed
by `weightedMonomialFinsetOfWeights w d` whenever all weights satisfy `1 ≤ w i`. -/
noncomputable def weightedHomogeneousMonomialBasis (K : Type*) [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    Module.Basis (weightedMonomialFinsetOfWeights w d) K (weightedHomogeneousSubmodule K w d) :=
  ((basisRestrictSupport K {s : Fin n →₀ ℕ | Finsupp.weight w s = d}).map
    (LinearEquiv.ofEq _ _ (weightedHomogeneousSubmodule_eq_finsupp_supported K w d).symm)).reindex
    (weightedMonomialFinsetEquiv hw d)

/-- Definitional expansion of `weightedHomogeneousMonomialBasis`. -/
lemma weightedHomogeneousMonomialBasis_def (K : Type*) [CommSemiring K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    weightedHomogeneousMonomialBasis K hw d =
      ((basisRestrictSupport K {s : Fin n →₀ ℕ | Finsupp.weight w s = d}).map
        (LinearEquiv.ofEq _ _
          (weightedHomogeneousSubmodule_eq_finsupp_supported K w d).symm)).reindex
        (weightedMonomialFinsetEquiv hw d) := rfl

/-- Each basis vector of `weightedHomogeneousMonomialBasis` is the corresponding monomial with
coefficient `1`. -/
@[simp, grind =]
lemma coe_weightedHomogeneousMonomialBasis (K : Type*) [CommSemiring K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) (a : weightedMonomialFinsetOfWeights w d) :
    ((weightedHomogeneousMonomialBasis K hw d a : weightedHomogeneousSubmodule K w d) :
      MvPolynomial (Fin n) K) = monomial (Finsupp.equivFunOnFinite.symm a.1) 1 := by
  simp only [weightedHomogeneousMonomialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact basisRestrictSupport_apply_coe _

/-- Coordinates of a weighted homogeneous polynomial in `weightedHomogeneousMonomialBasis` are
its monomial coefficients. -/
@[simp, grind =]
lemma weightedHomogeneousMonomialBasis_repr_apply (K : Type*) [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (d : ℕ) (p : weightedHomogeneousSubmodule K w d)
    (a : weightedMonomialFinsetOfWeights w d) :
    (weightedHomogeneousMonomialBasis K hw d).repr p a =
      p.1.coeff (Finsupp.equivFunOnFinite.symm a.1) := by
  simp only [weightedHomogeneousMonomialBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.map_repr]
  rfl

/-- Explicit monomial `Module.Basis` of the universe-lifted weighted graded piece
`weightedGradingSubmodule K w d` indexed by `weightedMonomialFinsetOfWeights w d`. -/
noncomputable def weightedGradingMonomialBasis (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    Module.Basis (weightedMonomialFinsetOfWeights w d) K (weightedGradingSubmodule K w d) :=
  ((basisRestrictSupport K
      {s : ULift.{u} (Fin n) →₀ ℕ | Finsupp.weight (fun i ↦ w i.down) s = d}).map
    (LinearEquiv.ofEq _ _
      (weightedHomogeneousSubmodule_eq_finsupp_supported K _ d).symm)).reindex
    (weightedGradingFinsetEquiv.{u} hw d)

/-- Definitional expansion of `weightedGradingMonomialBasis`. -/
lemma weightedGradingMonomialBasis_def (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    weightedGradingMonomialBasis K hw d =
      ((basisRestrictSupport K
          {s : ULift.{u} (Fin n) →₀ ℕ | Finsupp.weight (fun i ↦ w i.down) s = d}).map
        (LinearEquiv.ofEq _ _
          (weightedHomogeneousSubmodule_eq_finsupp_supported K _ d).symm)).reindex
        (weightedGradingFinsetEquiv.{u} hw d) := rfl

/-- Each basis vector of `weightedGradingMonomialBasis` is the lifted monomial with
coefficient `1`. -/
@[simp, grind =]
lemma coe_weightedGradingMonomialBasis (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) (a : weightedMonomialFinsetOfWeights w d) :
    ((weightedGradingMonomialBasis K hw d a : weightedGradingSubmodule K w d) :
      MvPolynomial (ULift.{u} (Fin n)) K) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : ULift.{u} (Fin n) ↦ a.1 i.down)) 1 := by
  simp only [weightedGradingMonomialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact basisRestrictSupport_apply_coe _

/-- Coordinates of a polynomial in `weightedGradingMonomialBasis` are its monomial coefficients. -/
@[simp, grind =]
lemma weightedGradingMonomialBasis_repr_apply (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) (p : weightedGradingSubmodule K w d)
    (a : weightedMonomialFinsetOfWeights w d) :
    (weightedGradingMonomialBasis K hw d).repr p a =
      p.1.coeff (Finsupp.equivFunOnFinite.symm (fun i : ULift.{u} (Fin n) ↦ a.1 i.down)) := by
  simp only [weightedGradingMonomialBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.map_repr]
  rfl

/-- Exact `K`-dimension of the weighted degree-`d` polynomial submodule
`MvPolynomial.weightedHomogeneousSubmodule K w d` for positive weights `∀ i, 1 ≤ w i`. -/
theorem finrank_weightedHomogeneousSubmodule (K : Type*) [CommSemiring K] [StrongRankCondition K]
    {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K w d) =
      weightedMonomialCount (List.ofFn w) d := by
  rw [Module.finrank_eq_card_basis (weightedHomogeneousMonomialBasis K hw d), Fintype.card_coe,
    card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount w hw d]

/-- Exact `K`-dimension of the universe-lifted weighted graded piece
`weightedGradingSubmodule K w d` for positive weights `∀ i, 1 ≤ w i`. -/
theorem finrank_weightedGradingSubmodule (K : Type u) [Field K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    Module.finrank K (weightedGradingSubmodule K w d) = weightedMonomialCount (List.ofFn w) d := by
  rw [Module.finrank_eq_card_basis (weightedGradingMonomialBasis K hw d), Fintype.card_coe,
    card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount w hw d]

end WeightedBasis

/-! ### 2. Rational Hilbert series in `PowerSeries ℤ` and quotient graded dimensions -/

section WeightedHilbertSeries

/-- Generating Hilbert power series `∑_d weightedMonomialCount ws d · t^d` in `PowerSeries ℤ`. -/
noncomputable def weightedPolyHilbertSeries (ws : List ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ (weightedMonomialCount ws d : ℤ)

/-- Definitional expansion of `weightedPolyHilbertSeries`. -/
lemma weightedPolyHilbertSeries_def (ws : List ℕ) :
    weightedPolyHilbertSeries ws = PowerSeries.mk fun d ↦ (weightedMonomialCount ws d : ℤ) := rfl

/-- Coefficient of `t^d` in `weightedPolyHilbertSeries ws`. -/
@[simp, grind =]
lemma coeff_weightedPolyHilbertSeries (ws : List ℕ) (d : ℕ) :
    (weightedPolyHilbertSeries ws).coeff d = (weightedMonomialCount ws d : ℤ) :=
  PowerSeries.coeff_mk d _

/-- On the empty weight list, `weightedPolyHilbertSeries [] = 1`. -/
@[simp, grind =]
lemma weightedPolyHilbertSeries_nil : weightedPolyHilbertSeries [] = 1 := by
  ext d; cases d <;> simp

private lemma weightedMonomialCount_cons_sub (w : ℕ) (hw : 1 ≤ w) (ws : List ℕ) {d : ℕ}
    (hd : w ≤ d) :
    weightedMonomialCount (w :: ws) d =
      weightedMonomialCount ws d + weightedMonomialCount (w :: ws) (d - w) := by
  rw [weightedMonomialCount_cons, weightedMonomialCount_cons]
  have hdiv : d / w = (d - w) / w + 1 := by
    rw [Nat.div_eq_sub_div hw hd, add_comm]
  rw [hdiv, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.zero_mul, Nat.sub_zero]
  congr 1
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  have hsub : d - (k + 1) * w = d - w - k * w := by
    rw [add_mul, one_mul, Nat.sub_sub, add_comm (k * w) w]
  rw [Function.comp_apply, hsub]

/-- Recurrence multiplying the Hilbert series of `w :: ws` by `1 - t^w` when `1 ≤ w`. -/
theorem weightedPolyHilbertSeries_cons {w : ℕ} (hw : 1 ≤ w) (ws : List ℕ) :
    weightedPolyHilbertSeries (w :: ws) * (1 - PowerSeries.X ^ w) =
      weightedPolyHilbertSeries ws := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [coeff_weightedPolyHilbertSeries]
  split_ifs with hwd
  · have hstep := weightedMonomialCount_cons_sub w hw ws hwd
    omega
  · have hlt : d < w := Nat.lt_of_not_ge hwd
    have hdiv : d / w = 0 := Nat.div_eq_of_lt hlt
    rw [weightedMonomialCount_cons, hdiv, zero_add, List.range_one, List.map_singleton,
      List.sum_singleton, Nat.zero_mul, Nat.sub_zero, sub_zero]

/-- Rational Hilbert series identity for any list of positive weights `∀ w ∈ ws, 1 ≤ w`:
`(∑_d weightedMonomialCount ws d · t^d) * ∏_{w ∈ ws} (1 - t^w) = 1`. -/
theorem weightedPolyHilbertSeries_mul_prod_eq_one :
    ∀ {ws : List ℕ}, (∀ w ∈ ws, 1 ≤ w) →
      weightedPolyHilbertSeries ws *
        (ws.map fun w ↦ (1 - PowerSeries.X ^ w : PowerSeries ℤ)).prod = 1
  | [], _ => by simp
  | w :: ws, hws => by
    have hw : 1 ≤ w := hws w List.mem_cons_self
    have htail : ∀ u ∈ ws, 1 ≤ u := fun u hu ↦ hws u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.prod_cons, ← mul_assoc, weightedPolyHilbertSeries_cons hw ws,
      weightedPolyHilbertSeries_mul_prod_eq_one htail]

/-- Rational Hilbert series `weightedPolyHilbertSeries ws * (1 - t^D)` of a degree-`D` weighted
hypersurface. -/
noncomputable def weightedHypersurfaceHilbertSeries (ws : List ℕ) (D : ℕ) : PowerSeries ℤ :=
  weightedPolyHilbertSeries ws * (1 - PowerSeries.X ^ D)

/-- Definitional expansion of `weightedHypersurfaceHilbertSeries`. -/
lemma weightedHypersurfaceHilbertSeries_def (ws : List ℕ) (D : ℕ) :
    weightedHypersurfaceHilbertSeries ws D =
      weightedPolyHilbertSeries ws * (1 - PowerSeries.X ^ D) := rfl

/-- Exact coefficient of `t^d` in `weightedHypersurfaceHilbertSeries ws D`. -/
@[simp, grind =]
lemma coeff_weightedHypersurfaceHilbertSeries (ws : List ℕ) (D d : ℕ) :
    (weightedHypersurfaceHilbertSeries ws D).coeff d =
      if d < D then (weightedMonomialCount ws d : ℤ)
      else (weightedMonomialCount ws d : ℤ) - (weightedMonomialCount ws (d - D) : ℤ) := by
  rw [weightedHypersurfaceHilbertSeries_def, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_mul_X_pow']
  simp only [coeff_weightedPolyHilbertSeries]
  by_cases hlt : d < D
  · simp [hlt, not_le.mpr hlt]
  · simp [hlt, le_of_not_gt hlt]

/-- Rational Hilbert series `weightedPolyHilbertSeries ws * (1 - t^{D₁})(1 - t^{D₂})` of a
codimension-`2` weighted complete intersection of degrees `D₁, D₂`. -/
noncomputable def weightedCompleteIntersectionHilbertSeries (ws : List ℕ) (D₁ D₂ : ℕ) :
    PowerSeries ℤ :=
  weightedPolyHilbertSeries ws * ((1 - PowerSeries.X ^ D₁) * (1 - PowerSeries.X ^ D₂))

/-- Definitional expansion of `weightedCompleteIntersectionHilbertSeries`. -/
lemma weightedCompleteIntersectionHilbertSeries_def (ws : List ℕ) (D₁ D₂ : ℕ) :
    weightedCompleteIntersectionHilbertSeries ws D₁ D₂ =
      weightedPolyHilbertSeries ws * ((1 - PowerSeries.X ^ D₁) * (1 - PowerSeries.X ^ D₂)) := rfl

/-- Exact Koszul coefficient of `t^d` in `weightedCompleteIntersectionHilbertSeries ws D₁ D₂`. -/
@[simp, grind =]
lemma coeff_weightedCompleteIntersectionHilbertSeries (ws : List ℕ) (D₁ D₂ d : ℕ) :
    (weightedCompleteIntersectionHilbertSeries ws D₁ D₂).coeff d =
      (weightedMonomialCount ws d : ℤ) -
        (if D₁ ≤ d then (weightedMonomialCount ws (d - D₁) : ℤ) else 0) -
        (if D₂ ≤ d then (weightedMonomialCount ws (d - D₂) : ℤ) else 0) +
        if D₁ + D₂ ≤ d then (weightedMonomialCount ws (d - D₁ - D₂) : ℤ) else 0 := by
  rw [weightedCompleteIntersectionHilbertSeries_def]
  have hexp : weightedPolyHilbertSeries ws *
        ((1 - PowerSeries.X ^ D₁) * (1 - PowerSeries.X ^ D₂)) =
      weightedPolyHilbertSeries ws -
        weightedPolyHilbertSeries ws * PowerSeries.X ^ D₁ -
        weightedPolyHilbertSeries ws * PowerSeries.X ^ D₂ +
        weightedPolyHilbertSeries ws * PowerSeries.X ^ (D₁ + D₂) := by
    rw [pow_add]; ring
  rw [hexp, map_add, map_sub, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_X_pow', Nat.sub_sub]
  simp only [coeff_weightedPolyHilbertSeries]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Exact `K`-dimension of the degree-`d` quotient piece of a weighted hypersurface
`K[X_0, ..., X_{n-1}] / (f)` for nonzero weighted-homogeneous `f` of degree `D` and positive
weights `∀ i, 1 ≤ w i`, together with equality against the coefficient of
`weightedHypersurfaceHilbertSeries`. -/
theorem finrank_quotientPiece_weightedHypersurface (K : Type*) [Field K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {D : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f ∈ weightedHomogeneousSubmodule K w D) (hf0 : f ≠ 0) (d : ℕ) :
    Module.finrank K (quotientPiece (weightedHomogeneousSubmodule K w) (Ideal.span {f}) d) =
        (if d < D then weightedMonomialCount (List.ofFn w) d
        else weightedMonomialCount (List.ofFn w) d - weightedMonomialCount (List.ofFn w) (d - D)) ∧
      (if d < D then (weightedMonomialCount (List.ofFn w) d : ℤ)
      else (weightedMonomialCount (List.ofFn w) d : ℤ) -
        (weightedMonomialCount (List.ofFn w) (d - D) : ℤ)) =
        (weightedHypersurfaceHilbertSeries (List.ofFn w) D).coeff d := by
  have _ : ∀ k, Module.Finite K (weightedHomogeneousSubmodule K w k) :=
    fun k ↦ Module.Finite.of_basis (weightedHomogeneousMonomialBasis K hw k)
  have hleft : IsLeftRegular f := fun _ _ h ↦ mul_left_cancel₀ hf0 h
  have hser := mk_finrank_quotientPiece_span_singleton (S := ℤ)
    (weightedHomogeneousSubmodule K w) hf hleft
  have hbase : PowerSeries.mk (fun k ↦
        (Module.finrank K (weightedHomogeneousSubmodule K w k) : ℤ)) =
      weightedPolyHilbertSeries (List.ofFn w) := by
    ext k; simp [finrank_weightedHomogeneousSubmodule K hw k]
  rw [hbase, ← weightedHypersurfaceHilbertSeries_def] at hser
  have hcoeff := congrArg (PowerSeries.coeff d) hser
  rw [PowerSeries.coeff_mk] at hcoeff
  have hrhs := coeff_weightedHypersurfaceHilbertSeries (List.ofFn w) D d
  refine ⟨?_, hrhs.symm⟩
  by_cases hlt : d < D
  · simp only [hlt, ↓reduceIte]
    simp only [hlt, ↓reduceIte] at hrhs
    exact Nat.cast_injective (R := ℤ) (hcoeff.trans hrhs)
  · have hle : D ≤ d := le_of_not_gt hlt
    simp only [hlt, ↓reduceIte]
    have hadd := finrank_quotientPiece_span_singleton_add (weightedHomogeneousSubmodule K w) hf
      hleft (d - D)
    rw [Nat.add_sub_of_le hle, finrank_weightedHomogeneousSubmodule K hw d,
      finrank_weightedHomogeneousSubmodule K hw (d - D)] at hadd
    omega

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Exact `K`-dimension of the degree-`d` quotient piece of a codimension-`2` weighted complete
intersection `K[X_0, ..., X_{n-1}] / (f₁, f₂)` for positive weights `∀ i, 1 ≤ w i`, where
`f₁ ≠ 0` is weighted homogeneous of degree `D₁`, `f₂` is weighted homogeneous of degree `D₂`,
and multiplication by `f₂` modulo `Ideal.span {f₁}` is injective. -/
theorem finrank_quotientPiece_weightedCompleteIntersection (K : Type*) [Field K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {D₁ D₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin n) K}
    (hf₁ : f₁ ∈ weightedHomogeneousSubmodule K w D₁) (hf₁0 : f₁ ≠ 0)
    (hf₂ : f₂ ∈ weightedHomogeneousSubmodule K w D₂)
    (hreg₂ : IsSMulRegular (MvPolynomial (Fin n) K ⧸ Ideal.span {f₁}) f₂) (d : ℕ) :
    (Module.finrank K
        (quotientPiece (weightedHomogeneousSubmodule K w) (Ideal.span {f₁, f₂}) d) : ℤ) =
      (weightedCompleteIntersectionHilbertSeries (List.ofFn w) D₁ D₂).coeff d := by
  have _ : ∀ k, Module.Finite K (weightedHomogeneousSubmodule K w k) :=
    fun k ↦ Module.Finite.of_basis (weightedHomogeneousMonomialBasis K hw k)
  let fs : List (MvPolynomial (Fin n) K × ℕ) := [(f₁, D₁), (f₂, D₂)]
  have hhom : ∀ p ∈ fs, p.1 ∈ weightedHomogeneousSubmodule K w p.2 := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact hf₁
    · rcases List.mem_singleton.mp hp' with rfl; exact hf₂
  have hmap : fs.map Prod.fst = [f₁] ++ [f₂] := rfl
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) K) (fs.map Prod.fst) := by
    rw [hmap, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
      Ideal.smul_eq_mul, Ideal.mul_top]
    exact ⟨fun _ _ h ↦ mul_left_cancel₀ hf₁0 h, hreg₂⟩
  have hser := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (weightedHomogeneousSubmodule K w) fs hhom hreg
  have hI : Ideal.ofList (fs.map Prod.fst) = Ideal.span {f₁, f₂} := by
    rw [hmap, Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_singleton,
      ← Ideal.span_union, Set.singleton_union]
  have hbase : PowerSeries.mk (fun k ↦
        (Module.finrank K (weightedHomogeneousSubmodule K w k) : ℤ)) =
      weightedPolyHilbertSeries (List.ofFn w) := by
    ext k; simp [finrank_weightedHomogeneousSubmodule K hw k]
  have hprod : (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      (1 - PowerSeries.X ^ D₁) * (1 - PowerSeries.X ^ D₂) := by
    simp [fs]
  rw [hI, hbase, hprod, ← weightedCompleteIntersectionHilbertSeries_def] at hser
  have hcoeff := congrArg (PowerSeries.coeff d) hser
  simpa using hcoeff

end WeightedHilbertSeries

/-! ### 3. Coordinate-stratum vanishing ideals and disjointness criteria -/

section CoordinateStratumDisjointness

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Coordinate-stratum homogeneous ideal in `MvPolynomial (ULift.{u} (Fin n)) K` generated by
all coordinate variables `X (.up i)` with `i ∉ S`. Its zero locus in `weightedProjScheme K w` is
the coordinate stratum `ℙ(w_S)`. -/
noncomputable def coordVanishingIdeal (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset (Fin n)) : HomogeneousIdeal (weightedGradingSubmodule K w) where
  toSubmodule := Ideal.span {f : MvPolynomial (ULift.{u} (Fin n)) K | ∃ i ∉ S, f = X (.up i)}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun _ ⟨i, _, hfx⟩ ↦
    ⟨w i, hfx ▸ isWeightedHomogeneous_X _ _ _⟩

/-- Definitional expansion of `coordVanishingIdeal`. -/
lemma coordVanishingIdeal_def (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset (Fin n)) :
    (coordVanishingIdeal K w S).toIdeal =
      Ideal.span {f : MvPolynomial (ULift.{u} (Fin n)) K | ∃ i ∉ S, f = X (.up i)} := rfl

/-- Characterization of ideal inclusion `(coordVanishingIdeal K w S).toIdeal ≤ J`. -/
@[simp, grind =]
lemma toIdeal_coordVanishingIdeal_le_iff (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset (Fin n)) (J : Ideal (MvPolynomial (ULift.{u} (Fin n)) K)) :
    (coordVanishingIdeal K w S).toIdeal ≤ J ↔ ∀ i ∉ S, X (ULift.up i) ∈ J := by
  rw [coordVanishingIdeal_def, Ideal.span_le]
  exact ⟨fun h i hi ↦ h ⟨i, hi, rfl⟩, fun h _ ⟨i, hi, hf⟩ ↦ hf ▸ h i hi⟩

/-- Every off-stratum coordinate `X (.up i)` (`i ∉ S`) lies in `coordVanishingIdeal K w S`. -/
lemma X_mem_coordVanishingIdeal (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    X (ULift.up i) ∈ coordVanishingIdeal K w S :=
  (toIdeal_coordVanishingIdeal_le_iff K w S _).mp le_rfl i hi

/-- Specialization algebra endomorphism on `MvPolynomial (ULift.{u} (Fin n)) K` setting all
coordinates `X i` with `i.down ∉ S` to `0` and preserving `X i` for `i.down ∈ S`. -/
noncomputable def coordRestrict (K : Type u) [CommSemiring K] {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (ULift.{u} (Fin n)) K →ₐ[K] MvPolynomial (ULift.{u} (Fin n)) K :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin n) ↦ if i.down ∈ S then X i else 0

/-- Action of `coordRestrict K S` on a coordinate variable `X i`. -/
@[simp, grind =]
lemma coordRestrict_X (K : Type u) [CommSemiring K] {n : ℕ} (S : Finset (Fin n))
    (i : ULift.{u} (Fin n)) :
    coordRestrict K S (X i) = if i.down ∈ S then X i else 0 :=
  aeval_X _ i

/-- For every polynomial `f`, the difference `f - coordRestrict K S f` lies in
`(coordVanishingIdeal K w S).toIdeal`. -/
lemma sub_coordRestrict_mem_coordVanishingIdeal (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset (Fin n)) (f : MvPolynomial (ULift.{u} (Fin n)) K) :
    f - coordRestrict K S f ∈ (coordVanishingIdeal K w S).toIdeal := by
  let q := Ideal.Quotient.mkₐ K (coordVanishingIdeal K w S).toIdeal
  have heq : q.comp (coordRestrict K S) = q := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, coordRestrict_X]
    by_cases hi : i.down ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact X_mem_coordVanishingIdeal K w S hi
  have hq : q (coordRestrict K S f) = q f := DFunLike.congr_fun heq f
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  change q f - q (coordRestrict K S f) = 0
  rw [hq, sub_self]

private lemma irrelevant_le_of_forall_X_mem {K : Type u} [Field K] {n : ℕ} {w : Fin n → ℕ}
    {P : Ideal (MvPolynomial (ULift.{u} (Fin n)) K)}
    (hX : ∀ i : ULift.{u} (Fin n), X i ∈ P) :
    (HomogeneousIdeal.irrelevant (weightedGradingSubmodule K w)).toIdeal ≤ P := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd f hf
  classical
  rw [f.as_sum]
  refine P.sum_mem fun s hs ↦ ?_
  have hwt : Finsupp.weight (fun i : ULift.{u} (Fin n) ↦ w i.down) s = d :=
    hf (mem_support_iff.mp hs)
  have hex : ∃ i : ULift.{u} (Fin n), s i ≠ 0 := by
    by_contra! h0
    have hs0 : s = 0 := Finsupp.ext h0
    rw [hs0, map_zero] at hwt
    omega
  obtain ⟨i, hi⟩ := hex
  have hs_split : s = Finsupp.single i 1 + (s - Finsupp.single i 1) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [Ne.symm hj]
  rw [monomial_eq, hs_split, Finsupp.prod_add_index (by simp) (by intros; ring),
    Finsupp.prod_single_index (by simp), pow_one, mul_comm (X i), ← mul_assoc]
  exact P.mul_mem_left _ (hX i)

private lemma not_both_le_of_isPrime_and_not_irrelevant {K : Type u} [Field K] {n : ℕ}
    {w : Fin n → ℕ} {I : HomogeneousIdeal (weightedGradingSubmodule K w)} {S : Finset (Fin n)}
    (hspec : ∀ j ∈ S, ∃ f ∈ I, ∃ (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
      coordRestrict K S f = C c * X (ULift.up j) ^ k)
    {P : Ideal (MvPolynomial (ULift.{u} (Fin n)) K)} (hP : P.IsPrime)
    (hP_rel : ¬ (HomogeneousIdeal.irrelevant (weightedGradingSubmodule K w)).toIdeal ≤ P)
    (hIP : I.toIdeal ≤ P) (hSP : (coordVanishingIdeal K w S).toIdeal ≤ P) : False := by
  refine hP_rel (irrelevant_le_of_forall_X_mem fun i ↦ ?_)
  by_cases hi : i.down ∈ S
  · obtain ⟨f, hfI, c, k, hc0, _, hfc⟩ := hspec i.down hi
    have hdiff : f - coordRestrict K S f ∈ P :=
      hSP (sub_coordRestrict_mem_coordVanishingIdeal K w S f)
    have hfP : f ∈ P := hIP hfI
    have hresP : coordRestrict K S f ∈ P := by
      have heq : coordRestrict K S f = f - (f - coordRestrict K S f) := by ring
      rw [heq]
      exact P.sub_mem hfP hdiff
    rw [hfc] at hresP
    have hpow : X (ULift.up i.down) ^ k ∈ P := by
      have hu : IsUnit (C c : MvPolynomial (ULift.{u} (Fin n)) K) := (IsUnit.mk0 c hc0).map C
      exact (P.unit_mul_mem_iff_mem hu).mp hresP
    have hXmem := hP.mem_of_pow_mem k hpow
    cases i
    exact hXmem
  · have hmem : X (ULift.up i.down) ∈ P :=
      (toIdeal_coordVanishingIdeal_le_iff K w S P).mp hSP i.down hi
    cases i
    exact hmem

/-- **Coordinate-stratum disjointness in `ProjectiveSpectrum`**: if for every `j ∈ S`, `I`
contains an element whose specialization `coordRestrict K S` (setting variables outside `S` to
`0`) is a pure nonzero power `C c * X (.up j) ^ k` (`c ≠ 0, k ≥ 1`), then `V_+(I)` and
`V_+(coordVanishingIdeal K w S)` are disjoint in
`ProjectiveSpectrum (weightedGradingSubmodule K w)`. -/
theorem disjoint_zeroLocus_coordVanishingIdeal (K : Type u) [Field K] {n : ℕ}
    {w : Fin n → ℕ} {I : HomogeneousIdeal (weightedGradingSubmodule K w)} {S : Finset (Fin n)}
    (hspec : ∀ j ∈ S, ∃ f ∈ I, ∃ (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
      coordRestrict K S f = C c * X (ULift.up j) ^ k) :
    Disjoint (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule K w) (I : Set _))
      (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule K w)
        ((coordVanishingIdeal K w S) : Set _)) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro p ⟨hpI, hpS⟩
  rw [ProjectiveSpectrum.mem_zeroLocus] at hpI hpS
  have hI_le : I.toIdeal ≤ p.asHomogeneousIdeal.toIdeal := fun _ hx ↦ hpI hx
  have hS_le : (coordVanishingIdeal K w S).toIdeal ≤ p.asHomogeneousIdeal.toIdeal :=
    fun _ hx ↦ hpS hx
  exact not_both_le_of_isPrime_and_not_irrelevant hspec p.isPrime p.not_irrelevant_le
    hI_le hS_le

/-- Equivalent emptiness form of `disjoint_zeroLocus_coordVanishingIdeal`: the zero locus of
`I ⊔ coordVanishingIdeal K w S` is empty. -/
theorem zeroLocus_sup_coordVanishingIdeal_eq_empty (K : Type u) [Field K] {n : ℕ}
    {w : Fin n → ℕ} {I : HomogeneousIdeal (weightedGradingSubmodule K w)} {S : Finset (Fin n)}
    (hspec : ∀ j ∈ S, ∃ f ∈ I, ∃ (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
      coordRestrict K S f = C c * X (ULift.up j) ^ k) :
    ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule K w)
      ((I ⊔ coordVanishingIdeal K w S : HomogeneousIdeal (weightedGradingSubmodule K w)) :
        Set _) = ∅ := by
  have hdisj := disjoint_zeroLocus_coordVanishingIdeal K hspec
  rw [Set.disjoint_iff_inter_eq_empty] at hdisj
  refine Set.eq_empty_of_subset_empty (hdisj ▸ fun p hp ↦ ?_)
  rw [ProjectiveSpectrum.mem_zeroLocus] at hp
  refine ⟨?_, ?_⟩
  · rw [ProjectiveSpectrum.mem_zeroLocus]; exact fun _ hx ↦ hp (Ideal.mem_sup_left hx)
  · rw [ProjectiveSpectrum.mem_zeroLocus]; exact fun _ hx ↦ hp (Ideal.mem_sup_right hx)

/-- **Singleton coordinate-vertex disjointness**: for `S = {j}`, if `I` contains an element `f`
whose specialization at the coordinate vertex `P_j` (`i ≠ j ↦ 0`) is a pure nonzero monomial
`C c * X (.up j) ^ k` (`c ≠ 0`), then `V_+(I)` avoids the vertex
`{P_j} = V_+(coordVanishingIdeal K w {j})` (even for `k = 0`). -/
theorem disjoint_zeroLocus_coordVanishingIdeal_singleton (K : Type u) [Field K] {n : ℕ}
    {w : Fin n → ℕ} {I : HomogeneousIdeal (weightedGradingSubmodule K w)} {j : Fin n}
    (hf : ∃ f ∈ I, ∃ (c : K) (k : ℕ), c ≠ 0 ∧
      coordRestrict K {j} f = C c * X (ULift.up j) ^ k) :
    Disjoint (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule K w) (I : Set _))
      (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule K w)
        ((coordVanishingIdeal K w {j}) : Set _)) := by
  obtain ⟨f, hfI, c, k, hc0, hfc⟩ := hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, mul_one] at hfc
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hpI, hpS⟩
    rw [ProjectiveSpectrum.mem_zeroLocus] at hpI hpS
    have hdiff : f - coordRestrict K {j} f ∈ p.asHomogeneousIdeal.toIdeal :=
      hpS (sub_coordRestrict_mem_coordVanishingIdeal K w {j} f)
    have hCc : C c ∈ p.asHomogeneousIdeal.toIdeal := by
      have heq : C c = f - (f - coordRestrict K {j} f) := by rw [hfc]; ring
      rw [heq]; exact p.asHomogeneousIdeal.toIdeal.sub_mem (hpI hfI) hdiff
    exact p.isPrime.ne_top
      (p.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hCc ((IsUnit.mk0 c hc0).map C))
  · exact disjoint_zeroLocus_coordVanishingIdeal K fun j' hj' ↦ by
      rw [Finset.mem_singleton] at hj'; subst hj'; exact ⟨f, hfI, c, k, hc0, hk, hfc⟩

/-- **Scheme-level disjointness on `weightedProjScheme K w`**: under the specialization hypothesis
of `disjoint_zeroLocus_coordVanishingIdeal`, no point `p : weightedProjScheme K w` has underlying
homogeneous prime (pulled back along `Ideal.Quotient.mk ⊥`) containing both `I.toIdeal` and
`(coordVanishingIdeal K w S).toIdeal`. -/
theorem not_le_coordVanishingIdeal_weightedProjScheme (K : Type u) [Field K] {n : ℕ}
    {w : Fin n → ℕ} {I : HomogeneousIdeal (weightedGradingSubmodule K w)} {S : Finset (Fin n)}
    (hspec : ∀ j ∈ S, ∃ f ∈ I, ∃ (c : K) (k : ℕ), c ≠ 0 ∧ 1 ≤ k ∧
      coordRestrict K S f = C c * X (ULift.up j) ^ k)
    (p : weightedProjScheme K w) :
    ¬ (I.toIdeal ≤ Ideal.comap (Ideal.Quotient.mk (⊥ : Ideal _)) p.asHomogeneousIdeal.toIdeal ∧
      (coordVanishingIdeal K w S).toIdeal ≤
        Ideal.comap (Ideal.Quotient.mk (⊥ : Ideal _)) p.asHomogeneousIdeal.toIdeal) := by
  rintro ⟨hIP, hSP⟩
  let q := Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (ULift.{u} (Fin n)) K))
  have hprime : (Ideal.comap q p.asHomogeneousIdeal.toIdeal).IsPrime :=
    p.isPrime.comap q
  have hrel : ¬ (HomogeneousIdeal.irrelevant (weightedGradingSubmodule K w)).toIdeal ≤
      Ideal.comap q p.asHomogeneousIdeal.toIdeal := by
    intro hle
    refine p.not_irrelevant_le ?_
    intro x hx
    classical
    rw [← DirectSum.sum_support_decompose
      (⊥ : HomogeneousIdeal (weightedGradingSubmodule K w)).quotientGrading x]
    refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d _ ↦ ?_
    by_cases hd : d = 0
    · subst hd
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hx
      rw [hx]
      exact p.asHomogeneousIdeal.toIdeal.zero_mem
    · obtain ⟨y, hy, hyx⟩ := (mem_quotientPiece_iff (weightedGradingSubmodule K w) ⊥).mp
        (SetLike.coe_mem (DirectSum.decompose
          (⊥ : HomogeneousIdeal (weightedGradingSubmodule K w)).quotientGrading x d))
      rw [← hyx]
      exact hle (HomogeneousIdeal.mem_irrelevant_of_mem _ (Nat.pos_of_ne_zero hd) hy)
  exact not_both_le_of_isPrime_and_not_irrelevant hspec hprime hrel hIP hSP

end CoordinateStratumDisjointness

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

private lemma single_ne_single {α : Type*} {i j : α} {a b : ℕ}
    (hij : i ≠ j) (hb : b ≠ 0) : Finsupp.single i a ≠ Finsupp.single j b := by
  classical
  intro h
  have hval := congrArg (fun f : α →₀ ℕ ↦ f j) h
  simp [hij.symm] at hval
  exact hb hval.symm

/-- `[Nontrivial]` witness comparing weighted polynomial Hilbert series in weights `[1, 1, 2, 5]`
(degree `10` hypersurface) vs `[1, 1, 3, 3]` (degree `9` hypersurface) for degrees `d = 0..4`. -/
theorem weightedHypersurfaceHilbertSeries_witness_list :
    ([0, 1, 2, 3, 4].map fun d ↦
        (weightedHypersurfaceHilbertSeries [1, 1, 2, 5] 10).coeff d) =
      [1, 2, 4, 6, 9] ∧
    ([0, 1, 2, 3, 4].map fun d ↦
        (weightedHypersurfaceHilbertSeries [1, 1, 3, 3] 9).coeff d) =
      [1, 2, 3, 6, 9] := by
  simp only [List.map_cons, List.map_nil, coeff_weightedHypersurfaceHilbertSeries]
  decide

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Concrete `ℚ`-algebra quotient dimension witness for a degree-`10` hypersurface in weights
`![1, 1, 2, 5]` vs a degree-`9` hypersurface in weights `![1, 1, 3, 3]` over `d = 0..4`. -/
theorem finrank_quotientPiece_weightedHypersurface_rat_witness :
    let w₁ : Fin 4 → ℕ := ![1, 1, 2, 5]
    let f₁ : MvPolynomial (Fin 4) ℚ := X 0 ^ 10 + X 1 ^ 10 + X 2 ^ 5 + X 3 ^ 2
    let w₂ : Fin 4 → ℕ := ![1, 1, 3, 3]
    let f₂ : MvPolynomial (Fin 4) ℚ := X 0 ^ 9 + X 1 ^ 9 + X 2 ^ 3 + X 3 ^ 3
    ([0, 1, 2, 3, 4].map fun d ↦
        Module.finrank ℚ
          (quotientPiece (weightedHomogeneousSubmodule ℚ w₁) (Ideal.span {f₁}) d)) =
      [1, 2, 4, 6, 9] ∧
    ([0, 1, 2, 3, 4].map fun d ↦
        Module.finrank ℚ
          (quotientPiece (weightedHomogeneousSubmodule ℚ w₂) (Ideal.span {f₂}) d)) =
      [1, 2, 3, 6, 9] := by
  intro w₁ f₁ w₂ f₂
  have hw₁ : ∀ i : Fin 4, 1 ≤ w₁ i := fun i ↦ by fin_cases i <;> decide
  have hw₂ : ∀ i : Fin 4, 1 ≤ w₂ i := fun i ↦ by fin_cases i <;> decide
  have hf₁ : f₁ ∈ weightedHomogeneousSubmodule ℚ w₁ 10 := by
    rw [mem_weightedHomogeneousSubmodule]
    exact (((((isWeightedHomogeneous_X ℚ w₁ 0).pow 10).add
      ((isWeightedHomogeneous_X ℚ w₁ 1).pow 10)).add
      ((isWeightedHomogeneous_X ℚ w₁ 2).pow 5)).add
      ((isWeightedHomogeneous_X ℚ w₁ 3).pow 2))
  have hf₂ : f₂ ∈ weightedHomogeneousSubmodule ℚ w₂ 9 := by
    rw [mem_weightedHomogeneousSubmodule]
    exact (((((isWeightedHomogeneous_X ℚ w₂ 0).pow 9).add
      ((isWeightedHomogeneous_X ℚ w₂ 1).pow 9)).add
      ((isWeightedHomogeneous_X ℚ w₂ 2).pow 3)).add
      ((isWeightedHomogeneous_X ℚ w₂ 3).pow 3))
  have hf₁0 : f₁ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 4) ℚ ↦ p.coeff (Finsupp.single 3 2)) h0
    simp [f₁, coeff_X_pow, single_ne_single (show (0 : Fin 4) ≠ 3 by decide),
      single_ne_single (show (1 : Fin 4) ≠ 3 by decide),
      single_ne_single (show (2 : Fin 4) ≠ 3 by decide)] at hc
  have hf₂0 : f₂ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 4) ℚ ↦ p.coeff (Finsupp.single 3 3)) h0
    simp [f₂, coeff_X_pow, single_ne_single (show (0 : Fin 4) ≠ 3 by decide),
      single_ne_single (show (1 : Fin 4) ≠ 3 by decide),
      single_ne_single (show (2 : Fin 4) ≠ 3 by decide)] at hc
  have hl₁ : List.ofFn w₁ = [1, 1, 2, 5] := by decide
  have hl₂ : List.ofFn w₂ = [1, 1, 3, 3] := by decide
  refine ⟨?_, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    have h0 := (finrank_quotientPiece_weightedHypersurface ℚ hw₁ hf₁ hf₁0 0).1
    have h1 := (finrank_quotientPiece_weightedHypersurface ℚ hw₁ hf₁ hf₁0 1).1
    have h2 := (finrank_quotientPiece_weightedHypersurface ℚ hw₁ hf₁ hf₁0 2).1
    have h3 := (finrank_quotientPiece_weightedHypersurface ℚ hw₁ hf₁ hf₁0 3).1
    have h4 := (finrank_quotientPiece_weightedHypersurface ℚ hw₁ hf₁ hf₁0 4).1
    rw [hl₁] at h0 h1 h2 h3 h4
    rw [h0, h1, h2, h3, h4]
    decide
  · simp only [List.map_cons, List.map_nil]
    have h0 := (finrank_quotientPiece_weightedHypersurface ℚ hw₂ hf₂ hf₂0 0).1
    have h1 := (finrank_quotientPiece_weightedHypersurface ℚ hw₂ hf₂ hf₂0 1).1
    have h2 := (finrank_quotientPiece_weightedHypersurface ℚ hw₂ hf₂ hf₂0 2).1
    have h3 := (finrank_quotientPiece_weightedHypersurface ℚ hw₂ hf₂ hf₂0 3).1
    have h4 := (finrank_quotientPiece_weightedHypersurface ℚ hw₂ hf₂ hf₂0 4).1
    rw [hl₂] at h0 h1 h2 h3 h4
    rw [h0, h1, h2, h3, h4]
    decide

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Concrete regular-pair complete-intersection witness in `ℚ[X₀, X₁, X₂]` with weights
`![1, 2, 3]`: `(X₀^2, X₁^2)` of degrees `(2, 4)` gives quotient dimensions `[1, 1, 1, 2, 1]` in
degrees `d = 0..4`. -/
theorem finrank_quotientPiece_weightedCompleteIntersection_rat_witness :
    let w : Fin 3 → ℕ := ![1, 2, 3]
    let f₁ : MvPolynomial (Fin 3) ℚ := X 0 ^ 2
    let f₂ : MvPolynomial (Fin 3) ℚ := X 1 ^ 2
    ([0, 1, 2, 3, 4].map fun d ↦
        (Module.finrank ℚ
          (quotientPiece (weightedHomogeneousSubmodule ℚ w) (Ideal.span {f₁, f₂}) d) : ℤ)) =
      [1, 1, 1, 2, 1] := by
  intro w f₁ f₂
  have hw : ∀ i : Fin 3, 1 ≤ w i := fun i ↦ by fin_cases i <;> decide
  have hf₁ : f₁ ∈ weightedHomogeneousSubmodule ℚ w 2 := by
    rw [mem_weightedHomogeneousSubmodule]; exact (isWeightedHomogeneous_X ℚ w 0).pow 2
  have hf₂ : f₂ ∈ weightedHomogeneousSubmodule ℚ w 4 := by
    rw [mem_weightedHomogeneousSubmodule]; exact (isWeightedHomogeneous_X ℚ w 1).pow 2
  have hf₁0 : f₁ ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
  have hreg₂ : IsSMulRegular (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {f₁}) f₂ := by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro p hp
    rw [smul_eq_mul, Ideal.mem_span_singleton] at hp
    rw [Ideal.mem_span_singleton]
    obtain ⟨q, hq⟩ := hp
    have hcoeff : ∀ s : Fin 3 →₀ ℕ, s 0 < 2 → p.coeff s = 0 := by
      intro s hs0
      have hlhs : (f₂ * p).coeff (s + Finsupp.single 1 2) = p.coeff s := by
        dsimp only [f₂]
        rw [X_pow_eq_monomial, add_comm s, coeff_monomial_mul, one_mul]
      have hrhs : (f₁ * q).coeff (s + Finsupp.single 1 2) = 0 := by
        have hlt : ¬ (Finsupp.single (0 : Fin 3) 2 ≤ s + Finsupp.single 1 2) := by
          intro hle
          have h0 := hle 0
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1)] at h0
          omega
        dsimp only [f₁]
        rw [X_pow_eq_monomial, coeff_monomial_mul']
        simp [hlt]
      rw [← hlhs, hq, hrhs]
    refine ⟨∑ s ∈ p.support, monomial (s - Finsupp.single 0 2) (p.coeff s), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs2 : 2 ≤ s 0 := by
      by_contra! hlt
      exact mem_support_iff.mp hs (hcoeff s hlt)
    have hadd : Finsupp.single (0 : Fin 3) 2 + (s - Finsupp.single 0 2) = s := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [hi]
    rw [show f₁ = monomial (Finsupp.single (0 : Fin 3) 2) (1 : ℚ) from X_pow_eq_monomial,
      monomial_mul_monomial, one_mul, hadd]
  have hlist : List.ofFn w = [1, 2, 3] := by decide
  simp only [List.map_cons, List.map_nil]
  rw [finrank_quotientPiece_weightedCompleteIntersection ℚ hw hf₁ hf₁0 hf₂ hreg₂ 0,
    finrank_quotientPiece_weightedCompleteIntersection ℚ hw hf₁ hf₁0 hf₂ hreg₂ 1,
    finrank_quotientPiece_weightedCompleteIntersection ℚ hw hf₁ hf₁0 hf₂ hreg₂ 2,
    finrank_quotientPiece_weightedCompleteIntersection ℚ hw hf₁ hf₁0 hf₂ hreg₂ 3,
    finrank_quotientPiece_weightedCompleteIntersection ℚ hw hf₁ hf₁0 hf₂ hreg₂ 4, hlist]
  simp only [coeff_weightedCompleteIntersectionHilbertSeries]
  decide

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private lemma coordVanishingIdeal_singleton_zero_mem_witness
    {w : Fin 4 → ℕ} (hw0 : 0 < w 0) :
    let P : HomogeneousIdeal (weightedGradingSubmodule ℚ w) := coordVanishingIdeal ℚ w {0}
    ∃ pt : ProjectiveSpectrum (weightedGradingSubmodule ℚ w),
      pt.asHomogeneousIdeal = P := by
  intro P
  let ev : MvPolynomial (ULift.{0} (Fin 4)) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval fun i ↦ if i.down = 0 then Polynomial.X else 0
  have hback : (Polynomial.aeval (X (ULift.up (0 : Fin 4)) :
        MvPolynomial (ULift.{0} (Fin 4)) ℚ)).comp ev = coordRestrict ℚ {0} := by
    apply algHom_ext
    rintro ⟨i⟩
    by_cases hi : i = 0
    · subst hi; simp [ev]
    · simp [ev, hi]
  have hker : RingHom.ker ev.toRingHom = P.toIdeal := by
    refine le_antisymm ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
      have h0 : coordRestrict ℚ {0} p = 0 := by
        rw [← hback, AlgHom.comp_apply, hp, map_zero]
      have hdiff := sub_coordRestrict_mem_coordVanishingIdeal ℚ w {0} p
      rw [h0, sub_zero] at hdiff
      exact hdiff
    · rw [toIdeal_coordVanishingIdeal_le_iff]
      intro i hi
      rw [Finset.mem_singleton] at hi
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simp [ev, hi]
  have hPprime : P.toIdeal.IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime ev.toRingHom
  have hPrel : ¬ HomogeneousIdeal.irrelevant (weightedGradingSubmodule ℚ w) ≤ P := by
    intro hle
    have hX0 : X (ULift.up (0 : Fin 4)) ∈ P :=
      hle (HomogeneousIdeal.mem_irrelevant_of_mem (weightedGradingSubmodule ℚ w) hw0
        (by
          rw [mem_weightedHomogeneousSubmodule]
          exact isWeightedHomogeneous_X ℚ (fun i : ULift.{0} (Fin 4) ↦ w i.down) (.up 0)))
    have hker0 : X (ULift.up (0 : Fin 4)) ∈ RingHom.ker ev.toRingHom := by
      rw [hker]; exact hX0
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hker0
    simp [ev] at hker0
  exact ⟨⟨P, hPprime, hPrel⟩, rfl⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private noncomputable def homogeneousIdealSpanSingleton {K : Type u} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (f : MvPolynomial (ULift.{u} (Fin n)) K) (d : ℕ)
    (hf : f ∈ weightedGradingSubmodule K w d) :
    HomogeneousIdeal (weightedGradingSubmodule K w) where
  toSubmodule := Ideal.span {f}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun _ hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨d, hf⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private lemma homogeneousIdealSpanSingleton_toIdeal {K : Type u} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (f : MvPolynomial (ULift.{u} (Fin n)) K) (d : ℕ)
    (hf : f ∈ weightedGradingSubmodule K w d) :
    (homogeneousIdealSpanSingleton w f d hf).toIdeal = Ideal.span {f} := rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
private lemma coordinateStratum_disjointness_witnesses_rat_aux
    {w : Fin 4 → ℕ} (hw0 : 0 < w 0)
    (F G : MvPolynomial (ULift.{0} (Fin 4)) ℚ)
    (hF : F ∈ weightedGradingSubmodule ℚ w 10)
    (hG : G ∈ weightedGradingSubmodule ℚ w 2)
    (hc0 : coordRestrict ℚ {0} F = C 1 * X (.up 0) ^ 10)
    (hc1 : coordRestrict ℚ {1} F = C 1 * X (.up 1) ^ 10)
    (hc2 : coordRestrict ℚ {2} F = C 1 * X (.up 2) ^ 5)
    (hc3 : coordRestrict ℚ {3} F = C 1 * X (.up 3) ^ 2)
    (hG_mem : G ∈ (coordVanishingIdeal ℚ w {0}).toIdeal) :
    ∃ (I J : HomogeneousIdeal (weightedGradingSubmodule ℚ w)),
      I.toIdeal = Ideal.span {F} ∧
      J.toIdeal = Ideal.span {G} ∧
      (∀ j : Fin 4,
        Disjoint (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ w) (I : Set _))
          (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ w)
            ((coordVanishingIdeal ℚ w {j}) : Set _))) ∧
      ¬ Disjoint (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ w) (J : Set _))
        (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ w)
          ((coordVanishingIdeal ℚ w {0}) : Set _)) := by
  let I : HomogeneousIdeal (weightedGradingSubmodule ℚ w) :=
    homogeneousIdealSpanSingleton w F 10 hF
  let J : HomogeneousIdeal (weightedGradingSubmodule ℚ w) :=
    homogeneousIdealSpanSingleton w G 2 hG
  have hI_eq : I.toIdeal = Ideal.span {F} :=
    homogeneousIdealSpanSingleton_toIdeal w F 10 hF
  have hJ_eq : J.toIdeal = Ideal.span {G} :=
    homogeneousIdealSpanSingleton_toIdeal w G 2 hG
  refine ⟨I, J, hI_eq, hJ_eq, ?_, ?_⟩
  · intro j
    refine disjoint_zeroLocus_coordVanishingIdeal_singleton ℚ ?_
    have hFI : F ∈ I := by
      change F ∈ I.toIdeal
      rw [hI_eq]
      exact Ideal.subset_span (Set.mem_singleton F)
    fin_cases j
    · exact ⟨F, hFI, 1, 10, one_ne_zero, hc0⟩
    · exact ⟨F, hFI, 1, 10, one_ne_zero, hc1⟩
    · exact ⟨F, hFI, 1, 5, one_ne_zero, hc2⟩
    · exact ⟨F, hFI, 1, 2, one_ne_zero, hc3⟩
  · rw [Set.not_disjoint_iff]
    obtain ⟨pt, hpt⟩ := coordVanishingIdeal_singleton_zero_mem_witness (w := w) hw0
    refine ⟨pt, ?_, ?_⟩
    · rw [ProjectiveSpectrum.mem_zeroLocus]
      intro x hx
      have hx' : x ∈ Ideal.span {G} := by
        rw [← hJ_eq]
        exact hx
      rcases Ideal.mem_span_singleton.mp hx' with ⟨q, rfl⟩
      rw [hpt]
      exact (coordVanishingIdeal ℚ w {0}).toIdeal.mul_mem_right _ hG_mem
    · rw [ProjectiveSpectrum.mem_zeroLocus]
      intro x hx
      rw [hpt]
      exact hx

/-- Weight vector `![1, 1, 2, 5]` for the `ℙ_ℚ(1, 1, 2, 5)` coordinate-stratum witness. -/
def witness1125Weights : Fin 4 → ℕ := ![1, 1, 2, 5]

/-- Definitional unfolding of `witness1125Weights`. -/
lemma witness1125Weights_def : witness1125Weights = ![1, 1, 2, 5] := rfl

/-- Fermat hypersurface generator `X₀^10 + X₁^10 + X₂^5 + X₃^2` in `ℚ[X₀, X₁, X₂, X₃]`. -/
noncomputable def witness1125FermatPoly : MvPolynomial (ULift.{0} (Fin 4)) ℚ :=
  X (.up 0) ^ 10 + X (.up 1) ^ 10 + X (.up 2) ^ 5 + X (.up 3) ^ 2

/-- Definitional unfolding of `witness1125FermatPoly`. -/
lemma witness1125FermatPoly_def :
    witness1125FermatPoly =
      X (.up 0) ^ 10 + X (.up 1) ^ 10 + X (.up 2) ^ 5 + X (.up 3) ^ 2 := rfl

/-- Reducible quadratic `X₀ * X₁` in `ℚ[X₀, X₁, X₂, X₃]`. -/
noncomputable def witness1125PairPoly : MvPolynomial (ULift.{0} (Fin 4)) ℚ :=
  X (.up 0) * X (.up 1)

/-- Definitional unfolding of `witness1125PairPoly`. -/
lemma witness1125PairPoly_def :
    witness1125PairPoly = X (.up 0) * X (.up 1) := rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Positive and negative coordinate-stratum disjointness witnesses in weighted `ℙ_ℚ(1, 1, 2, 5)`:
`F = X₀^10 + X₁^10 + X₂^5 + X₃^2` generates a homogeneous ideal disjoint from every coordinate
vertex `P_j`, whereas `X₀ * X₁` meets the coordinate vertex `P₀`. -/
theorem coordinateStratum_disjointness_witnesses_rat :
    ∃ (I J : HomogeneousIdeal (weightedGradingSubmodule ℚ witness1125Weights)),
      I.toIdeal = Ideal.span {witness1125FermatPoly} ∧
      J.toIdeal = Ideal.span {witness1125PairPoly} ∧
      (∀ j : Fin 4,
        Disjoint
          (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ witness1125Weights) (I : Set _))
          (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ witness1125Weights)
            ((coordVanishingIdeal ℚ witness1125Weights {j}) : Set _))) ∧
      ¬ Disjoint
        (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ witness1125Weights) (J : Set _))
        (ProjectiveSpectrum.zeroLocus (weightedGradingSubmodule ℚ witness1125Weights)
          ((coordVanishingIdeal ℚ witness1125Weights {0}) : Set _)) := by
  have hw0 : 0 < witness1125Weights 0 := by decide
  have h0 : (X (ULift.up (0 : Fin 4)) : MvPolynomial (ULift.{0} (Fin 4)) ℚ) ^ 10 ∈
      weightedGradingSubmodule ℚ witness1125Weights 10 := by
    rw [mem_weightedHomogeneousSubmodule, show (10 : ℕ) = 10 • (witness1125Weights 0) by decide]
    exact (isWeightedHomogeneous_X ℚ
      (fun i : ULift.{0} (Fin 4) ↦ witness1125Weights i.down) (.up 0)).pow 10
  have h1 : (X (ULift.up (1 : Fin 4)) : MvPolynomial (ULift.{0} (Fin 4)) ℚ) ^ 10 ∈
      weightedGradingSubmodule ℚ witness1125Weights 10 := by
    rw [mem_weightedHomogeneousSubmodule, show (10 : ℕ) = 10 • (witness1125Weights 1) by decide]
    exact (isWeightedHomogeneous_X ℚ
      (fun i : ULift.{0} (Fin 4) ↦ witness1125Weights i.down) (.up 1)).pow 10
  have h2 : (X (ULift.up (2 : Fin 4)) : MvPolynomial (ULift.{0} (Fin 4)) ℚ) ^ 5 ∈
      weightedGradingSubmodule ℚ witness1125Weights 10 := by
    rw [mem_weightedHomogeneousSubmodule, show (10 : ℕ) = 5 • (witness1125Weights 2) by decide]
    exact (isWeightedHomogeneous_X ℚ
      (fun i : ULift.{0} (Fin 4) ↦ witness1125Weights i.down) (.up 2)).pow 5
  have h3 : (X (ULift.up (3 : Fin 4)) : MvPolynomial (ULift.{0} (Fin 4)) ℚ) ^ 2 ∈
      weightedGradingSubmodule ℚ witness1125Weights 10 := by
    rw [mem_weightedHomogeneousSubmodule, show (10 : ℕ) = 2 • (witness1125Weights 3) by decide]
    exact (isWeightedHomogeneous_X ℚ
      (fun i : ULift.{0} (Fin 4) ↦ witness1125Weights i.down) (.up 3)).pow 2
  have hF : witness1125FermatPoly ∈ weightedGradingSubmodule ℚ witness1125Weights 10 := by
    rw [witness1125FermatPoly_def]
    exact ((h0.add h1).add h2).add h3
  have hG : witness1125PairPoly ∈ weightedGradingSubmodule ℚ witness1125Weights 2 := by
    rw [witness1125PairPoly_def, mem_weightedHomogeneousSubmodule,
      show (2 : ℕ) = witness1125Weights 0 + witness1125Weights 1 by decide]
    exact (isWeightedHomogeneous_X ℚ
      (fun i : ULift.{0} (Fin 4) ↦ witness1125Weights i.down) (.up 0)).mul
      (isWeightedHomogeneous_X ℚ
        (fun i : ULift.{0} (Fin 4) ↦ witness1125Weights i.down) (.up 1))
  have hG_mem : witness1125PairPoly ∈ (coordVanishingIdeal ℚ witness1125Weights {0}).toIdeal := by
    rw [witness1125PairPoly_def]
    exact (coordVanishingIdeal ℚ witness1125Weights {0}).toIdeal.mul_mem_left _
      (X_mem_coordVanishingIdeal ℚ witness1125Weights {0} (by decide))
  have hc0 : coordRestrict ℚ {0} witness1125FermatPoly = C 1 * X (.up 0) ^ 10 := by
    rw [witness1125FermatPoly_def, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
      coordRestrict_X, coordRestrict_X, coordRestrict_X, coordRestrict_X]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, zero_pow (by decide : 10 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 2 ≠ 0), add_zero, map_one, one_mul]
  have hc1 : coordRestrict ℚ {1} witness1125FermatPoly = C 1 * X (.up 1) ^ 10 := by
    rw [witness1125FermatPoly_def, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
      coordRestrict_X, coordRestrict_X, coordRestrict_X, coordRestrict_X]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, zero_pow (by decide : 10 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, map_one,
      one_mul]
  have hc2 : coordRestrict ℚ {2} witness1125FermatPoly = C 1 * X (.up 2) ^ 5 := by
    rw [witness1125FermatPoly_def, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
      coordRestrict_X, coordRestrict_X, coordRestrict_X, coordRestrict_X]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, zero_pow (by decide : 10 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, map_one, one_mul]
  have hc3 : coordRestrict ℚ {3} witness1125FermatPoly = C 1 * X (.up 3) ^ 2 := by
    rw [witness1125FermatPoly_def, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
      coordRestrict_X, coordRestrict_X, coordRestrict_X, coordRestrict_X]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, zero_pow (by decide : 10 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), zero_add, map_one, one_mul]
  exact coordinateStratum_disjointness_witnesses_rat_aux hw0 witness1125FermatPoly
    witness1125PairPoly hF hG hc0 hc1 hc2 hc3 hG_mem

end ConcreteWitnesses

end AlgebraicGeometry

end
