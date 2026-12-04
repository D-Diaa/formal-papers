module

public import PaperLib.GroupTheory.GeometricGroupTheory.DeadEnds
public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.RingTheory.PowerSeries.WeightedAutomaton
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Computability.ContextFreeGrammar

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Complete and Numerical Group Growth Series

This module develops the complete and numerical growth series of groups with respect to finite
subsets, their semiring-rationality and semiring-algebraicity lattice, monomial weighted automaton
recognition, the cycle-pumping lemma with asymptotic translation numbers, dead-end and
saddle-element obstructions to complete `ℕ[G]`-rationality, and context-free growth
cross-sections. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MonoidAlgebra.augmentationHom`: coefficient-sum augmentation homomorphism
  `R[M] →+* R`.
* `PaperLib.PowerSeries.WeightedAutomaton.AutomatonPath.pathGroupProd`,
  `PaperLib.PowerSeries.WeightedAutomaton.AutomatonPath.pathDeg`: ordered group product and
  exponent sum along an automaton path.
* `PaperLib.Group.completeGrowthSeries`, `PaperLib.Group.numericalGrowthSeries`: complete growth
  series in `(ℕ[G])⟦X⟧` and numerical growth series in `ℕ⟦X⟧`.
* `PaperLib.Group.IsCompleteRational`, `PaperLib.Group.IsCompleteAlgebraic`,
  `PaperLib.Group.IsNumericalRational`, `PaperLib.Group.IsNumericalAlgebraic`: semiring
  rationality and algebraicity for complete and numerical growth series.
* `PaperLib.Group.growthEval`, `PaperLib.Group.IsCFCompleteGrowthCrossSection`,
  `PaperLib.Group.HasCFCompleteGrowthCrossSection`: product-sum evaluation and context-free
  complete growth cross-sections.

## Main results

* `PaperLib.Group.map_augmentationHom_completeGrowthSeries`,
  `PaperLib.Group.completeGrowthSeries_eq_coe_polynomial`: augmentation specialization and
  polynomiality for finite closures.
* `PaperLib.Group.IsCompleteRational.isCompleteAlgebraic`,
  `PaperLib.Group.IsCompleteRational.isNumericalRational`,
  `PaperLib.Group.IsCompleteRational.of_ringHom`: transfer lattice for complete and numerical
  rationality and algebraicity.
* `PaperLib.Group.pathGroupProd_mem_wordSphereFinset`,
  `PaperLib.Group.wordLength_pathGroupProd_eq_pathDeg`,
  `PaperLib.Group.exists_automatonPath_of_mem_closure`: monomial automaton geodesic length
  certification.
* `PaperLib.Group.exists_pump_of_isCompleteRational_nat`: cycle-pumping lemma with asymptotic
  translation numbers for complete `ℕ[G]`-rational groups.
* `PaperLib.Group.not_isCompleteRational_nat_of_hasDeepPockets`,
  `PaperLib.Group.not_isCompleteRational_nat_of_saddle_seq`: deep-pocket and saddle-element
  obstructions to complete `ℕ[G]`-rationality.
* `PaperLib.Group.exists_isCFCompleteGrowthCrossSection_of_finite_closure`,
  `PaperLib.Group.hasCFCompleteGrowthCrossSection_of_finite_closure`: finite-closure
  context-free complete growth cross-sections.

## References

* R. I. Grigorchuk and T. Nagnibeda, *Complete growth functions of hyperbolic groups*,
  Inventiones mathematicae 130 (1997), 159–188, `doi:10.1007/s002220050181`.
* P. de la Harpe, *Topics in Geometric Group Theory*, University of Chicago Press, 2000.
* J. Berstel and C. Reutenauer, *Noncommutative Rational Series with Applications*,
  Cambridge University Press, 2011.
* A. Mann, *How Groups Grow*, London Mathematical Society Lecture Note Series,
  Cambridge University Press, 2012.
-/

public section

open Filter
open scoped Topology

/-! ### Monoid-Algebra Augmentation and Base-Change Naturality -/

namespace PaperLib.MonoidAlgebra

section Augmentation

variable (R M : Type*) [Semiring R] [MulOneClass M]

/-- Coefficient-sum augmentation homomorphism `ε : R[M] →+* R` sending `single m r ↦ r` for any
semiring `R` and unital magma `M`. -/
noncomputable def augmentationHom : _root_.MonoidAlgebra R M →+* R where
  __ := _root_.MonoidAlgebra.liftNC (AddMonoidHom.id R) (fun _ : M ↦ (1 : R))
  map_one' := _root_.MonoidAlgebra.liftNC_one (RingHom.id R)
    (OneHom.mk (fun _ : M ↦ (1 : R)) rfl)
  map_mul' a b :=
    _root_.MonoidAlgebra.liftNC_mul (RingHom.id R)
      (MulHom.mk (fun _ : M ↦ (1 : R)) fun _ _ ↦ (mul_one 1).symm) a b
      fun _ ↦ Commute.one_right _

/-- Applying `augmentationHom R M` to a single monomial `single m r` returns `r`. -/
@[simp, grind =]
theorem augmentationHom_single (m : M) (r : R) :
    augmentationHom R M (_root_.MonoidAlgebra.single m r) = r := by
  change _root_.MonoidAlgebra.liftNC (AddMonoidHom.id R) (fun _ : M ↦ (1 : R))
      (_root_.MonoidAlgebra.single m r) = r
  rw [_root_.MonoidAlgebra.liftNC_single, AddMonoidHom.id_apply, mul_one]

/-- Applying `augmentationHom R M` to a basis element `of R M m` returns `1`. -/
@[grind =]
theorem augmentationHom_of (m : M) :
    augmentationHom R M (_root_.MonoidAlgebra.of R M m) = 1 := by
  rw [_root_.MonoidAlgebra.of_apply, augmentationHom_single]

end Augmentation

/-- Naturality of `PaperLib.MonoidAlgebra.augmentationHom` with respect to
`MonoidAlgebra.mapRingHom`. -/
theorem augmentationHom_comp_mapRingHom {R S M : Type*} [Semiring R] [Semiring S] [Monoid M]
    (φ : R →+* S) :
    (augmentationHom S M).comp (_root_.MonoidAlgebra.mapRingHom M φ) =
      φ.comp (augmentationHom R M) := by
  apply _root_.MonoidAlgebra.ringHom_ext <;> intro x <;> simp

end PaperLib.MonoidAlgebra

/-! ### Monomial Path Evaluation in Weighted Automata -/

namespace PaperLib.PowerSeries.WeightedAutomaton.AutomatonPath

open _root_.PowerSeries.WeightedAutomaton

/-- Ordered product in `G` of edge group labels `w : A.Edge → G` along an automaton path. -/
@[expose] def pathGroupProd {R V G : Type*} [Semiring R] [Fintype V] [Monoid G]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (w : A.Edge → G) {u v : V} :
    A.AutomatonPath u v → G
  | .nil _ => 1
  | .cons e _ _ p => w e * pathGroupProd w p

/-- `pathGroupProd` on the empty path equals `1`. -/
@[simp, grind =]
theorem pathGroupProd_nil {R V G : Type*} [Semiring R] [Fintype V] [Monoid G]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (w : A.Edge → G) (v : V) :
    pathGroupProd w (AutomatonPath.nil (A := A) v) = 1 := rfl

/-- `pathGroupProd` prepends the edge label on `cons`. -/
@[simp, grind =]
theorem pathGroupProd_cons {R V G : Type*} [Semiring R] [Fintype V] [Monoid G]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (w : A.Edge → G) {u v x : V} (e : A.Edge)
    (hs : A.src e = u) (hd : A.dst e = v) (p : A.AutomatonPath v x) :
    pathGroupProd w (AutomatonPath.cons e hs hd p) = w e * pathGroupProd w p := rfl

/-- `pathGroupProd` is multiplicative under path concatenation. -/
@[simp]
theorem pathGroupProd_append {R V G : Type*} [Semiring R] [Fintype V] [Monoid G]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (w : A.Edge → G) {u v x : V}
    (p : A.AutomatonPath u v) (q : A.AutomatonPath v x) :
    pathGroupProd w (p.append q) = pathGroupProd w p * pathGroupProd w q := by
  induction p with
  | nil =>
    change pathGroupProd w q = 1 * pathGroupProd w q
    rw [one_mul]
  | cons e _ _ r ih =>
    change w e * pathGroupProd w (r.append q) = (w e * pathGroupProd w r) * pathGroupProd w q
    rw [ih, mul_assoc]

/-- `pathGroupProd` of the `n`-fold loop iteration equals the `n`-th power. -/
@[simp]
theorem pathGroupProd_iterate {R V G : Type*} [Semiring R] [Fintype V] [Monoid G]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (w : A.Edge → G) {v : V}
    (β : A.AutomatonPath v v) (n : ℕ) :
    pathGroupProd w (β.iterate n) = pathGroupProd w β ^ n := by
  induction n with
  | zero =>
    change 1 = pathGroupProd w β ^ 0
    rw [pow_zero]
  | succ n ih =>
    change pathGroupProd w (β.append (β.iterate n)) = pathGroupProd w β ^ (n + 1)
    rw [pathGroupProd_append, ih, pow_succ']

/-- Sum of edge exponents `d : A.Edge → ℕ` along an automaton path. -/
@[expose] def pathDeg {R V : Type*} [Semiring R] [Fintype V]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (d : A.Edge → ℕ) {u v : V} :
    A.AutomatonPath u v → ℕ
  | .nil _ => 0
  | .cons e _ _ p => d e + pathDeg d p

/-- `pathDeg` on the empty path equals `0`. -/
@[simp, grind =]
theorem pathDeg_nil {R V : Type*} [Semiring R] [Fintype V]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (d : A.Edge → ℕ) (v : V) :
    pathDeg d (AutomatonPath.nil (A := A) v) = 0 := rfl

/-- `pathDeg` adds the edge exponent on `cons`. -/
@[simp, grind =]
theorem pathDeg_cons {R V : Type*} [Semiring R] [Fintype V]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (d : A.Edge → ℕ) {u v x : V} (e : A.Edge)
    (hs : A.src e = u) (hd : A.dst e = v) (p : A.AutomatonPath v x) :
    pathDeg d (AutomatonPath.cons e hs hd p) = d e + pathDeg d p := rfl

/-- `pathDeg` is additive under path concatenation. -/
@[simp]
theorem pathDeg_append {R V : Type*} [Semiring R] [Fintype V]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (d : A.Edge → ℕ) {u v x : V}
    (p : A.AutomatonPath u v) (q : A.AutomatonPath v x) :
    pathDeg d (p.append q) = pathDeg d p + pathDeg d q := by
  induction p with
  | nil =>
    change pathDeg d q = 0 + pathDeg d q
    rw [Nat.zero_add]
  | cons e _ _ r ih =>
    change d e + pathDeg d (r.append q) = (d e + pathDeg d r) + pathDeg d q
    rw [ih, Nat.add_assoc]

/-- `pathDeg` of the `n`-fold loop iteration equals `n * pathDeg d β`. -/
@[simp]
theorem pathDeg_iterate {R V : Type*} [Semiring R] [Fintype V]
    {A : _root_.PowerSeries.WeightedAutomaton R V} (d : A.Edge → ℕ) {v : V}
    (β : A.AutomatonPath v v) (n : ℕ) :
    pathDeg d (β.iterate n) = n * pathDeg d β := by
  induction n with
  | zero =>
    change 0 = 0 * pathDeg d β
    rw [Nat.zero_mul]
  | succ n ih =>
    change pathDeg d (β.append (β.iterate n)) = (n + 1) * pathDeg d β
    rw [pathDeg_append, ih, Nat.succ_mul, Nat.add_comm]

/-- In a monomial-weighted `(R[G])[X]`-automaton where `A.weight e = C (single (w e) 1) * X ^ d e`,
the polynomial path weight of `γ` equals `C (single (pathGroupProd w γ) 1) * X ^ (pathDeg d γ)`. -/
theorem pathWeight_eq_monomial {R V G : Type*} [Semiring R] [Fintype V] [Monoid G]
    {A : _root_.PowerSeries.WeightedAutomaton (_root_.MonoidAlgebra R G) V}
    (w : A.Edge → G) (d : A.Edge → ℕ)
    (hw : ∀ e : A.Edge,
      A.weight e = Polynomial.C (_root_.MonoidAlgebra.single (w e) 1) * Polynomial.X ^ d e)
    {u v : V} (γ : A.AutomatonPath u v) :
    γ.pathWeight =
      Polynomial.C (_root_.MonoidAlgebra.single (pathGroupProd w γ) 1) *
        Polynomial.X ^ pathDeg d γ := by
  induction γ with
  | nil =>
    change (1 : Polynomial (_root_.MonoidAlgebra R G)) = _
    simp [← _root_.MonoidAlgebra.one_def]
  | cons e _ _ p ih =>
    change A.weight e * p.pathWeight = _
    rw [hw e, ih, pathGroupProd_cons, pathDeg_cons]
    calc
      (Polynomial.C (_root_.MonoidAlgebra.single (w e) (1 : R)) * Polynomial.X ^ d e) *
          (Polynomial.C (_root_.MonoidAlgebra.single (pathGroupProd w p) (1 : R)) *
            Polynomial.X ^ pathDeg d p)
        = Polynomial.C (_root_.MonoidAlgebra.single (w e) (1 : R)) *
            ((Polynomial.X ^ d e *
              Polynomial.C (_root_.MonoidAlgebra.single (pathGroupProd w p) (1 : R))) *
              Polynomial.X ^ pathDeg d p) := by rw [mul_assoc, ← mul_assoc (Polynomial.X ^ d e)]
      _ = Polynomial.C (_root_.MonoidAlgebra.single (w e) (1 : R)) *
            ((Polynomial.C (_root_.MonoidAlgebra.single (pathGroupProd w p) (1 : R)) *
              Polynomial.X ^ d e) *
              Polynomial.X ^ pathDeg d p) := by rw [(Polynomial.commute_X_pow _ _).eq]
      _ = (Polynomial.C (_root_.MonoidAlgebra.single (w e) (1 : R)) *
            Polynomial.C (_root_.MonoidAlgebra.single (pathGroupProd w p) (1 : R))) *
            (Polynomial.X ^ d e * Polynomial.X ^ pathDeg d p) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [← Polynomial.C_mul, _root_.MonoidAlgebra.single_mul_single, one_mul, ← pow_add]

end PaperLib.PowerSeries.WeightedAutomaton.AutomatonPath

namespace PaperLib.Group

open _root_.Group
open PaperLib.PowerSeries.WeightedAutomaton.AutomatonPath

/-! ### Complete and Numerical Growth Series -/

section GrowthSeries

variable {G : Type*} [_root_.Group G]

section CompleteSeries

variable [DecidableEq G]

/-- The **complete growth series** $\mathcal{G}_S(X) = \sum_{n \ge 0} (\sum_{g \in S_S(n)} g) X^n$
in `PowerSeries (MonoidAlgebra ℕ G)` of a group `G` with respect to a finite subset
`S : Finset G`. -/
noncomputable def completeGrowthSeries (S : Finset G) :
    PowerSeries (_root_.MonoidAlgebra ℕ G) :=
  PowerSeries.mk fun n ↦ ∑ g ∈ wordSphereFinset S n, _root_.MonoidAlgebra.single g (1 : ℕ)

/-- Degree-`n` coefficient of `completeGrowthSeries S`. -/
@[simp, grind =]
theorem coeff_completeGrowthSeries (S : Finset G) (n : ℕ) :
    PowerSeries.coeff n (completeGrowthSeries S) =
      ∑ g ∈ wordSphereFinset S n, _root_.MonoidAlgebra.single g (1 : ℕ) :=
  PowerSeries.coeff_mk n _

/-- Indicator formula for the `g`-coordinate of the degree-`n` coefficient of
`PaperLib.Group.completeGrowthSeries S`. -/
theorem coeff_coeff_completeGrowthSeries (S : Finset G) (n : ℕ) (g : G) :
    (PowerSeries.coeff n (completeGrowthSeries S)).coeff g =
      if g ∈ wordSphereFinset S n then 1 else 0 := by
  rw [coeff_completeGrowthSeries, _root_.MonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hg : g ∈ wordSphereFinset S n
  · rw [Finset.sum_eq_single g]
    · simp [hg]
    · intro b _ hbg; simp [_root_.MonoidAlgebra.coeff_single, Ne.symm hbg]
    · exact fun h ↦ (h hg).elim
  · rw [ite_eq_right hg]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have hbg : b ≠ g := fun h ↦ hg (h ▸ hb)
      simp [_root_.MonoidAlgebra.coeff_single, hbg]

/-- Constant coefficient of `completeGrowthSeries S` equals `1`. -/
@[simp]
theorem constantCoeff_completeGrowthSeries (S : Finset G) :
    PowerSeries.constantCoeff (completeGrowthSeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_completeGrowthSeries,
    wordSphereFinset_zero, Finset.sum_singleton, _root_.MonoidAlgebra.one_def]

end CompleteSeries

/-- The **numerical growth series** $\mathcal{G}_{S, \mathrm{num}}(X) = \sum_{n \ge 0} \sigma_S(n)
X^n \in \mathbb{N}\llbracket X \rrbracket$ of a group `G` with respect to a finite subset
`S : Finset G`. -/
noncomputable def numericalGrowthSeries (S : Finset G) : PowerSeries ℕ :=
  PowerSeries.mk fun n ↦ sphericalGrowth S n

/-- Degree-`n` coefficient of `numericalGrowthSeries S`. -/
@[simp, grind =]
theorem coeff_numericalGrowthSeries (S : Finset G) (n : ℕ) :
    PowerSeries.coeff n (numericalGrowthSeries S) = sphericalGrowth S n :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `numericalGrowthSeries S` equals `1`. -/
@[simp]
theorem constantCoeff_numericalGrowthSeries (S : Finset G) :
    PowerSeries.constantCoeff (numericalGrowthSeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_numericalGrowthSeries,
    sphericalGrowth_zero]

/-- Applying `PaperLib.MonoidAlgebra.augmentationHom ℕ G` to
`PaperLib.Group.completeGrowthSeries S` recovers `PaperLib.Group.numericalGrowthSeries S`. -/
theorem map_augmentationHom_completeGrowthSeries [DecidableEq G] (S : Finset G) :
    PowerSeries.map (PaperLib.MonoidAlgebra.augmentationHom ℕ G) (completeGrowthSeries S) =
      numericalGrowthSeries S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_completeGrowthSeries, coeff_numericalGrowthSeries, map_sum]
  simp

/-- Mapping `PaperLib.Group.numericalGrowthSeries S` along `Nat.castRingHom ℤ` recovers
`Group.sphericalGrowthSeries S`. -/
theorem map_natCast_numericalGrowthSeries (S : Finset G) :
    PowerSeries.map (Nat.castRingHom ℤ) (numericalGrowthSeries S) = sphericalGrowthSeries S := by
  ext n; simp

/-- When `Subgroup.closure (S : Set G)` is finite, `PaperLib.Group.completeGrowthSeries S`
coincides with a polynomial in `Polynomial (MonoidAlgebra ℕ G)`. -/
theorem completeGrowthSeries_eq_coe_polynomial [DecidableEq G] {S : Finset G}
    (hfin : (Subgroup.closure (S : Set G) : Set G).Finite) :
    ∃ p : Polynomial (_root_.MonoidAlgebra ℕ G),
      (p : PowerSeries (_root_.MonoidAlgebra ℕ G)) = completeGrowthSeries S := by
  let N : ℕ := hfin.toFinset.sup (wordLength (S : Set G))
  refine ⟨∑ k ∈ Finset.range (N + 1),
    Polynomial.C (PowerSeries.coeff k (completeGrowthSeries S)) * Polynomial.X ^ k, ?_⟩
  refine PowerSeries.ext fun n ↦ ?_
  have hsum :
      (∑ k ∈ Finset.range (N + 1),
        Polynomial.C (PowerSeries.coeff k (completeGrowthSeries S)) * Polynomial.X ^ k).coeff n =
      ∑ k ∈ Finset.range (N + 1),
        (Polynomial.C (PowerSeries.coeff k (completeGrowthSeries S)) * Polynomial.X ^ k).coeff n :=
    map_sum (Polynomial.lcoeff (_root_.MonoidAlgebra ℕ G) n) _ _
  rw [Polynomial.coeff_coe, hsum]
  by_cases hn : n ≤ N
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkn; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hkn)]
    · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim
  · have hempty : wordSphereFinset S n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      obtain ⟨hcl, _⟩ := mem_wordSphereFinset_iff.mp hg
      have hle := Finset.le_sup (f := wordLength (S : Set G)) (hfin.mem_toFinset.mpr hcl)
      omega
    rw [coeff_completeGrowthSeries, hempty, Finset.sum_empty]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- When `Subgroup.closure (S : Set G)` is finite, `PaperLib.Group.numericalGrowthSeries S`
coincides with a polynomial in `Polynomial ℕ`. -/
theorem numericalGrowthSeries_eq_coe_polynomial {S : Finset G}
    (hfin : (Subgroup.closure (S : Set G) : Set G).Finite) :
    ∃ p : Polynomial ℕ, (p : PowerSeries ℕ) = numericalGrowthSeries S := by
  classical
  obtain ⟨P, hP⟩ := completeGrowthSeries_eq_coe_polynomial hfin
  refine ⟨P.map (PaperLib.MonoidAlgebra.augmentationHom ℕ G), ?_⟩
  rw [← map_augmentationHom_completeGrowthSeries, ← hP]
  ext n
  simp

end GrowthSeries

/-! ### Semiring Rationality and Algebraicity Lattice -/

section Lattice

/-- A pair `(G, S)` is **complete `R`-rational** (`R[G]`-rational) if the base-changed complete
growth series in `PowerSeries (MonoidAlgebra R G)` is `R[G]`-rational. -/
@[expose] def IsCompleteRational (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    [DecidableEq G] (S : Finset G) : Prop :=
  PowerSeries.IsSemiringRational
    (PowerSeries.map (_root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R))
      (completeGrowthSeries S))

/-- Characterization of `IsCompleteRational R S` in terms of `PowerSeries.IsSemiringRational`. -/
@[grind =]
theorem isCompleteRational_iff (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    [DecidableEq G] (S : Finset G) :
    IsCompleteRational R S ↔
      PowerSeries.IsSemiringRational
        (PowerSeries.map (_root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R))
          (completeGrowthSeries S)) := Iff.rfl

/-- Over `ℕ`, `PaperLib.Group.IsCompleteRational ℕ S` is equivalent to `ℕ[G]`-rationality of
`PaperLib.Group.completeGrowthSeries S`. -/
theorem isCompleteRational_nat_iff {G : Type*} [_root_.Group G] [DecidableEq G] (S : Finset G) :
    IsCompleteRational ℕ S ↔ PowerSeries.IsSemiringRational (completeGrowthSeries S) := by
  have hid : _root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom ℕ) =
      RingHom.id (_root_.MonoidAlgebra ℕ G) := by
    rw [Subsingleton.elim (Nat.castRingHom ℕ) (RingHom.id ℕ), _root_.MonoidAlgebra.mapRingHom_id]
  rw [isCompleteRational_iff, hid, PowerSeries.map_id, id_eq]

/-- A pair `(G, S)` is **complete `R`-algebraic** (`R[G]`-algebraic) if the base-changed complete
growth series in `PowerSeries (MonoidAlgebra R G)` is `R[G]`-algebraic. -/
@[expose] def IsCompleteAlgebraic (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    [DecidableEq G] (S : Finset G) : Prop :=
  PowerSeries.IsSemiringAlgebraic
    (PowerSeries.map (_root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R))
      (completeGrowthSeries S))

/-- Characterization of `IsCompleteAlgebraic R S` in terms of `PowerSeries.IsSemiringAlgebraic`. -/
@[grind =]
theorem isCompleteAlgebraic_iff (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    [DecidableEq G] (S : Finset G) :
    IsCompleteAlgebraic R S ↔
      PowerSeries.IsSemiringAlgebraic
        (PowerSeries.map (_root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R))
          (completeGrowthSeries S)) := Iff.rfl

/-- Over `ℕ`, `PaperLib.Group.IsCompleteAlgebraic ℕ S` is equivalent to `ℕ[G]`-algebraicity of
`PaperLib.Group.completeGrowthSeries S`. -/
theorem isCompleteAlgebraic_nat_iff {G : Type*} [_root_.Group G] [DecidableEq G] (S : Finset G) :
    IsCompleteAlgebraic ℕ S ↔ PowerSeries.IsSemiringAlgebraic (completeGrowthSeries S) := by
  have hid : _root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom ℕ) =
      RingHom.id (_root_.MonoidAlgebra ℕ G) := by
    rw [Subsingleton.elim (Nat.castRingHom ℕ) (RingHom.id ℕ), _root_.MonoidAlgebra.mapRingHom_id]
  rw [isCompleteAlgebraic_iff, hid, PowerSeries.map_id, id_eq]

/-- A pair `(G, S)` is **numerical `R`-rational** if the base-changed numerical growth series in
`PowerSeries R` is `R`-rational. -/
@[expose] def IsNumericalRational (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    (S : Finset G) : Prop :=
  PowerSeries.IsSemiringRational (PowerSeries.map (Nat.castRingHom R) (numericalGrowthSeries S))

/-- Characterization of `IsNumericalRational R S` in terms of `PowerSeries.IsSemiringRational`. -/
@[grind =]
theorem isNumericalRational_iff (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    (S : Finset G) :
    IsNumericalRational R S ↔
      PowerSeries.IsSemiringRational
        (PowerSeries.map (Nat.castRingHom R) (numericalGrowthSeries S)) := Iff.rfl

/-- Over `ℕ`, `PaperLib.Group.IsNumericalRational ℕ S` is equivalent to `ℕ`-rationality of
`PaperLib.Group.numericalGrowthSeries S`. -/
theorem isNumericalRational_nat_iff {G : Type*} [_root_.Group G] (S : Finset G) :
    IsNumericalRational ℕ S ↔ PowerSeries.IsSemiringRational (numericalGrowthSeries S) := by
  rw [isNumericalRational_iff, Subsingleton.elim (Nat.castRingHom ℕ) (RingHom.id ℕ),
    PowerSeries.map_id, id_eq]

/-- Over `ℤ`, `PaperLib.Group.IsNumericalRational ℤ S` is equivalent to `ℤ`-rationality of
`Group.sphericalGrowthSeries S`. -/
theorem isNumericalRational_int_iff {G : Type*} [_root_.Group G] (S : Finset G) :
    IsNumericalRational ℤ S ↔ PowerSeries.IsSemiringRational (sphericalGrowthSeries S) := by
  rw [isNumericalRational_iff, map_natCast_numericalGrowthSeries]

/-- A pair `(G, S)` is **numerical `R`-algebraic** if the base-changed numerical growth series in
`PowerSeries R` is `R`-algebraic. -/
@[expose] def IsNumericalAlgebraic (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    (S : Finset G) : Prop :=
  PowerSeries.IsSemiringAlgebraic (PowerSeries.map (Nat.castRingHom R) (numericalGrowthSeries S))

/-- Characterization of `IsNumericalAlgebraic R S` in terms of
`PowerSeries.IsSemiringAlgebraic`. -/
@[grind =]
theorem isNumericalAlgebraic_iff (R : Type*) [Semiring R] {G : Type*} [_root_.Group G]
    (S : Finset G) :
    IsNumericalAlgebraic R S ↔
      PowerSeries.IsSemiringAlgebraic
        (PowerSeries.map (Nat.castRingHom R) (numericalGrowthSeries S)) := Iff.rfl

/-- Over `ℕ`, `PaperLib.Group.IsNumericalAlgebraic ℕ S` is equivalent to `ℕ`-algebraicity of
`PaperLib.Group.numericalGrowthSeries S`. -/
theorem isNumericalAlgebraic_nat_iff {G : Type*} [_root_.Group G] (S : Finset G) :
    IsNumericalAlgebraic ℕ S ↔ PowerSeries.IsSemiringAlgebraic (numericalGrowthSeries S) := by
  rw [isNumericalAlgebraic_iff, Subsingleton.elim (Nat.castRingHom ℕ) (RingHom.id ℕ),
    PowerSeries.map_id, id_eq]

/-- Over `ℤ`, `PaperLib.Group.IsNumericalAlgebraic ℤ S` is equivalent to `ℤ`-algebraicity of
`Group.sphericalGrowthSeries S`. -/
theorem isNumericalAlgebraic_int_iff {G : Type*} [_root_.Group G] (S : Finset G) :
    IsNumericalAlgebraic ℤ S ↔ PowerSeries.IsSemiringAlgebraic (sphericalGrowthSeries S) := by
  rw [isNumericalAlgebraic_iff, map_natCast_numericalGrowthSeries]

/-- Complete `R`-rationality implies complete `R`-algebraicity. -/
theorem IsCompleteRational.isCompleteAlgebraic {R G : Type*} [Semiring R] [_root_.Group G]
    [DecidableEq G] {S : Finset G} (h : IsCompleteRational R S) : IsCompleteAlgebraic R S :=
  h.isSemiringAlgebraic

/-- Numerical `R`-rationality implies numerical `R`-algebraicity. -/
theorem IsNumericalRational.isNumericalAlgebraic {R G : Type*} [Semiring R] [_root_.Group G]
    {S : Finset G} (h : IsNumericalRational R S) : IsNumericalAlgebraic R S :=
  h.isSemiringAlgebraic

private theorem map_augmentationHom_cast_completeGrowthSeries {R G : Type*} [Semiring R]
    [_root_.Group G] [DecidableEq G] (S : Finset G) :
    PowerSeries.map (PaperLib.MonoidAlgebra.augmentationHom R G)
        (PowerSeries.map (_root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R))
          (completeGrowthSeries S)) =
      PowerSeries.map (Nat.castRingHom R) (numericalGrowthSeries S) := by
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp,
    PaperLib.MonoidAlgebra.augmentationHom_comp_mapRingHom, PowerSeries.map_comp,
    RingHom.comp_apply, map_augmentationHom_completeGrowthSeries]

/-- Complete `R`-rationality implies numerical `R`-rationality via `augmentationHom`. -/
theorem IsCompleteRational.isNumericalRational {R G : Type*} [Semiring R] [_root_.Group G]
    [DecidableEq G] {S : Finset G} (h : IsCompleteRational R S) : IsNumericalRational R S := by
  rw [isNumericalRational_iff, ← map_augmentationHom_cast_completeGrowthSeries]
  exact h.map (PaperLib.MonoidAlgebra.augmentationHom R G)

/-- Complete `R`-algebraicity implies numerical `R`-algebraicity via `augmentationHom`. -/
theorem IsCompleteAlgebraic.isNumericalAlgebraic {R G : Type*} [Semiring R] [_root_.Group G]
    [DecidableEq G] {S : Finset G} (h : IsCompleteAlgebraic R S) : IsNumericalAlgebraic R S := by
  rw [isNumericalAlgebraic_iff, ← map_augmentationHom_cast_completeGrowthSeries]
  exact h.map (PaperLib.MonoidAlgebra.augmentationHom R G)

private theorem mapRingHom_comp_natCastRingHom {R R' G : Type*} [Semiring R] [Semiring R']
    [Monoid G] (φ : R →+* R') :
    (_root_.MonoidAlgebra.mapRingHom G φ).comp
        (_root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R)) =
      _root_.MonoidAlgebra.mapRingHom G (Nat.castRingHom R') := by
  rw [← _root_.MonoidAlgebra.mapRingHom_comp,
    Subsingleton.elim (φ.comp (Nat.castRingHom R)) (Nat.castRingHom R')]

/-- Base change of complete rationality along any semiring homomorphism `φ : R →+* R'`. -/
theorem IsCompleteRational.of_ringHom {R R' G : Type*} [Semiring R] [Semiring R'] [_root_.Group G]
    [DecidableEq G] (φ : R →+* R') {S : Finset G} (h : IsCompleteRational R S) :
    IsCompleteRational R' S := by
  have hmap := h.map (_root_.MonoidAlgebra.mapRingHom G φ)
  rwa [← RingHom.comp_apply, ← PowerSeries.map_comp, mapRingHom_comp_natCastRingHom] at hmap

/-- Base change of complete algebraicity along any semiring homomorphism `φ : R →+* R'`. -/
theorem IsCompleteAlgebraic.of_ringHom {R R' G : Type*} [Semiring R] [Semiring R']
    [_root_.Group G] [DecidableEq G] (φ : R →+* R') {S : Finset G}
    (h : IsCompleteAlgebraic R S) : IsCompleteAlgebraic R' S := by
  have hmap := h.map (_root_.MonoidAlgebra.mapRingHom G φ)
  rwa [← RingHom.comp_apply, ← PowerSeries.map_comp, mapRingHom_comp_natCastRingHom] at hmap

/-- Base change of numerical rationality along any semiring homomorphism `φ : R →+* R'`. -/
theorem IsNumericalRational.of_ringHom {R R' G : Type*} [Semiring R] [Semiring R'] [_root_.Group G]
    (φ : R →+* R') {S : Finset G} (h : IsNumericalRational R S) : IsNumericalRational R' S := by
  have hmap := h.map φ
  rwa [← RingHom.comp_apply, ← PowerSeries.map_comp,
    Subsingleton.elim (φ.comp (Nat.castRingHom R)) (Nat.castRingHom R')] at hmap

/-- Base change of numerical algebraicity along any semiring homomorphism `φ : R →+* R'`. -/
theorem IsNumericalAlgebraic.of_ringHom {R R' G : Type*} [Semiring R] [Semiring R']
    [_root_.Group G] (φ : R →+* R') {S : Finset G} (h : IsNumericalAlgebraic R S) :
    IsNumericalAlgebraic R' S := by
  have hmap := h.map φ
  rwa [← RingHom.comp_apply, ← PowerSeries.map_comp,
    Subsingleton.elim (φ.comp (Nat.castRingHom R)) (Nat.castRingHom R')] at hmap

/-- Complete `ℕ`-rationality implies complete `ℤ`-rationality. -/
theorem IsCompleteRational.nat_to_int {G : Type*} [_root_.Group G] [DecidableEq G] {S : Finset G}
    (h : IsCompleteRational ℕ S) : IsCompleteRational ℤ S :=
  h.of_ringHom (Nat.castRingHom ℤ)

/-- Complete `ℕ`-algebraicity implies complete `ℤ`-algebraicity. -/
theorem IsCompleteAlgebraic.nat_to_int {G : Type*} [_root_.Group G] [DecidableEq G] {S : Finset G}
    (h : IsCompleteAlgebraic ℕ S) : IsCompleteAlgebraic ℤ S :=
  h.of_ringHom (Nat.castRingHom ℤ)

/-- Numerical `ℕ`-rationality implies numerical `ℤ`-rationality. -/
theorem IsNumericalRational.nat_to_int {G : Type*} [_root_.Group G] {S : Finset G}
    (h : IsNumericalRational ℕ S) : IsNumericalRational ℤ S :=
  h.of_ringHom (Nat.castRingHom ℤ)

/-- Numerical `ℕ`-algebraicity implies numerical `ℤ`-algebraicity. -/
theorem IsNumericalAlgebraic.nat_to_int {G : Type*} [_root_.Group G] {S : Finset G}
    (h : IsNumericalAlgebraic ℕ S) : IsNumericalAlgebraic ℤ S :=
  h.of_ringHom (Nat.castRingHom ℤ)

end Lattice

/-! ### Monomial Automaton Word-Length Certification and Cycle-Pumping Lemma -/

section Pumping

/-- **Monomial automaton geodesic certification**: if a cycle-proper `ℕ[G][X]`-automaton `A` with
monomial edge weights `C (single (w e) 1) * X ^ d e` recognizes `completeGrowthSeries S` between
`I` and `T`, then every path `γ` from `I` to `T` evaluates into `wordSphereFinset S (pathDeg d γ)`.
-/
theorem pathGroupProd_mem_wordSphereFinset {G V : Type*} [_root_.Group G] [DecidableEq G]
    [Fintype V] [DecidableEq V] {S : Finset G}
    {A : _root_.PowerSeries.WeightedAutomaton (_root_.MonoidAlgebra ℕ G) V}
    (hA : A.IsCycleProper) (w : A.Edge → G) (d : A.Edge → ℕ)
    (hw : ∀ e : A.Edge,
      A.weight e = Polynomial.C (_root_.MonoidAlgebra.single (w e) 1) * Polynomial.X ^ d e)
    {I T : V} (hrec : A.recognizedSeries I T = completeGrowthSeries S)
    (γ : A.AutomatonPath I T) :
    pathGroupProd w γ ∈ wordSphereFinset S (pathDeg d γ) := by
  let n : ℕ := pathDeg d γ
  let k : ℕ := γ.length
  let m : ℕ := max (k + 1) ((n + 1) * Fintype.card V)
  have hm_le : (n + 1) * Fintype.card V ≤ m := le_max_right _ _
  have hk_lt : k < m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
  have hcoeff := congrArg (fun x : _root_.MonoidAlgebra ℕ G ↦ x.coeff (pathGroupProd w γ))
    ((hA.coeff_recognizedSeries_eq_sum_paths I T hm_le).symm.trans
      (congrArg (PowerSeries.coeff n) hrec))
  rw [coeff_coeff_completeGrowthSeries] at hcoeff
  have hpos : 1 ≤ ((∑ r ∈ Finset.range m,
      ∑ p : A.PathOfLength r I T, p.1.pathWeight.coeff n).coeff (pathGroupProd w γ)) := by
    rw [_root_.MonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr hk_lt))
    rw [_root_.MonoidAlgebra.coeff_sum, Finset.sum_apply']
    let p₀ : A.PathOfLength k I T := ⟨γ, rfl⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀))
    change 1 ≤ (γ.pathWeight.coeff n).coeff (pathGroupProd w γ)
    rw [pathWeight_eq_monomial w d hw γ, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
      _root_.MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  by_contra hnot
  rw [ite_eq_right hnot] at hcoeff
  omega

/-- Every path from `I` to `T` in a cycle-proper monomial `ℕ[G][X]`-automaton recognizing
`completeGrowthSeries S` has `wordLength (S : Set G) (pathGroupProd w γ) = pathDeg d γ`. -/
theorem wordLength_pathGroupProd_eq_pathDeg {G V : Type*} [_root_.Group G] [DecidableEq G]
    [Fintype V] [DecidableEq V] {S : Finset G}
    {A : _root_.PowerSeries.WeightedAutomaton (_root_.MonoidAlgebra ℕ G) V}
    (hA : A.IsCycleProper) (w : A.Edge → G) (d : A.Edge → ℕ)
    (hw : ∀ e : A.Edge,
      A.weight e = Polynomial.C (_root_.MonoidAlgebra.single (w e) 1) * Polynomial.X ^ d e)
    {I T : V} (hrec : A.recognizedSeries I T = completeGrowthSeries S)
    (γ : A.AutomatonPath I T) :
    wordLength (S : Set G) (pathGroupProd w γ) = pathDeg d γ :=
  (mem_wordSphereFinset_iff.mp (pathGroupProd_mem_wordSphereFinset hA w d hw hrec γ)).2

/-- Conversely, every element `g ∈ Subgroup.closure (S : Set G)` is realized by a path from `I` to
`T` of degree `wordLength (S : Set G) g` in any cycle-proper monomial `ℕ[G][X]`-automaton
recognizing `completeGrowthSeries S`. -/
theorem exists_automatonPath_of_mem_closure {G V : Type*} [_root_.Group G] [DecidableEq G]
    [Fintype V] [DecidableEq V] {S : Finset G}
    {A : _root_.PowerSeries.WeightedAutomaton (_root_.MonoidAlgebra ℕ G) V}
    (hA : A.IsCycleProper) (w : A.Edge → G) (d : A.Edge → ℕ)
    (hw : ∀ e : A.Edge,
      A.weight e = Polynomial.C (_root_.MonoidAlgebra.single (w e) 1) * Polynomial.X ^ d e)
    {I T : V} (hrec : A.recognizedSeries I T = completeGrowthSeries S)
    {g : G} (hg : g ∈ Subgroup.closure (S : Set G)) :
    ∃ γ : A.AutomatonPath I T,
      pathGroupProd w γ = g ∧ pathDeg d γ = wordLength (S : Set G) g := by
  let n : ℕ := wordLength (S : Set G) g
  have hmem : g ∈ wordSphereFinset S n := mem_wordSphereFinset_iff.mpr ⟨hg, rfl⟩
  have hcoeff := congrArg (fun x : _root_.MonoidAlgebra ℕ G ↦ x.coeff g)
    ((hA.coeff_recognizedSeries_eq_sum_paths I T (le_refl ((n + 1) * Fintype.card V))).symm.trans
      (congrArg (PowerSeries.coeff n) hrec))
  rw [coeff_coeff_completeGrowthSeries, ite_eq_left hmem, _root_.MonoidAlgebra.coeff_sum,
    Finset.sum_apply'] at hcoeff
  have hne : ∑ k ∈ Finset.range ((n + 1) * Fintype.card V),
      (∑ p : A.PathOfLength k I T, p.1.pathWeight.coeff n).coeff g ≠ 0 := by omega
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [_root_.MonoidAlgebra.coeff_sum, Finset.sum_apply'] at hk
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [pathWeight_eq_monomial w d hw p.1, Polynomial.coeff_C_mul_X_pow] at hp
  by_cases hdeg : n = pathDeg d p.1
  · rw [ite_eq_left hdeg, _root_.MonoidAlgebra.coeff_single, Finsupp.single_apply] at hp
    by_cases hprod : pathGroupProd w p.1 = g
    · exact ⟨p.1, hprod, hdeg.symm⟩
    · rw [ite_eq_right hprod] at hp; exact (hp rfl).elim
  · rw [ite_eq_right hdeg, _root_.MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hp
    exact (hp rfl).elim

private theorem wordLength_pathGroupProd_le {G V : Type*} [_root_.Group G] [Fintype V] {S : Set G}
    (hGen : Subgroup.closure S = ⊤)
    {A : _root_.PowerSeries.WeightedAutomaton (_root_.MonoidAlgebra ℕ G) V}
    (w : A.Edge → G) {M : ℕ} (hM : ∀ e : A.Edge, wordLength S (w e) ≤ M)
    {u v : V} (p : A.AutomatonPath u v) :
    wordLength S (pathGroupProd w p) ≤ p.length * M := by
  induction p with
  | nil => simp
  | cons e hsrc hdst q ih =>
    rw [pathGroupProd_cons, _root_.PowerSeries.WeightedAutomaton.AutomatonPath.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact (wordLength_mul_le hGen _ _).trans (Nat.add_le_add (hM e) ih)

private theorem tendsto_wordLength_pow_div_atTop {G : Type*} [_root_.Group G] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) {u v : G} {τ : ℕ}
    (hpump : ∀ n : ℕ, wordLength S (u * v ^ n) = wordLength S u + n * τ) :
    Tendsto (fun n : ℕ ↦ (wordLength S (v ^ n) : ℝ) / (n : ℝ)) atTop (𝓝 (τ : ℝ)) := by
  have hzero : Tendsto (fun n : ℕ ↦ (τ : ℝ) + (2 * (wordLength S u : ℝ)) * ((n : ℝ))⁻¹)
      atTop (𝓝 (τ : ℝ)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have htri := wordLength_mul_le hGen u (v ^ n)
    rw [hpump n] at htri
    have hlo : n * τ ≤ wordLength S (v ^ n) := by omega
    rw [le_div_iff₀ hn_pos]
    have hlo_real : ((n * τ : ℕ) : ℝ) ≤ (wordLength S (v ^ n) : ℝ) := by exact_mod_cast hlo
    linarith [show ((n * τ : ℕ) : ℝ) = (τ : ℝ) * (n : ℝ) by push_cast; ring]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have htri : wordLength S (v ^ n) ≤ wordLength S u + wordLength S (u * v ^ n) := by
      have h := wordLength_mul_le hGen u⁻¹ (u * v ^ n)
      rwa [inv_mul_cancel_left, wordLength_inv] at h
    rw [hpump n] at htri
    have hhi : wordLength S (v ^ n) ≤ n * τ + 2 * wordLength S u := by omega
    have hhi_real : (wordLength S (v ^ n) : ℝ) ≤ (n : ℝ) * (τ : ℝ) + 2 * (wordLength S u : ℝ) := by
      exact_mod_cast hhi
    calc
      (wordLength S (v ^ n) : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * (τ : ℝ) + 2 * (wordLength S u : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hhi_real hn_pos.le
      _ = (τ : ℝ) + (2 * (wordLength S u : ℝ)) * ((n : ℝ))⁻¹ := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne', div_eq_mul_inv]

/-- **Pumping lemma with translation numbers** for complete `ℕ[G]`-rational groups: if `S` generates
`G` and `(G, S)` is complete `ℕ`-rational, then there exists `D > 0` such that all but finitely many
`g ∈ G` factor as `g = u * v` with `v ≠ 1`, `wordLength S v ≤ D`, and `wordLength S (u * v ^ n) =
wordLength S u + n * τ` (`τ > 0`) for all `n : ℕ`, where `τ = lim_{n → ∞} wordLength S (v ^ n) / n`.
-/
theorem exists_pump_of_isCompleteRational_nat {G : Type*} [_root_.Group G] [DecidableEq G]
    {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤) (hrat : IsCompleteRational ℕ S) :
    ∃ D : ℕ, 0 < D ∧
      {g : G | ¬ ∃ (u v : G) (τ : ℕ),
        g = u * v ∧ v ≠ 1 ∧ 0 < τ ∧ wordLength (S : Set G) v ≤ D ∧
        (∀ n : ℕ, wordLength (S : Set G) (u * v ^ n) = wordLength (S : Set G) u + n * τ) ∧
        Tendsto (fun n : ℕ ↦ (wordLength (S : Set G) (v ^ n) : ℝ) / (n : ℝ))
          atTop (𝓝 (τ : ℝ))}.Finite := by
  -- Step 1: Extract a cycle-proper monomial automaton recognizing `completeGrowthSeries S`.
  obtain ⟨V, _, _, A, I, T, hA, hmono, hrec⟩ :=
    ((isCompleteRational_nat_iff S).mp hrat).exists_monomial_weightedAutomaton
  choose w d hw using hmono
  let M : ℕ := max 1 (Finset.univ.sup fun e : A.Edge ↦ wordLength (S : Set G) (w e))
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM_edge : ∀ e : A.Edge, wordLength (S : Set G) (w e) ≤ M := fun e ↦
    (Finset.le_sup (f := fun e' : A.Edge ↦ wordLength (S : Set G) (w e'))
      (Finset.mem_univ e)).trans (le_max_right _ _)
  let D : ℕ := 2 * (Fintype.card V + 1) * M
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hM_pos
  -- Step 2: Cover all exceptions by paths of length `< |V|` and decompose long paths.
  let shortFinset : Finset G :=
    (Finset.range (Fintype.card V)).biUnion fun k ↦
      Finset.univ.image fun p : A.PathOfLength k I T ↦ pathGroupProd w p.1
  refine ⟨D, hD_pos, shortFinset.finite_toSet.subset fun g hg ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hg
  obtain ⟨γ, hγ_prod, _⟩ := exists_automatonPath_of_mem_closure hA w d hw hrec
    (hGen ▸ Subgroup.mem_top g)
  by_cases hshort : γ.length < Fintype.card V
  · rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨γ.length, Finset.mem_range.mpr hshort,
      Finset.mem_image.mpr ⟨⟨γ, rfl⟩, Finset.mem_univ _, hγ_prod⟩⟩
  · -- Step 3: Apply the pigeonhole suffix cycle decomposition `γ = α β δ` and pump `β`.
    exfalso; apply hg
    obtain ⟨v₀, α, β, δ, hβ_len, hβδ_le, hγ_eq⟩ := γ.exists_suffix_cycle_decomp (not_lt.mp hshort)
    let u : G := pathGroupProd w α * pathGroupProd w δ
    let v : G := (pathGroupProd w δ)⁻¹ * pathGroupProd w β * pathGroupProd w δ
    let τ : ℕ := pathDeg d β
    have hτ_pos : 0 < τ := by
      by_contra! hτ0
      have hτ_eq : pathDeg d β = 0 := Nat.le_zero.mp hτ0
      have hc0 := hA v₀ β hβ_len
      rw [pathWeight_eq_monomial w d hw β, hτ_eq, pow_zero, mul_one, Polynomial.coeff_C_zero]
        at hc0
      have h1 : (_root_.MonoidAlgebra.single (pathGroupProd w β) (1 : ℕ)).coeff
          (pathGroupProd w β) = 0 := by rw [hc0]; rfl
      simp [_root_.MonoidAlgebra.coeff_single] at h1
    have hpump : ∀ n : ℕ, wordLength (S : Set G) (u * v ^ n) =
        wordLength (S : Set G) u + n * τ := fun n ↦ by
      let γn : A.AutomatonPath I T := α.append ((β.iterate n).append δ)
      have hconj : ∀ m : ℕ, v ^ m =
          (pathGroupProd w δ)⁻¹ * (pathGroupProd w β) ^ m * pathGroupProd w δ := fun m ↦ by
        simpa [v] using conj_pow (a := (pathGroupProd w δ)⁻¹) (b := pathGroupProd w β) (i := m)
      have hγn_prod : pathGroupProd w γn = u * v ^ n := by
        simp [γn, u, hconj n, mul_assoc]
      have hγn_deg : pathDeg d γn = pathDeg d (α.append δ) + n * τ := by
        simp only [γn, τ, pathDeg_append, pathDeg_iterate]
        omega
      have hu_len : wordLength (S : Set G) u = pathDeg d (α.append δ) := by
        simpa [u] using wordLength_pathGroupProd_eq_pathDeg hA w d hw hrec (α.append δ)
      have hγn_len := wordLength_pathGroupProd_eq_pathDeg hA w d hw hrec γn
      rw [← hγn_prod, hγn_len, hγn_deg, hu_len]
    -- Step 4: Verify `g = u * v`, `v ≠ 1`, `wordLength S v ≤ D`, and translation limit.
    have hg_eq : g = u * v := by
      rw [← hγ_prod, hγ_eq]
      simp [u, v, mul_assoc]
    have hv_ne : v ≠ 1 := fun hv1 ↦ by
      have h1 := hpump 1
      rw [hv1, pow_one, mul_one, one_mul] at h1
      omega
    have hv_len : wordLength (S : Set G) v ≤ D := by
      have h1 := wordLength_mul_le hGen ((pathGroupProd w δ)⁻¹ * pathGroupProd w β)
        (pathGroupProd w δ)
      have h2 := wordLength_mul_le hGen (pathGroupProd w δ)⁻¹ (pathGroupProd w β)
      rw [wordLength_inv] at h2
      have hβ_w := wordLength_pathGroupProd_le hGen w hM_edge β
      have hδ_w := wordLength_pathGroupProd_le hGen w hM_edge δ
      calc
        wordLength (S : Set G) v
          ≤ 2 * wordLength (S : Set G) (pathGroupProd w δ) +
              wordLength (S : Set G) (pathGroupProd w β) := by dsimp [v]; omega
        _ ≤ 2 * (δ.length * M) + β.length * M := by omega
        _ ≤ 2 * (β.length + δ.length) * M := by nlinarith
        _ ≤ 2 * (Fintype.card V + 1) * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 (by omega))
    exact ⟨u, v, τ, hg_eq, hv_ne, hτ_pos, hv_len, hpump,
      tendsto_wordLength_pow_div_atTop hGen hpump⟩

end Pumping

/-! ### Dead-End and Saddle-Element Obstructions to Complete `ℕ[G]`-Rationality -/

section Obstructions

/-- **Deep-pocket obstruction to complete `ℕ[G]`-rationality**: an infinite group `G` generated by a
finite subset `S` with deep pockets cannot have an `ℕ[G]`-rational complete growth series. -/
theorem not_isCompleteRational_nat_of_hasDeepPockets {G : Type*} [_root_.Group G] [DecidableEq G]
    [Infinite G] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    (hdeep : HasDeepPockets (fun x ↦ (wordLength (S : Set G) x : ℝ))) :
    ¬ IsCompleteRational ℕ S := by
  intro hrat
  -- Step 1: Obtain pumping threshold `D` and finite exceptional set, then pick a deep dead end.
  obtain ⟨D, _, hfin⟩ := exists_pump_of_isCompleteRational_nat hGen hrat
  let L : ℕ := hfin.toFinset.sup (wordLength (S : Set G))
  let R : ℕ := max D (2 * (L + 1))
  obtain ⟨g, hg⟩ := hdeep (R : ℝ)
  have hg_not_exc : g ∉ hfin.toFinset := fun hmem ↦ by
    have hle_L : wordLength (S : Set G) g ≤ L :=
      Finset.le_sup (f := wordLength (S : Set G)) hmem
    have hg_2L : IsDeadEnd (fun x ↦ (wordLength (S : Set G) x : ℝ))
        ((2 * (L + 1) : ℕ) : ℝ) g :=
      hg.mono (Nat.cast_le.mpr (le_max_right D _))
    have hge_L : L + 1 ≤ wordLength (S : Set G) g :=
      le_wordLength_of_isDeadEnd hGen S.finite_toSet hg_2L
    omega
  -- Step 2: Pump `g = u * v` to `u * v ^ 2`, contradicting the dead-end inequality at depth `D`.
  have hg_pump : ∃ (u v : G) (τ : ℕ),
      g = u * v ∧ v ≠ 1 ∧ 0 < τ ∧ wordLength (S : Set G) v ≤ D ∧
      (∀ n : ℕ, wordLength (S : Set G) (u * v ^ n) = wordLength (S : Set G) u + n * τ) ∧
      Tendsto (fun n : ℕ ↦ (wordLength (S : Set G) (v ^ n) : ℝ) / (n : ℝ))
        atTop (𝓝 (τ : ℝ)) := by
    by_contra hnot
    exact hg_not_exc (hfin.mem_toFinset.mpr hnot)
  obtain ⟨u, v, τ, rfl, _, hτ_pos, hv_le, hpump, _⟩ := hg_pump
  have hdead_D : IsDeadEnd (fun x ↦ (wordLength (S : Set G) x : ℝ)) (D : ℝ) (u * v) :=
    hg.mono (Nat.cast_le.mpr (le_max_left D _))
  have hstep_nat : wordLength (S : Set G) (u * v * v) ≤ wordLength (S : Set G) (u * v) :=
    Nat.cast_le.mp (hdead_D v (Nat.cast_le.mpr hv_le))
  have h1 := hpump 1
  have h2 := hpump 2
  rw [pow_one] at h1
  rw [sq, ← mul_assoc] at h2
  omega

/-- **Saddle-element obstruction to complete `ℕ[G]`-rationality**: if `S` generates `G` and `G`
admits an injective sequence `g : ℕ → G` such that `g n` is a saddle element of depth at least `n`,
then `(G, S)` is not complete `ℕ`-rational. -/
theorem not_isCompleteRational_nat_of_saddle_seq {G : Type*} [_root_.Group G] [DecidableEq G]
    {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤) {g : ℕ → G}
    (hinj : Function.Injective g)
    (hsad : ∀ n : ℕ, IsSaddleElement (fun x ↦ (wordLength (S : Set G) x : ℝ)) (n : ℝ) (g n)) :
    ¬ IsCompleteRational ℕ S := by
  intro hrat
  obtain ⟨D, _, hfin⟩ := exists_pump_of_isCompleteRational_nat hGen hrat
  have hmaps : ∀ k : ℕ, g (D + k) ∈ {x : G | ¬ ∃ (u v : G) (τ : ℕ),
      x = u * v ∧ v ≠ 1 ∧ 0 < τ ∧ wordLength (S : Set G) v ≤ D ∧
      (∀ n : ℕ, wordLength (S : Set G) (u * v ^ n) = wordLength (S : Set G) u + n * τ) ∧
      Tendsto (fun n : ℕ ↦ (wordLength (S : Set G) (v ^ n) : ℝ) / (n : ℝ))
        atTop (𝓝 (τ : ℝ))} := by
    rintro k ⟨u, v, τ, hguv, _, hτ_pos, hv_le, hpump, _⟩
    have hsad_D : IsSaddleElement (fun x ↦ (wordLength (S : Set G) x : ℝ)) (D : ℝ) (u * v) :=
      hguv ▸ (hsad (D + k)).mono (Nat.cast_le.mpr (Nat.le_add_right D k))
    have heq : wordLength (S : Set G) (u * v * v) = wordLength (S : Set G) (u * v * v⁻¹) :=
      Nat.cast_inj.mp (hsad_D v (Nat.cast_le.mpr hv_le))
    have h0 := hpump 0
    have h2 := hpump 2
    rw [pow_zero, mul_one] at h0
    rw [sq, ← mul_assoc] at h2
    rw [mul_inv_cancel_right] at heq
    omega
  exact (Set.infinite_of_injective_forall_mem (fun a b hab ↦ by have := hinj hab; omega) hmaps) hfin

end Obstructions

/-! ### Context-Free Complete Growth Cross-Sections and Concrete Witnesses -/

section ContextFreeCrossSection

/-- Product-sum evaluation `List α → G × ℕ` sending a word over `α` to the ordered product of its
`G`-labels and the sum of its `ℕ`-weights. -/
@[expose] def growthEval {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ)
    (w : List α) : G × ℕ :=
  ((w.map stepG).prod, (w.map stepN).sum)

/-- First coordinate of `PaperLib.Group.growthEval`: ordered product of `G`-labels. -/
theorem growthEval_fst {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ) (w : List α) :
    (growthEval stepG stepN w).1 = (w.map stepG).prod := rfl

/-- Second coordinate of `PaperLib.Group.growthEval`: sum of `ℕ`-weights. -/
theorem growthEval_snd {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ) (w : List α) :
    (growthEval stepG stepN w).2 = (w.map stepN).sum := rfl

/-- `growthEval` maps the empty word to `(1, 0)`. -/
@[simp, grind =]
theorem growthEval_nil {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ) :
    growthEval stepG stepN [] = (1, 0) := rfl

/-- `growthEval` maps a singleton word `[a]` to `(stepG a, stepN a)`. -/
@[grind =]
theorem growthEval_singleton {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ) (a : α) :
    growthEval stepG stepN [a] = (stepG a, stepN a) := by
  simp [growthEval]

/-- `growthEval` on a cons word `a :: w`. -/
@[simp, grind =]
theorem growthEval_cons {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ)
    (a : α) (w : List α) :
    growthEval stepG stepN (a :: w) =
      (stepG a * (growthEval stepG stepN w).1, stepN a + (growthEval stepG stepN w).2) := by
  simp [growthEval]

/-- `growthEval` is multiplicative in the first coordinate and additive in the second under list
concatenation. -/
@[simp]
theorem growthEval_append {α G : Type*} [Monoid G] (stepG : α → G) (stepN : α → ℕ)
    (u v : List α) :
    growthEval stepG stepN (u ++ v) =
      ((growthEval stepG stepN u).1 * (growthEval stepG stepN v).1,
        (growthEval stepG stepN u).2 + (growthEval stepG stepN v).2) := by
  simp [growthEval]

/-- A language `L : Language α` is a **context-free complete growth cross-section** for `(G, S)`
with respect to `(stepG, stepN)` if `L` is context-free and `growthEval stepG stepN` maps `L`
bijectively onto `{(g, wordLength S g) | g ∈ Subgroup.closure S}`. -/
@[expose] def IsCFCompleteGrowthCrossSection {α G : Type*} [_root_.Group G] (S : Finset G)
    (stepG : α → G) (stepN : α → ℕ) (L : Language α) : Prop :=
  L.IsContextFree ∧ Set.InjOn (growthEval stepG stepN) L ∧
    growthEval stepG stepN '' L =
      {p : G × ℕ | p.1 ∈ Subgroup.closure (S : Set G) ∧ p.2 = wordLength (S : Set G) p.1}

/-- Unfolded characterization of `IsCFCompleteGrowthCrossSection`. -/
theorem isCFCompleteGrowthCrossSection_iff {α G : Type*} [_root_.Group G] (S : Finset G)
    (stepG : α → G) (stepN : α → ℕ) (L : Language α) :
    IsCFCompleteGrowthCrossSection S stepG stepN L ↔
      L.IsContextFree ∧ Set.InjOn (growthEval stepG stepN) L ∧
        growthEval stepG stepN '' L =
          {p : G × ℕ | p.1 ∈ Subgroup.closure (S : Set G) ∧ p.2 = wordLength (S : Set G) p.1} :=
  Iff.rfl

/-- A context-free complete growth cross-section language is context-free. -/
theorem IsCFCompleteGrowthCrossSection.isContextFree {α G : Type*} [_root_.Group G] {S : Finset G}
    {stepG : α → G} {stepN : α → ℕ} {L : Language α}
    (h : IsCFCompleteGrowthCrossSection S stepG stepN L) : L.IsContextFree := h.1

/-- Evaluation is injective on any context-free complete growth cross-section. -/
theorem IsCFCompleteGrowthCrossSection.injOn {α G : Type*} [_root_.Group G] {S : Finset G}
    {stepG : α → G} {stepN : α → ℕ} {L : Language α}
    (h : IsCFCompleteGrowthCrossSection S stepG stepN L) : Set.InjOn (growthEval stepG stepN) L :=
  h.2.1

/-- Image of a context-free complete growth cross-section under `growthEval`. -/
theorem IsCFCompleteGrowthCrossSection.image_eq {α G : Type*} [_root_.Group G] {S : Finset G}
    {stepG : α → G} {stepN : α → ℕ} {L : Language α}
    (h : IsCFCompleteGrowthCrossSection S stepG stepN L) :
    growthEval stepG stepN '' L =
      {p : G × ℕ | p.1 ∈ Subgroup.closure (S : Set G) ∧ p.2 = wordLength (S : Set G) p.1} :=
  h.2.2

/-- When `S` generates `G`, a context-free complete growth cross-section evaluates bijectively onto
the graph `{(g, wordLength S g) | g : G}`. -/
theorem isCFCompleteGrowthCrossSection_iff_of_closure_eq_top {α G : Type*} [_root_.Group G]
    {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    (stepG : α → G) (stepN : α → ℕ) (L : Language α) :
    IsCFCompleteGrowthCrossSection S stepG stepN L ↔
      L.IsContextFree ∧ Set.InjOn (growthEval stepG stepN) L ∧
        growthEval stepG stepN '' L = {p : G × ℕ | p.2 = wordLength (S : Set G) p.1} := by
  simp [IsCFCompleteGrowthCrossSection, hGen]

/-- A pair `(G, S)` **admits a context-free complete growth cross-section** if there exist a
finite terminal alphabet `α`, letter maps `stepG : α → G` and `stepN : α → ℕ`, and a language
`L : Language α` forming a context-free complete growth cross-section for `(G, S)`. -/
@[expose] def HasCFCompleteGrowthCrossSection {G : Type*} [_root_.Group G]
    (S : Finset G) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (stepG : α → G) (stepN : α → ℕ) (L : Language α),
    IsCFCompleteGrowthCrossSection S stepG stepN L

/-- Unfolded characterization of `HasCFCompleteGrowthCrossSection`. -/
theorem hasCFCompleteGrowthCrossSection_iff {G : Type*} [_root_.Group G] (S : Finset G) :
    HasCFCompleteGrowthCrossSection S ↔
      ∃ (α : Type) (_ : Fintype α) (stepG : α → G) (stepN : α → ℕ) (L : Language α),
        IsCFCompleteGrowthCrossSection S stepG stepN L := Iff.rfl

/-- Every finite generated subgroup `Subgroup.closure (S : Set G)` has an `ℕ[G]`-rational complete
growth series. -/
theorem isCompleteRational_nat_of_finite_closure {G : Type*} [_root_.Group G] [DecidableEq G]
    {S : Finset G} (hfin : (Subgroup.closure (S : Set G) : Set G).Finite) :
    IsCompleteRational ℕ S := by
  rw [isCompleteRational_nat_iff]
  obtain ⟨P, hP⟩ := completeGrowthSeries_eq_coe_polynomial hfin
  rw [← hP]
  exact PowerSeries.isSemiringRational_coe_polynomial P

/-- The language of all single-letter words `{[a] | a : α}` over any `Finite α` is context-free. -/
private theorem isContextFree_singleton_words (α : Type*) [Finite α] :
    Language.IsContextFree ({w : List α | ∃ a : α, w = [a]} : Language α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let G₀ : ContextFreeGrammar α :=
    { NT := Unit
      initial := ()
      rules := Finset.univ.image fun a : α ↦ ⟨(), [Symbol.terminal a]⟩ }
  refine ⟨G₀, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change G₀.Derives [Symbol.nonterminal ()] (w.map Symbol.terminal) ↔ ∃ a : α, w = [a]
  constructor
  · intro hder
    rcases hder.eq_or_head with heq | ⟨v, ⟨r, hr, hrew⟩, hrest⟩
    · exfalso
      cases w <;> simp at heq
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
      have hpq' : p = [] ∧ q = [] := by
        cases p with
        | nil => simpa using hpq.symm
        | cons x xs =>
          cases xs <;> simp at hpq
      rcases hpq' with ⟨rfl, rfl⟩
      rcases hrest.eq_or_head with hv | ⟨v', ⟨r', _, hrew'⟩, _⟩
      · cases w with
        | nil => simp at hv
        | cons b bs =>
          cases bs with
          | nil =>
            have hab : a = b := by simpa using hv
            exact ⟨a, congrArg (· :: []) hab.symm⟩
          | cons c cs => simp at hv
      · exfalso
        have hmem := hrew'.nonterminal_input_mem
        simp at hmem
  · rintro ⟨a, rfl⟩
    refine ContextFreeGrammar.Produces.single ⟨⟨(), [Symbol.terminal a]⟩, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    · simpa using ContextFreeRule.Rewrites.input_output (r := ⟨(), [Symbol.terminal a]⟩)

/-- Every finite generated subgroup `Subgroup.closure (S : Set G)` admits a context-free complete
growth cross-section over a `Type 0` finite alphabet. -/
theorem exists_isCFCompleteGrowthCrossSection_of_finite_closure {G : Type*} [_root_.Group G]
    {S : Finset G} (hfin : (Subgroup.closure (S : Set G) : Set G).Finite) :
    ∃ (α : Type) (_ : Fintype α) (stepG : α → G) (stepN : α → ℕ) (L : Language α),
      IsCFCompleteGrowthCrossSection S stepG stepN L := by
  let n : ℕ := Fintype.card hfin.toFinset
  let e : Fin n ≃ hfin.toFinset := (Fintype.equivFin hfin.toFinset).symm
  let stepG : Fin n → G := fun i ↦ (e i).1
  let stepN : Fin n → ℕ := fun i ↦ wordLength (S : Set G) (e i).1
  let L : Language (Fin n) := {w : List (Fin n) | ∃ i : Fin n, w = [i]}
  refine ⟨Fin n, inferInstance, stepG, stepN, L, isContextFree_singleton_words (Fin n), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
    have hg : (e i).1 = (e j).1 := by simpa [stepG] using congrArg Prod.fst heq
    rw [e.injective (Subtype.ext hg)]
  · ext ⟨g, k⟩
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hgk⟩
      have hg : (e i).1 = g := by simpa [stepG] using congrArg Prod.fst hgk
      have hk : wordLength (S : Set G) (e i).1 = k := by
        simpa [stepN] using congrArg Prod.snd hgk
      exact ⟨hg ▸ hfin.mem_toFinset.mp (e i).2, by rw [← hk, hg]⟩
    · rintro ⟨hg, hk⟩
      have hk' : k = wordLength (S : Set G) g := hk
      let x : hfin.toFinset := ⟨g, hfin.mem_toFinset.mpr hg⟩
      refine ⟨[e.symm x], ⟨e.symm x, rfl⟩, ?_⟩
      simp [stepG, stepN, x, hk']

/-- Every finite generated subgroup `Subgroup.closure (S : Set G)` admits a context-free
complete growth cross-section. -/
theorem hasCFCompleteGrowthCrossSection_of_finite_closure {G : Type*} [_root_.Group G]
    {S : Finset G} (hfin : (Subgroup.closure (S : Set G) : Set G).Finite) :
    HasCFCompleteGrowthCrossSection S :=
  exists_isCFCompleteGrowthCrossSection_of_finite_closure hfin

/-- Every finite group `G` admits a context-free complete growth cross-section for any
`S : Finset G`. -/
theorem hasCFCompleteGrowthCrossSection_of_finite {G : Type*} [_root_.Group G] [Finite G]
    (S : Finset G) :
    HasCFCompleteGrowthCrossSection S :=
  hasCFCompleteGrowthCrossSection_of_finite_closure (Set.toFinite _)

/-- The empty language `0` is never a context-free complete growth cross-section, since `(1, 0)` is
missing from its evaluation image. -/
theorem not_isCFCompleteGrowthCrossSection_zero {α G : Type*} [_root_.Group G] (S : Finset G)
    (stepG : α → G) (stepN : α → ℕ) :
    ¬ IsCFCompleteGrowthCrossSection S stepG stepN 0 := by
  intro ⟨_, _, himg⟩
  have h1 : ((1 : G), 0) ∈ growthEval stepG stepN '' (0 : Language α) := by
    rw [himg]
    exact ⟨Subgroup.one_mem _, (wordLength_one (S : Set G)).symm⟩
  rcases h1 with ⟨_, hw, _⟩
  exact hw

end ContextFreeCrossSection

section Witnesses

private theorem completeGrowthSeries_zmodTwo :
    completeGrowthSeries (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      1 + PowerSeries.C (_root_.MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℕ)) *
        PowerSeries.X := by
  refine PowerSeries.ext fun n ↦ ?_
  let S₀ : Finset (Multiplicative (ZMod 2)) := Finset.univ
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_completeGrowthSeries]
    simp
  | succ n =>
    cases n with
    | zero =>
      have hsph : wordSphereFinset S₀ 1 = {Multiplicative.ofAdd (1 : ZMod 2)} := by
        ext x
        rw [mem_wordSphereFinset_iff, Finset.mem_singleton]
        rcases Multiplicative.toAdd.surjective x with ⟨z, rfl⟩
        fin_cases z
        · have h0 : wordLength (S₀ : Set (Multiplicative (ZMod 2)))
              (Multiplicative.ofAdd 0) = 0 := wordLength_one _
          have hne01 : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1 := by decide
          exact ⟨fun ⟨_, h⟩ ↦ absurd (h0.symm.trans h) (by decide), fun h ↦ absurd h hne01⟩
        · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
          have hle : wordLength (S₀ : Set (Multiplicative (ZMod 2)))
              (Multiplicative.ofAdd 1) ≤ 1 :=
            wordLength_le_one_of_mem (Finset.mem_coe.mpr (Finset.mem_univ _))
          have hpos : 0 < wordLength (S₀ : Set (Multiplicative (ZMod 2)))
              (Multiplicative.ofAdd 1) := by
            by_contra! h0
            exact hne ((wordLength_eq_zero_iff (by simp [S₀])).mp (Nat.le_zero.mp h0))
          exact ⟨fun _ ↦ rfl,
            fun _ ↦ ⟨Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_univ _)),
              Nat.le_antisymm hle hpos⟩⟩
      change PowerSeries.coeff 1 (completeGrowthSeries S₀) = _
      simp [hsph]
    | succ m =>
      have hempty : wordSphereFinset S₀ (m + 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hlen := (mem_wordSphereFinset_iff.mp hx).2
        have hle1 : wordLength (S₀ : Set (Multiplicative (ZMod 2))) x ≤ 1 :=
          wordLength_le_one_of_mem (Finset.mem_coe.mpr (Finset.mem_univ x))
        omega
      change PowerSeries.coeff (m + 2) (completeGrowthSeries S₀) = _
      rw [coeff_completeGrowthSeries, hempty, Finset.sum_empty]
      simp

private theorem isCompleteRational_zmodTwo :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      IsCompleteRational ℕ (Finset.univ : Finset (Multiplicative (ZMod 2))) ∧
      IsCompleteAlgebraic ℕ (Finset.univ : Finset (Multiplicative (ZMod 2))) ∧
      IsNumericalRational ℕ (Finset.univ : Finset (Multiplicative (ZMod 2))) ∧
      HasCFCompleteGrowthCrossSection (Finset.univ : Finset (Multiplicative (ZMod 2))) := by
  have hrat := isCompleteRational_nat_of_finite_closure
    (S := (Finset.univ : Finset (Multiplicative (ZMod 2)))) (Set.toFinite _)
  exact ⟨inferInstance, hrat, hrat.isCompleteAlgebraic, hrat.isNumericalRational,
    hasCFCompleteGrowthCrossSection_of_finite _⟩

end Witnesses

end PaperLib.Group

end
