module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.ProjectiveCompleteIntersection.GraphHomogenization
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Projective Hilbert Degree and Complete Intersection Criteria

This module develops projective degree and complete-intersection machinery on canonical
`MvPolynomial` and `Projectivization` carriers under standard Lean axioms:

1. **Projective Hilbert degree & complete intersections**: bridges `MvPolynomial.hilbertFun` with
   `MvPolynomial.hilbertFunction`, computes `HasHilbertDimDeg` for homogeneous weakly regular
   sequences (`dim = N - s`, `deg = ∏ j, a j`, and `2 ^ s` for quadrics), defines
   `projIdealDegree` and `projVarietyDegree`, and proves invariance under linear coordinate changes,
   coordinate-variable quotients, and injective ambient linear embeddings.
2. **Regularity monotonicity, subspace obstructions, and specialization criteria**: proves subset
   and variable-extension monotonicity for positive-degree homogeneous regular sequences, the
   linear-subspace obstruction to regularity over infinite fields, and both the algebraic
   radical-containment / triangular specialization criterion (over any field) and the
   Nullstellensatz specialization criterion (over algebraically closed fields).
3. **Concrete witnesses (`ℚ` and arbitrary fields)**: smooth quadric `X 0 * X 3 - X 1 * X 2` in
   `ℙ^3`, triangular CI witness over `ℚ`, and linear-subspace non-CI witness over `ℚ`.

## Main declarations

* `hilbertFun_eq_hilbertFunction`, `hasHilbertDimDeg_completeIntersection`,
  `hasHilbertDimDeg_completeIntersection_quadrics`, `projIdealDegree`, `projVarietyDegree`,
  `projIdealDegree_eq_of_hasHilbertDimDeg`, `hasHilbertDimDeg_iff_of_hilbertFunction_eq`,
  `projIdealDegree_eq_of_hilbertFunction_eq`, `hilbertFunction_comap_of_gradedAlgEquiv`,
  `hilbertFunction_map_renameEquiv`, `hasHilbertDimDeg_map_renameEquiv`,
  `linearPullbackAlgEquiv`, `linearPullbackAlgEquiv_apply`, `linearPullbackAlgEquiv_symm_apply`,
  `hasHilbertDimDeg_comap_linearEquiv`,
  `projIdealDegree_comap_linearEquiv`, `hilbertFunction_sup_span_coordVars`,
  `hasHilbertDimDeg_sup_span_coordVars`, `projVarietyDegree_image_map_linearMap`,
  `isRegular_rename_comp_iff`, `isRegular_comp_of_isRegular`,
  `not_isRegular_of_not_isRegular_sub`,
  `finrank_le_ringKrullDim_quotient_of_vanish_on_submodule`,
  `not_isRegular_of_vanish_on_submodule`, `isRegular_of_linear_pullback_radical`,
  `isRegular_of_triangular_linear_specialization`, `isRegular_of_linear_zeroLocus_trivial`,
  `triangular_ci_witness_rat`, `linear_subspace_non_ci_witness_rat`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: `10.1007/978-1-4757-3849-0`.
* W. Fulton, *Intersection Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-1700-8`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, 1995. DOI: `10.1007/978-1-4612-5350-1`.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics **39**,
  Cambridge University Press, 1998. DOI: `10.1017/cbo9780511608681`.
-/

public section

open Filter Topology MvPolynomial Projectivization RingTheory.Sequence
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Hilbert function bridge, complete intersection degree, and `projIdealDegree` -/

/-- `MvPolynomial.hilbertFun` agrees identically with `MvPolynomial.hilbertFunction`. -/
theorem hilbertFun_eq_hilbertFunction (K : Type*) [Field K] (N : ℕ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) K)) (m : ℕ) :
    MvPolynomial.hilbertFun K N I m = MvPolynomial.hilbertFunction I m := by
  rw [MvPolynomial.hilbertFun_eq_finrank_quotientPiece, MvPolynomial.hilbertFunction_def,
    ← (MvPolynomial.homogeneousQuotientLinearEquiv K N I m).finrank_eq]
  exact (Submodule.quotEquivOfEq _ _
    (MvPolynomial.idealHomogeneousSubmodule_def I m).symm).finrank_eq

section HilbertDegree

variable {σ τ K : Type*} [Field K]

private lemma mk_choose_mul_one_sub_X_pow (m : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ ((n + m).choose m : ℤ)) *
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (m + 1) = 1 := by
  have heq : PowerSeries.mk (fun n : ℕ ↦ ((n + m).choose m : ℤ)) =
      PowerSeries.mk (fun n : ℕ ↦
        (Module.finrank ℚ (homogeneousSubmodule (Fin (m + 1)) ℚ n) : ℤ)) := by
    ext n; simp only [PowerSeries.coeff_mk]
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
      show m + 1 + n - 1 = n + m by omega, Nat.choose_symm_add]
  exact heq ▸ MvPolynomial.hilbertSeries_mvPolynomial ℚ m

private lemma hilbertFun_completeIntersection_eq_sum_choose {N s : ℕ} (hsN : s ≤ N)
    {f : Fin s → MvPolynomial (Fin (N + 1)) K} {a : Fin s → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) (List.ofFn f))
    (hhom : ∀ j, (f j).IsHomogeneous (a j)) :
    let P : Polynomial ℤ :=
      ∏ j : Fin s, ∑ k ∈ Finset.range (a j), (Polynomial.X : Polynomial ℤ) ^ k
    ∀ t : ℕ, (MvPolynomial.hilbertFun K N (Ideal.ofList (List.ofFn f)) t : ℤ) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * (if i ≤ t then ((t - i + (N - s)).choose (N - s) : ℤ) else 0) := by
  intro P t
  let H : PowerSeries ℤ :=
    PowerSeries.mk fun n ↦ (MvPolynomial.hilbertFun K N (Ideal.ofList (List.ofFn f)) n : ℤ)
  let G : PowerSeries ℤ := PowerSeries.mk fun n ↦ ((n + (N - s)).choose (N - s) : ℤ)
  have hu : ∀ k : ℕ, IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ k) :=
    fun k ↦ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow k
  have hprod : ∏ j : Fin s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ a j) =
      (P : PowerSeries ℤ) * (1 - PowerSeries.X) ^ s := by
    have hP : (P : PowerSeries ℤ) =
        ∏ j : Fin s, ∑ k ∈ Finset.range (a j), (PowerSeries.X : PowerSeries ℤ) ^ k := by
      change Polynomial.coeToPowerSeries.ringHom P = _; simp [P, map_prod, map_sum, map_pow]
    rw [show (∏ j : Fin s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ a j)) =
      ∏ j : Fin s, ((∑ k ∈ Finset.range (a j), (PowerSeries.X : PowerSeries ℤ) ^ k) *
        (1 - PowerSeries.X)) from Finset.prod_congr rfl fun j _ ↦
        (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (a j)).symm,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hP]
  have hmul : H * (1 - PowerSeries.X) ^ (N - s + 1) = (P : PowerSeries ℤ) :=
    (hu s).mul_right_cancel (by
      rw [mul_assoc, ← pow_add, show N - s + 1 + s = N + 1 by omega]
      exact (MvPolynomial.hilbertSeries_completeIntersection hreg hhom).trans hprod)
  have hHG : H = (P : PowerSeries ℤ) * G := (hu (N - s + 1)).mul_right_cancel
    (by rw [hmul, mul_assoc, mk_choose_mul_one_sub_X_pow (N - s), mul_one])
  have hcoeff := congrArg (PowerSeries.coeff t) hHG
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
      PowerSeries.coeff x (P : PowerSeries ℤ) * PowerSeries.coeff y G) t] at hcoeff
  rw [hcoeff]
  have h1 : ∑ i ∈ Finset.range (t + 1),
      PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff (t - i) G =
      ∑ i ∈ Finset.range (max (P.natDegree + 1) (t + 1)),
        P.coeff i * (if i ≤ t then ((t - i + (N - s)).choose (N - s) : ℤ) else 0) :=
    (Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [G, show i ≤ t by omega]).trans
      (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun i _ hi ↦ by
        rw [Finset.mem_range] at hi; simp [show ¬ i ≤ t by omega])
  rw [h1, ← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _))]
  intro i _ hi; rw [Finset.mem_range] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma tendsto_choose_sub_add_mul_factorial_div_pow (m i : ℕ) :
    Tendsto (fun t : ℕ ↦
      ((if i ≤ t then ((t - i + m).choose m : ℤ) else 0 : ℤ) : ℝ) *
        (m.factorial : ℝ) / (t : ℝ) ^ m) atTop (𝓝 (1 : ℝ)) := by
  have hprod : Tendsto (fun t : ℕ ↦
      ∏ j ∈ Finset.range m, ((t : ℝ) + ((m - j : ℕ) : ℝ) - (i : ℝ)) / (t : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
    have hj : ∀ j ∈ Finset.range m,
        Tendsto (fun t : ℕ ↦ ((t : ℝ) + ((m - j : ℕ) : ℝ) - (i : ℝ)) / (t : ℝ))
          atTop (𝓝 (1 : ℝ)) := fun j _ ↦ by
      refine (show Tendsto (fun t : ℕ ↦ (1 : ℝ) + (((m - j : ℕ) : ℝ) - (i : ℝ)) * (t : ℝ)⁻¹)
          atTop (𝓝 1) by
        simpa using tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
            (((m - j : ℕ) : ℝ) - (i : ℝ)))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      symm; rw [add_sub_assoc, add_div, div_self ht0, div_eq_mul_inv]
    simpa using tendsto_finsetProd (Finset.range m) hj
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max i 1)] with t ht
  have hit : i ≤ t := (le_max_left i 1).trans ht
  simp only [hit, ↓reduceIte, Int.cast_natCast]
  have hdesc : ((t - i + m).choose m : ℝ) * (m.factorial : ℝ) =
      ∏ j ∈ Finset.range m, ((t : ℝ) + ((m - j : ℕ) : ℝ) - (i : ℝ)) := by
    rw [show ((t - i + m).choose m : ℝ) * (m.factorial : ℝ) =
        ((Nat.descFactorial (t - i + m) m : ℕ) : ℝ) by
      exact_mod_cast (show (t - i + m).choose m * m.factorial = (t - i + m).descFactorial m by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]),
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have : ((t - i + m - j : ℕ) : ℝ) + (i : ℝ) = (t : ℝ) + ((m - j : ℕ) : ℝ) := by
      exact_mod_cast (show t - i + m - j + i = t + (m - j) by omega)
    linarith
  rw [hdesc, show (t : ℝ) ^ m = ∏ _j ∈ Finset.range m, (t : ℝ) by
    rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]

/-- **Complete Intersection Degree Theorem**: any weakly regular sequence `f` of `s ≤ N`
homogeneous polynomials in `K[X_0, ..., X_N]` of positive degrees `a j ≥ 1` satisfies
`HasHilbertDimDeg (Ideal.ofList (List.ofFn f)) (N - s) (∏ j, a j)`. -/
theorem hasHilbertDimDeg_completeIntersection {N s : ℕ} (hsN : s ≤ N)
    {f : Fin s → MvPolynomial (Fin (N + 1)) K} {a : Fin s → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) (List.ofFn f))
    (hhom : ∀ j, (f j).IsHomogeneous (a j)) (ha : ∀ j, 1 ≤ a j) :
    MvPolynomial.HasHilbertDimDeg (Ideal.ofList (List.ofFn f)) (N - s) (∏ j : Fin s, a j) := by
  rw [MvPolynomial.hasHilbertDimDeg_iff]
  refine ⟨Finset.one_le_prod fun j _ ↦ ha j, ?_⟩
  let P : Polynomial ℤ :=
    ∏ j : Fin s, ∑ k ∈ Finset.range (a j), (Polynomial.X : Polynomial ℤ) ^ k
  have hcoeff_sum : ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) =
      ((∏ j : Fin s, a j : ℕ) : ℝ) := by
    exact_mod_cast (show (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i : ℤ) =
        ((∏ j : Fin s, a j : ℕ) : ℤ) by
      rw [show (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i : ℤ) = P.eval 1 by
        rw [Polynomial.eval_eq_sum_range]; simp]
      change Polynomial.evalRingHom (1 : ℤ) P = _; simp [P, map_prod, map_sum])
  have hlim : Tendsto (fun t : ℕ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i : ℝ) *
          (((if i ≤ t then ((t - i + (N - s)).choose (N - s) : ℤ) else 0 : ℤ) : ℝ) *
            ((N - s).factorial : ℝ) / (t : ℝ) ^ (N - s)))
      atTop (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * 1)) :=
    tendsto_finsetSum _ fun i _ ↦
      (tendsto_choose_sub_add_mul_factorial_div_pow (N - s) i).const_mul (P.coeff i : ℝ)
  simp only [mul_one, hcoeff_sum] at hlim
  refine hlim.congr fun t ↦ ?_
  have hfun : (MvPolynomial.hilbertFunction (Ideal.ofList (List.ofFn f)) t : ℝ) =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) *
        ((if i ≤ t then ((t - i + (N - s)).choose (N - s) : ℤ) else 0 : ℤ) : ℝ) := by
    rw [← hilbertFun_eq_hilbertFunction]
    simpa [Int.cast_sum, Int.cast_mul] using
      congrArg (Int.cast : ℤ → ℝ) (hilbertFun_completeIntersection_eq_sum_choose hsN hreg hhom t)
  rw [hfun, Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Quadric Complete Intersection Degree**: a weakly regular sequence of `s ≤ N` homogeneous
quadrics in `K[X_0, ..., X_N]` has Hilbert dimension `N - s` and degree `2 ^ s`. -/
theorem hasHilbertDimDeg_completeIntersection_quadrics {N s : ℕ} (hsN : s ≤ N)
    {f : Fin s → MvPolynomial (Fin (N + 1)) K}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) (List.ofFn f))
    (hhom : ∀ j, (f j).IsHomogeneous 2) :
    MvPolynomial.HasHilbertDimDeg (Ideal.ofList (List.ofFn f)) (N - s) (2 ^ s) := by
  simpa [Finset.prod_const, Fintype.card_fin] using
    hasHilbertDimDeg_completeIntersection hsN hreg hhom (fun _ ↦ by decide)

/-- Canonical projective Hilbert degree of an ideal `I ⊆ K[X_i : i ∈ σ]`: returns the unique
`deg ≥ 1` whenever `∃ m deg, HasHilbertDimDeg I m deg`, and `0` otherwise. -/
noncomputable def projIdealDegree (I : Ideal (MvPolynomial σ K)) : ℕ := by
  classical
  exact if h : ∃ m deg, MvPolynomial.HasHilbertDimDeg I m deg then h.choose_spec.choose else 0

/-- Unfolding equation for `projIdealDegree`. -/
theorem projIdealDegree_def (I : Ideal (MvPolynomial σ K)) :
    projIdealDegree I =
      @dite ℕ (∃ m deg, MvPolynomial.HasHilbertDimDeg I m deg) (Classical.propDecidable _)
        (fun h ↦ h.choose_spec.choose) (fun _ ↦ 0) := by rfl

/-- Whenever `HasHilbertDimDeg I m deg` holds, `projIdealDegree I = deg`. -/
theorem projIdealDegree_eq_of_hasHilbertDimDeg {I : Ideal (MvPolynomial σ K)} {m deg : ℕ}
    (h : MvPolynomial.HasHilbertDimDeg I m deg) : projIdealDegree I = deg := by
  classical
  have hex : ∃ m' deg', MvPolynomial.HasHilbertDimDeg I m' deg' := ⟨m, deg, h⟩
  rw [projIdealDegree_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.choose_spec.deg_eq h

end HilbertDegree

/-- Projective Hilbert degree of a projective variety `V ⊆ ℙ K (σ → K)`, defined as the
`projIdealDegree` of the vanishing ideal of its affine cone. -/
noncomputable def projVarietyDegree (K : Type*) [Field K] {σ : Type*}
    (V : Set (ℙ K (σ → K))) : ℕ :=
  projIdealDegree (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V))

/-- Unfolding equation for `projVarietyDegree`. -/
theorem projVarietyDegree_def (K : Type*) [Field K] {σ : Type*} (V : Set (ℙ K (σ → K))) :
    projVarietyDegree K V =
      projIdealDegree (MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)) := by rfl

section HilbertDegreeInvariance

variable {σ τ K : Type*} [Field K]

/-- If two ideals have identical Hilbert functions in every degree, they have the same
`HasHilbertDimDeg` predicate. -/
theorem hasHilbertDimDeg_iff_of_hilbertFunction_eq {I : Ideal (MvPolynomial σ K)}
    {J : Ideal (MvPolynomial τ K)}
    (h : ∀ t, MvPolynomial.hilbertFunction I t = MvPolynomial.hilbertFunction J t) (m deg : ℕ) :
    MvPolynomial.HasHilbertDimDeg I m deg ↔ MvPolynomial.HasHilbertDimDeg J m deg := by
  simp only [MvPolynomial.hasHilbertDimDeg_iff, h]

/-- If two ideals have identical Hilbert functions in every degree, they have the same
`projIdealDegree`. -/
theorem projIdealDegree_eq_of_hilbertFunction_eq {I : Ideal (MvPolynomial σ K)}
    {J : Ideal (MvPolynomial τ K)}
    (h : ∀ t, MvPolynomial.hilbertFunction I t = MvPolynomial.hilbertFunction J t) :
    projIdealDegree I = projIdealDegree J := by
  classical
  by_cases hI : ∃ m deg, MvPolynomial.HasHilbertDimDeg I m deg
  · obtain ⟨m, deg, hdeg⟩ := hI
    rw [projIdealDegree_eq_of_hasHilbertDimDeg hdeg,
      projIdealDegree_eq_of_hasHilbertDimDeg
        ((hasHilbertDimDeg_iff_of_hilbertFunction_eq h m deg).mp hdeg)]
  · have hJ : ¬ ∃ m deg, MvPolynomial.HasHilbertDimDeg J m deg := fun ⟨m, deg, hdeg⟩ ↦
      hI ⟨m, deg, (hasHilbertDimDeg_iff_of_hilbertFunction_eq h m deg).mpr hdeg⟩
    rw [projIdealDegree_def, dite_eq_right_of_eq_false (eq_false hI),
      projIdealDegree_def, dite_eq_right_of_eq_false (eq_false hJ)]

/-- A degree-preserving `K`-algebra equivalence `e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K`
preserves `hilbertFunction` under `Ideal.comap`. -/
theorem hilbertFunction_comap_of_gradedAlgEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ t (f : MvPolynomial σ K), f.IsHomogeneous t → (e f).IsHomogeneous t)
    (he_symm : ∀ t (g : MvPolynomial τ K), g.IsHomogeneous t → (e.symm g).IsHomogeneous t)
    (I : Ideal (MvPolynomial τ K)) (t : ℕ) :
    MvPolynomial.hilbertFunction (I.comap e.toRingHom) t = MvPolynomial.hilbertFunction I t := by
  rw [MvPolynomial.hilbertFunction_def, MvPolynomial.hilbertFunction_def]
  let φ : homogeneousSubmodule σ K t ≃ₗ[K] homogeneousSubmodule τ K t :=
    { toFun := fun f ↦ ⟨e f.1, he t f.1 f.2⟩
      invFun := fun g ↦ ⟨e.symm g.1, he_symm t g.1 g.2⟩
      left_inv := fun f ↦ Subtype.ext (e.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (e.apply_symm_apply g.1)
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add e f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul e c f.1) }
  have hmap : (MvPolynomial.idealHomogeneousSubmodule (I.comap e.toRingHom) t).map φ.toLinearMap =
      MvPolynomial.idealHomogeneousSubmodule I t := by
    ext ⟨g, hg⟩
    simp only [Submodule.mem_map, MvPolynomial.mem_idealHomogeneousSubmodule_iff, Ideal.mem_comap]
    exact ⟨fun ⟨⟨f, _⟩, hfI, hfeq⟩ ↦ (show e f = g from congrArg Subtype.val hfeq) ▸ hfI,
      fun hgI ↦ ⟨⟨e.symm g, he_symm t g hg⟩,
        by change e (e.symm g) ∈ I; rwa [e.apply_symm_apply],
        Subtype.ext (e.apply_symm_apply g)⟩⟩
  exact ((Submodule.quotEquivOfEq _ _ (by simp)).trans
    (Submodule.Quotient.equiv _ _ φ hmap)).finrank_eq

private lemma ideal_map_renameEquiv_eq_comap (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) :
    I.map (MvPolynomial.renameEquiv K e).toRingHom =
      I.comap (MvPolynomial.renameEquiv K e.symm).toRingHom := by
  ext g; rw [Ideal.mem_comap]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have h1 := Ideal.mem_map_of_mem (MvPolynomial.renameEquiv K e.symm).toRingHom hg
    have hcomp : (MvPolynomial.renameEquiv K e.symm).toRingHom.comp
        (MvPolynomial.renameEquiv K e).toRingHom = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    rwa [Ideal.map_map, hcomp, Ideal.map_id] at h1
  · simpa [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename] using
      Ideal.mem_map_of_mem (MvPolynomial.renameEquiv K e).toRingHom hg

/-- Invariance of `hilbertFunction` under `renameEquiv`. -/
theorem hilbertFunction_map_renameEquiv (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    MvPolynomial.hilbertFunction (I.map (MvPolynomial.renameEquiv K e).toRingHom) t =
      MvPolynomial.hilbertFunction I t := by
  rw [ideal_map_renameEquiv_eq_comap]
  exact hilbertFunction_comap_of_gradedAlgEquiv (MvPolynomial.renameEquiv K e.symm)
    (fun _ _ hf ↦ hf.rename_isHomogeneous) (fun _ _ hg ↦ hg.rename_isHomogeneous) I t

/-- Invariance of `HasHilbertDimDeg` under variable relabeling `renameEquiv`. -/
theorem hasHilbertDimDeg_map_renameEquiv (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) (m deg : ℕ) :
    MvPolynomial.HasHilbertDimDeg (I.map (MvPolynomial.renameEquiv K e).toRingHom) m deg ↔
      MvPolynomial.HasHilbertDimDeg I m deg :=
  hasHilbertDimDeg_iff_of_hilbertFunction_eq (hilbertFunction_map_renameEquiv e I) m deg

/-- The `K`-algebra equivalence `MvPolynomial (Fin M) K ≃ₐ[K] MvPolynomial (Fin M) K` induced by a
linear equivalence `L : (Fin M → K) ≃ₗ[K] (Fin M → K)` via pullback `f ↦ f ∘ L`. -/
noncomputable def linearPullbackAlgEquiv {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K)) :
    MvPolynomial (Fin M) K ≃ₐ[K] MvPolynomial (Fin M) K :=
  have hcomp : ∀ (A B : (Fin M → K) →ₗ[K] (Fin M → K)),
      (MvPolynomial.aeval (LinearMap.toMatrix' A).toMvPolynomial).comp
        (MvPolynomial.aeval (LinearMap.toMatrix' B).toMvPolynomial) =
        MvPolynomial.aeval (LinearMap.toMatrix' (B.comp A)).toMvPolynomial := fun A B ↦
    MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, aeval_X]
      rw [LinearMap.toMatrix'_comp, Matrix.toMvPolynomial_mul]; rfl
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (LinearMap.toMatrix' L.toLinearMap).toMvPolynomial)
    (MvPolynomial.aeval (LinearMap.toMatrix' L.symm.toLinearMap).toMvPolynomial)
    (by rw [hcomp]; simp [LinearEquiv.comp_coe, Matrix.toMvPolynomial_one])
    (by rw [hcomp]; simp [LinearEquiv.comp_coe, Matrix.toMvPolynomial_one])

/-- Applying `linearPullbackAlgEquiv L` to a polynomial `f`. -/
theorem linearPullbackAlgEquiv_apply {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K))
    (f : MvPolynomial (Fin M) K) :
    linearPullbackAlgEquiv L f =
      MvPolynomial.aeval (LinearMap.toMatrix' L.toLinearMap).toMvPolynomial f := by
  rw [← AlgEquiv.coe_toAlgHom]
  unfold linearPullbackAlgEquiv
  rw [AlgEquiv.toAlgHom_ofAlgHom]

/-- Applying `(linearPullbackAlgEquiv L).symm` to a polynomial `f`. -/
theorem linearPullbackAlgEquiv_symm_apply {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K))
    (f : MvPolynomial (Fin M) K) :
    (linearPullbackAlgEquiv L).symm f =
      MvPolynomial.aeval (LinearMap.toMatrix' L.symm.toLinearMap).toMvPolynomial f := by
  rw [← AlgEquiv.coe_toAlgHom]
  unfold linearPullbackAlgEquiv
  rw [AlgEquiv.ofAlgHom_symm, AlgEquiv.toAlgHom_ofAlgHom]

/-- Evaluating `linearPullbackAlgEquiv L` on a coordinate variable `X i`. -/
@[simp]
theorem linearPullbackAlgEquiv_X {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K)) (i : Fin M) :
    linearPullbackAlgEquiv L (MvPolynomial.X i) =
      (LinearMap.toMatrix' L.toLinearMap).toMvPolynomial i := by
  rw [linearPullbackAlgEquiv_apply, MvPolynomial.aeval_X]

/-- Evaluating `(linearPullbackAlgEquiv L).symm` on a coordinate variable `X i`. -/
@[simp]
theorem linearPullbackAlgEquiv_symm_X {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K)) (i : Fin M) :
    (linearPullbackAlgEquiv L).symm (MvPolynomial.X i) =
      (LinearMap.toMatrix' L.symm.toLinearMap).toMvPolynomial i := by
  rw [linearPullbackAlgEquiv_symm_apply, MvPolynomial.aeval_X]

private lemma isHomogeneous_aeval_toMatrix' {m₁ m₂ : ℕ} (L : (Fin m₁ → K) →ₗ[K] (Fin m₂ → K))
    {t : ℕ} {f : MvPolynomial (Fin m₂) K} (hf : f.IsHomogeneous t) :
    (MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial f).IsHomogeneous t := by
  simpa using hf.aeval (LinearMap.toMatrix' L).toMvPolynomial
    (fun i ↦ Matrix.toMvPolynomial_isHomogeneous _ i)

/-- Invariance of `HasHilbertDimDeg` under invertible linear changes of coordinates. -/
theorem hasHilbertDimDeg_comap_linearEquiv {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K))
    (I : Ideal (MvPolynomial (Fin M) K)) (m deg : ℕ) :
    MvPolynomial.HasHilbertDimDeg (I.comap (linearPullbackAlgEquiv L).toRingHom) m deg ↔
      MvPolynomial.HasHilbertDimDeg I m deg :=
  hasHilbertDimDeg_iff_of_hilbertFunction_eq
    (hilbertFunction_comap_of_gradedAlgEquiv (linearPullbackAlgEquiv L)
      (fun _ _ hf ↦ isHomogeneous_aeval_toMatrix' L.toLinearMap hf)
      (fun _ _ hf ↦ isHomogeneous_aeval_toMatrix' L.symm.toLinearMap hf) I) m deg

/-- Invariance of `projIdealDegree` under invertible linear changes of coordinates. -/
theorem projIdealDegree_comap_linearEquiv {M : ℕ} (L : (Fin M → K) ≃ₗ[K] (Fin M → K))
    (I : Ideal (MvPolynomial (Fin M) K)) :
    projIdealDegree (I.comap (linearPullbackAlgEquiv L).toRingHom) = projIdealDegree I :=
  projIdealDegree_eq_of_hilbertFunction_eq
    (hilbertFunction_comap_of_gradedAlgEquiv (linearPullbackAlgEquiv L)
      (fun _ _ hf ↦ isHomogeneous_aeval_toMatrix' L.toLinearMap hf)
      (fun _ _ hf ↦ isHomogeneous_aeval_toMatrix' L.symm.toLinearMap hf) I)

private lemma aeval_toMatrix'_eval {m₁ m₂ : ℕ} (L : (Fin m₁ → K) →ₗ[K] (Fin m₂ → K))
    (f : MvPolynomial (Fin m₂) K) (t : Fin m₁ → K) :
    eval t (MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial f) = eval (L t) f := by
  rw [← aeval_eq_eval, ← AlgHom.comp_apply]
  have hcomp : (aeval t).comp (aeval (LinearMap.toMatrix' L).toMvPolynomial) = aeval (L t) :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp [Matrix.toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec]
  rw [hcomp, aeval_eq_eval]

private noncomputable def extendInjLinearEquiv {M₁ M₂ : ℕ}
    (eFin : Fin M₁ ⊕ Fin (M₂ - M₁) ≃ Fin M₂)
    (f : (Fin M₁ → K) →ₗ[K] (Fin M₂ → K)) (hf : Function.Injective f) :
    {Φ : (Fin M₂ → K) ≃ₗ[K] (Fin M₂ → K) //
      ∀ v : Fin M₁ → K, Φ (fun m ↦ Sum.elim v (fun _ ↦ 0) (eFin.symm m)) = f v} := by
  let k := M₂ - M₁
  have hU_ex := Submodule.exists_isCompl (LinearMap.range f)
  let U := hU_ex.choose; have hU : IsCompl (LinearMap.range f) U := hU_ex.choose_spec
  have hcard_U : Module.finrank K U = k := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hU
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hsum; omega
  let eDom : ((Fin M₁ → K) × (Fin k → K)) ≃ₗ[K] (Fin M₂ → K) :=
    ((LinearEquiv.ofInjective f hf).prodCongr (LinearEquiv.ofFinrankEq (Fin k → K) U (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hcard_U]))).trans
      (Submodule.prodEquivOfIsCompl _ _ hU)
  let eSum : (Fin M₂ → K) ≃ₗ[K] ((Fin M₁ → K) × (Fin k → K)) :=
    { toFun := fun v ↦ (fun i ↦ v (eFin (Sum.inl i)), fun j ↦ v (eFin (Sum.inr j)))
      invFun := fun p m ↦ Sum.elim p.1 p.2 (eFin.symm m)
      left_inv := fun v ↦ by
        ext m; cases h : eFin.symm m with
        | inl i => simp [h, show eFin (Sum.inl i) = m by rw [← h, Equiv.apply_symm_apply]]
        | inr j => simp [h, show eFin (Sum.inr j) = m by rw [← h, Equiv.apply_symm_apply]]
      right_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨eSum.trans eDom, fun v ↦ ?_⟩
  have hs0 : eSum (fun m ↦ Sum.elim v (fun _ ↦ 0) (eFin.symm m)) = (v, 0) := by
    ext i <;> simp [eSum]
  change eDom (eSum _) = f v; rw [hs0]; simp [eDom]

private lemma sub_rename_inl_aeval_mem_span_inr (f : MvPolynomial (σ ⊕ τ) K) :
    f - rename (Sum.inl : σ → σ ⊕ τ) (MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0)) f) ∈
      Ideal.span (Set.range fun j : τ ↦ (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K)) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihg ihh => simpa [map_add, sub_add_sub_comm] using Ideal.add_mem _ ihg ihh
  | mul_X _ v ihg =>
    cases v with
    | inl i =>
      rw [map_mul, aeval_X, Sum.elim_inl, map_mul, rename_X, ← sub_mul]
      exact Ideal.mul_mem_right _ _ ihg
    | inr j =>
      simp only [map_mul, aeval_X, Sum.elim_inr, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private lemma sup_span_coordVars_eq_comap (I : Ideal (MvPolynomial σ K)) :
    I.map (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ)).toRingHom ⊔
        Ideal.span (Set.range fun j : τ ↦ (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K)) =
      I.comap (MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0)) :
        MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K).toRingHom := by
  let π : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0))
  refine le_antisymm (sup_le (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ by
      change π (rename Sum.inl g) ∈ I; rwa [show π (rename Sum.inl g) = g by
        dsimp only [π]; rw [aeval_rename]; exact aeval_X_left_apply g])
    (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; simp))) fun f hf ↦ ?_
  rw [show f = rename Sum.inl (π f) + (f - rename Sum.inl (π f)) by ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    (Ideal.mem_sup_right (sub_rename_inl_aeval_mem_span_inr f))

/-- Adding coordinate variables `X (Sum.inr j) = 0` preserves the Hilbert function of an ideal
`I ⊆ K[X_i : i ∈ σ]`. -/
theorem hilbertFunction_sup_span_coordVars (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    MvPolynomial.hilbertFunction
      (I.map (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ)).toRingHom ⊔
        Ideal.span (Set.range fun j : τ ↦ (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K))) t =
      MvPolynomial.hilbertFunction I t := by
  let J : Ideal (MvPolynomial (σ ⊕ τ) K) :=
    I.map (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ)).toRingHom ⊔
      Ideal.span (Set.range fun j : τ ↦ (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K))
  let π : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0))
  have hπ_hom : ∀ (f : MvPolynomial (σ ⊕ τ) K), f.IsHomogeneous t → (π f).IsHomogeneous t := by
    intro f hf
    have h1 := hf.aeval (Sum.elim X (fun _ ↦ (0 : MvPolynomial σ K)))
      (by rintro (i | j); exacts [isHomogeneous_X K i, isHomogeneous_zero σ K 1])
    rwa [one_mul] at h1
  rw [MvPolynomial.hilbertFunction_def, MvPolynomial.hilbertFunction_def]
  let πLin : homogeneousSubmodule (σ ⊕ τ) K t →ₗ[K] homogeneousSubmodule σ K t :=
    { toFun := fun p ↦ ⟨π p.1, hπ_hom p.1 p.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add π a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul]) }
  let fMap : homogeneousSubmodule (σ ⊕ τ) K t →ₗ[K] MvPolynomial.GradedQuotient I t :=
    (MvPolynomial.mkGradedQuotient I t).comp πLin
  have hsurj : Function.Surjective fMap := fun q ↦ by
    obtain ⟨⟨g, hg⟩, rfl⟩ := MvPolynomial.mkGradedQuotient_surjective I t q
    refine ⟨⟨rename Sum.inl g, hg.rename_isHomogeneous⟩, ?_⟩
    simp only [fMap, πLin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; exact Subtype.ext (by dsimp only [π]; rw [aeval_rename]; exact aeval_X_left_apply g)
  have hker : LinearMap.ker fMap = MvPolynomial.idealHomogeneousSubmodule J t := by
    ext ⟨p, _⟩
    simp only [fMap, πLin, J, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, MvPolynomial.mkGradedQuotient_eq_zero_iff,
      MvPolynomial.mem_idealHomogeneousSubmodule_iff,
      sup_span_coordVars_eq_comap I, Ideal.mem_comap]
    rfl
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (fMap.quotKerEquivOfSurjective hsurj)).finrank_eq

/-- Adding coordinate variables `X (Sum.inr j) = 0` preserves `HasHilbertDimDeg`. -/
theorem hasHilbertDimDeg_sup_span_coordVars (I : Ideal (MvPolynomial σ K)) (m deg : ℕ) :
    MvPolynomial.HasHilbertDimDeg
      (I.map (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ)).toRingHom ⊔
        Ideal.span (Set.range fun j : τ ↦ (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K))) m deg ↔
      MvPolynomial.HasHilbertDimDeg I m deg :=
  hasHilbertDimDeg_iff_of_hilbertFunction_eq (hilbertFunction_sup_span_coordVars I) m deg

/-- **Invariance of `projVarietyDegree` under injective ambient linear embeddings**:
embedding `V ⊆ ℙ K (Fin M₁ → K)` into `ℙ K (Fin M₂ → K)` via an injective linear map `f`
preserves its projective Hilbert degree. -/
theorem projVarietyDegree_image_map_linearMap {M₁ M₂ : ℕ}
    (f : (Fin M₁ → K) →ₗ[K] (Fin M₂ → K)) (hf : Function.Injective f)
    (V : Set (ℙ K (Fin M₁ → K))) :
    projVarietyDegree K (Projectivization.map f hf '' V) = projVarietyDegree K V := by
  have hM : M₁ ≤ M₂ := by
    simpa [Module.finrank_fintype_fun_eq_card] using f.finrank_le_finrank_of_injective hf
  let k := M₂ - M₁
  let eFin : Fin M₁ ⊕ Fin k ≃ Fin M₂ := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨L, hL_inl⟩ := extendInjLinearEquiv eFin f hf
  have hcone_img : Projectivization.affineCone (Projectivization.map f hf '' V) =
      f '' Projectivization.affineCone V := by
    ext w; simp only [Projectivization.mem_affineCone_iff, Set.mem_image]
    constructor
    · rintro (rfl | ⟨_, p, hpV, hmp⟩)
      · exact ⟨0, Or.inl rfl, map_zero f⟩
      · induction p using Projectivization.ind with | h v hv =>
        rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at hmp
        obtain ⟨c, hc⟩ := hmp
        have hc0 : c ≠ 0 := fun h0 ↦ hv (hf (by rw [← hc, h0, zero_smul, map_zero]))
        have hcv0 : c⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hv
        have hmk : Projectivization.mk K (c⁻¹ • v) hcv0 = Projectivization.mk K v hv :=
          (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c⁻¹, rfl⟩
        exact ⟨c⁻¹ • v, Or.inr ⟨hcv0, hmk.symm ▸ hpV⟩,
          by rw [map_smul, ← hc, inv_smul_smul₀ hc0]⟩
    · rintro ⟨v, (rfl | ⟨hv0, hvV⟩), rfl⟩
      · exact Or.inl (map_zero f)
      · exact Or.inr ⟨fun h0 ↦ hv0 (hf (h0.trans (map_zero f).symm)),
          Projectivization.mk K v hv0, hvV, Projectivization.map_mk f hf v hv0⟩
  let I_V := MvPolynomial.vanishingIdeal K (Projectivization.affineCone V)
  let I_img := MvPolynomial.vanishingIdeal K
    (Projectivization.affineCone (Projectivization.map f hf '' V))
  let I_pad : Ideal (MvPolynomial (Fin M₁ ⊕ Fin k) K) :=
    I_V.map (MvPolynomial.rename (Sum.inl : Fin M₁ → Fin M₁ ⊕ Fin k)).toRingHom ⊔
      Ideal.span (Set.range fun j : Fin k ↦ (X (Sum.inr j) : MvPolynomial (Fin M₁ ⊕ Fin k) K))
  have hcomap_eq : I_img.comap (linearPullbackAlgEquiv L.symm).toRingHom =
      I_pad.map (MvPolynomial.renameEquiv K eFin).toRingHom := by
    ext F
    rw [ideal_map_renameEquiv_eq_comap, Ideal.mem_comap, Ideal.mem_comap]
    dsimp only [I_pad]
    rw [sup_span_coordVars_eq_comap I_V, Ideal.mem_comap]
    simp only [I_img, I_V, MvPolynomial.mem_vanishingIdeal_iff, hcone_img, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, aeval_eq_eval]
    refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
    have hEv : eval v (aeval (Sum.elim X (fun _ ↦ 0)) (renameEquiv K eFin.symm F)) =
        eval (fun m ↦ Sum.elim v (fun _ ↦ 0) (eFin.symm m)) F := by
      rw [← aeval_eq_eval, ← aeval_eq_eval]
      have hcomp : ((aeval v).comp (aeval (Sum.elim X (fun _ ↦ 0)))).comp
          (renameEquiv K eFin.symm).toAlgHom =
          aeval (fun m ↦ Sum.elim v (fun _ ↦ 0) (eFin.symm m)) :=
        MvPolynomial.algHom_ext fun m ↦ by
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, aeval_X]
          change aeval v (aeval (Sum.elim X (fun _ ↦ 0)) (rename eFin.symm (X m))) = _
          rw [rename_X, aeval_X]; cases eFin.symm m <;> simp
      exact AlgHom.congr_fun hcomp F
    change eval (f v) ((linearPullbackAlgEquiv L.symm) F) = 0 ↔
      eval v (aeval (Sum.elim X (fun _ ↦ 0)) (renameEquiv K eFin.symm F)) = 0
    rw [show eval (f v) ((linearPullbackAlgEquiv L.symm) F) = eval (L.symm (f v)) F from
      aeval_toMatrix'_eval L.symm.toLinearMap F (f v), ← hL_inl v, L.symm_apply_apply, hEv]
  rw [projVarietyDegree_def, projVarietyDegree_def]
  change projIdealDegree I_img = projIdealDegree I_V
  rw [← projIdealDegree_comap_linearEquiv L.symm I_img, hcomap_eq]
  exact projIdealDegree_eq_of_hilbertFunction_eq fun t ↦
    (hilbertFunction_map_renameEquiv eFin I_pad t).trans
      (hilbertFunction_sup_span_coordVars I_V t)

end HilbertDegreeInvariance

/-! ### 2. Regularity monotonicity, subspace obstruction, and specialization criteria -/

section RegularityCriteria

variable {K : Type*} [Field K]

private lemma isRegular_rename_inl_iff {σ τ R : Type*} [CommRing R]
    {rs : List (MvPolynomial σ R)} :
    IsRegular (MvPolynomial (σ ⊕ τ) R) (rs.map (rename (Sum.inl : σ → σ ⊕ τ))) ↔
      IsRegular (MvPolynomial σ R) rs := by
  let A := MvPolynomial σ R; let B := MvPolynomial τ A
  let e : B ≃ₐ[R] MvPolynomial (σ ⊕ τ) R :=
    (MvPolynomial.sumAlgEquiv R τ σ).symm.trans (MvPolynomial.renameEquiv R (Equiv.sumComm τ σ))
  have heC : ∀ p : A, e (algebraMap A B p) = rename Sum.inl p := fun p ↦ by
    have h2 : (MvPolynomial.sumAlgEquiv R τ σ).symm (algebraMap A B p) = rename Sum.inr p :=
      (MvPolynomial.sumAlgEquiv R τ σ).injective (by
        rw [AlgEquiv.apply_symm_apply]
        exact (AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr R τ σ) p).symm)
    simp only [e, AlgEquiv.trans_apply, h2, renameEquiv_apply]
    change rename (Equiv.sumComm τ σ) (rename Sum.inr p) = _; rw [rename_rename]; rfl
  have hfor : List.Forall₂
      (fun (r : B) (s' : MvPolynomial (σ ⊕ τ) R) ↦
        ∀ x, e.toAddEquiv (r • x) = s' • e.toAddEquiv x)
      (rs.map (algebraMap A B)) (rs.map (rename (Sum.inl : σ → σ ⊕ τ))) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun p _ x ↦ by
      change e (algebraMap A B p * x) = rename Sum.inl p * e x; rw [map_mul, heC p]
  constructor
  · intro hreg
    let π : MvPolynomial (σ ⊕ τ) R →ₐ[R] A := MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0))
    let rInl : A →+* MvPolynomial (σ ⊕ τ) R := (rename (Sum.inl : σ → σ ⊕ τ)).toRingHom
    have hmap_ofList : ∀ l : List A, Ideal.ofList (l.map (rename (Sum.inl : σ → σ ⊕ τ))) =
        (Ideal.ofList l).map rInl := fun l ↦ (Ideal.map_ofList (f := rInl) (rs := l)).symm
    rw [RingTheory.Sequence.isRegular_iff] at hreg ⊢
    refine ⟨?_, fun htop ↦ hreg.2 ?_⟩
    · rw [isWeaklyRegular_iff_Fin] at hreg ⊢
      intro i
      let j : Fin (rs.map (rename (Sum.inl : σ → σ ⊕ τ))).length := ⟨i.val, by simp⟩
      have hi := hreg.1 j
      rw [((Submodule.quotEquivOfEq _ _ (by
        rw [Ideal.smul_eq_mul, Ideal.mul_top])).isSMulRegular_congr _)] at hi ⊢
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hi ⊢
      intro g hg
      have hmem := hi (rename Sum.inl g) (by
        simp only [j, Fin.getElem_fin, List.getElem_map]
        rw [smul_eq_mul, ← map_mul, ← List.map_take, hmap_ofList]
        exact Ideal.mem_map_of_mem rInl hg)
      rw [← List.map_take, hmap_ofList] at hmem
      have h1 := Ideal.mem_map_of_mem π.toRingHom hmem
      have hcomp : π.toRingHom.comp rInl = RingHom.id _ :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp [π, rInl]; rfl)
          (fun _ ↦ by simp [π, rInl]; rfl)
      rw [Ideal.map_map, hcomp, Ideal.map_id] at h1
      change π (rename Sum.inl g) ∈ Ideal.ofList (rs.take i.val) at h1
      rwa [show π (rename Sum.inl g) = g by
        dsimp only [π]; rw [aeval_rename]; exact aeval_X_left_apply g] at h1
    · have h1 : (1 : A) ∈ Ideal.ofList rs := by
        rw [← Ideal.mul_top (Ideal.ofList rs), ← Ideal.smul_eq_mul, ← htop]
        exact Submodule.mem_top
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact ((Ideal.eq_top_iff_one _).mpr (by
        rw [hmap_ofList]; simpa using Ideal.mem_map_of_mem rInl h1)).symm
  · intro hP
    have : Nontrivial A := hP.nontrivial
    have : Module.Free A B := Module.Free.of_basis (MvPolynomial.basisMonomials τ A)
    have : Nontrivial B := inferInstance
    have : Module.FaithfullyFlat A B := inferInstance
    exact (e.toAddEquiv.isRegular_congr hfor).mp (hP.of_faithfullyFlat (S := B))

/-- **Variable-Extension Regularity Equivalence**: for any injective variable map
`ι : Fin m₁ → Fin m₂`, a sequence `P` in `R[X_0, ..., X_{m₁-1}]` is regular if and only if
`rename ι ∘ P` is regular in `R[X_0, ..., X_{m₂-1}]`. -/
theorem isRegular_rename_comp_iff {m₁ m₂ s : ℕ} {R : Type*} [CommRing R]
    {ι : Fin m₁ → Fin m₂} (hι : Function.Injective ι) (P : Fin s → MvPolynomial (Fin m₁) R) :
    IsRegular (MvPolynomial (Fin m₂) R) (List.ofFn fun j ↦ rename ι (P j)) ↔
      IsRegular (MvPolynomial (Fin m₁) R) (List.ofFn P) := by
  classical
  let τ := {k : Fin m₂ // k ∉ Set.range ι}
  let e : Fin m₁ ⊕ τ ≃ Fin m₂ :=
    { toFun := Sum.elim ι Subtype.val
      invFun := fun k ↦ if hk : k ∈ Set.range ι then Sum.inl hk.choose else Sum.inr ⟨k, hk⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i =>
          dsimp only [Sum.elim]; split_ifs with hmem
          · congr 1; exact hι hmem.choose_spec
          · exact (hmem ⟨i, rfl⟩).elim
        | inr j =>
          dsimp only [Sum.elim]; split_ifs with hmem
          · exact (j.2 hmem).elim
          · rfl
      right_inv := fun k ↦ by dsimp only; split_ifs with hk; exacts [hk.choose_spec, rfl] }
  let φ : MvPolynomial (Fin m₁ ⊕ τ) R ≃ₐ[R] MvPolynomial (Fin m₂) R := renameEquiv R e
  have hfor : List.Forall₂
      (fun (r : MvPolynomial (Fin m₁ ⊕ τ) R) (s' : MvPolynomial (Fin m₂) R) ↦
        ∀ x, φ.toAddEquiv (r • x) = s' • φ.toAddEquiv x)
      ((List.ofFn P).map (rename (Sum.inl : Fin m₁ → Fin m₁ ⊕ τ)))
      (List.ofFn fun j ↦ rename ι (P j)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun j _ x ↦ by
      change φ (rename Sum.inl (P j) * x) = rename ι (P j) * φ x
      rw [map_mul]; congr 1
      change rename e (rename Sum.inl (P j)) = _; rw [rename_rename]; rfl
  rw [← (φ.toAddEquiv.isRegular_congr hfor), isRegular_rename_inl_iff]

/-- **Subset Regularity Monotonicity**: if `P : Fin s₂ → R[X]` is a positive-degree homogeneous
regular sequence and `e : Fin s₁ → Fin s₂` is injective, then the subfamily `P ∘ e` is regular. -/
theorem isRegular_comp_of_isRegular {m s₁ s₂ : ℕ} {R : Type*} [CommRing R]
    {d : Fin s₂ → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s₂ → MvPolynomial (Fin m) R}
    (hP_hom : ∀ j, (P j).IsHomogeneous (d j))
    (hP_reg : IsRegular (MvPolynomial (Fin m) R) (List.ofFn P))
    {e : Fin s₁ → Fin s₂} (he : Function.Injective e) :
    IsRegular (MvPolynomial (Fin m) R) (List.ofFn (P ∘ e)) := by
  classical
  let rest : List (Fin s₂) := (List.finRange s₂).filter (fun j ↦ j ∉ Set.range e)
  have hperm_idx : (List.finRange s₂).Perm (List.ofFn e ++ rest) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange s₂)
      (List.nodup_append.mpr ⟨by rw [List.ofFn_eq_map]; exact (List.nodup_finRange s₁).map he,
        (List.nodup_finRange s₂).filter _, fun a ha b hb hab ↦ by
          subst hab; rw [List.mem_ofFn] at ha; rw [List.mem_filter] at hb
          exact (by simpa using hb.2 : a ∉ Set.range e) ha⟩)).mpr fun j ↦ by
      simp only [List.mem_finRange, List.mem_append, List.mem_ofFn, List.mem_filter,
        true_and, decide_eq_true_eq, true_iff]; exact em (j ∈ Set.range e)
  have hperm : (List.ofFn P).Perm (List.ofFn (P ∘ e) ++ rest.map P) := by
    rw [List.ofFn_eq_map, show List.ofFn (P ∘ e) = (List.ofFn e).map P by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map], ← List.map_append]
    exact hperm_idx.map P
  have hrs_hom : ∀ r ∈ List.ofFn P, ∃ k ≥ 1, r ∈ homogeneousSubmodule (Fin m) R k := fun r hr ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d j, hd j, hP_hom j⟩
  exact (hP_reg.of_perm_of_gradedRing (homogeneousSubmodule (Fin m) R) hperm
    hrs_hom).sublist_of_gradedRing (homogeneousSubmodule (Fin m) R) (List.sublist_append_left _ _)
    fun r hr ↦ hrs_hom r (hperm.mem_iff.mpr hr)

/-- **Non-CI Propagation under Variable and Equation Extensions**: if `P₀` is NOT regular in
`R[X_0, ..., X_{m₁-1}]`, and `P` is any positive-degree homogeneous family in
`R[X_0, ..., X_{m₂-1}]` containing `rename ι ∘ P₀` via injective maps `ι : Fin m₁ → Fin m₂` and
`e : Fin s₁ → Fin s₂`, then `P` is NOT regular in `R[X_0, ..., X_{m₂-1}]`. -/
theorem not_isRegular_of_not_isRegular_sub {m₁ m₂ s₁ s₂ : ℕ} {R : Type*} [CommRing R]
    {d : Fin s₂ → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s₂ → MvPolynomial (Fin m₂) R}
    (hP_hom : ∀ j, (P j).IsHomogeneous (d j))
    {P₀ : Fin s₁ → MvPolynomial (Fin m₁) R}
    (hP₀_not : ¬ IsRegular (MvPolynomial (Fin m₁) R) (List.ofFn P₀))
    {ι : Fin m₁ → Fin m₂} (hι : Function.Injective ι)
    {e : Fin s₁ → Fin s₂} (he : Function.Injective e)
    (hcompat : ∀ j : Fin s₁, P (e j) = rename ι (P₀ j)) :
    ¬ IsRegular (MvPolynomial (Fin m₂) R) (List.ofFn P) := fun hP_reg ↦ by
  have hsub := isRegular_comp_of_isRegular hd hP_hom hP_reg he
  rw [show (P ∘ e) = fun j ↦ rename ι (P₀ j) from funext hcompat,
    isRegular_rename_comp_iff hι] at hsub
  exact hP₀_not hsub

/-- **Linear-Subspace Krull Dimension Lower Bound**: over an infinite field `K`, if
`P : Fin s → K[X_0, ..., X_{m-1}]` vanish identically on a `K`-linear subspace
`W : Submodule K (Fin m → K)`, then `Module.finrank K W ≤ ringKrullDim (K[X] ⧸ baseIdeal P)`. -/
theorem finrank_le_ringKrullDim_quotient_of_vanish_on_submodule [Infinite K] {m s : ℕ}
    {P : Fin s → MvPolynomial (Fin m) K} (W : Submodule K (Fin m → K))
    (hvan : ∀ j (w : Fin m → K), w ∈ W → eval w (P j) = 0) :
    ((Module.finrank K W : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) := by
  let k := Module.finrank K W
  let eW : (Fin k → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq (Fin k → K) W (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let incl : (Fin k → K) →ₗ[K] (Fin m → K) := W.subtype.comp eW.toLinearMap
  have hincl_inj : Function.Injective incl := Subtype.val_injective.comp eW.injective
  let φ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin k) K :=
    MvPolynomial.aeval (LinearMap.toMatrix' incl).toMvPolynomial
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range incl)
    let proj : (Fin m → K) →ₗ[K] (Fin k → K) :=
      (LinearEquiv.ofInjective incl hincl_inj).symm.toLinearMap.comp
        ((LinearMap.fst K (LinearMap.range incl) U).comp
          (Submodule.prodEquivOfIsCompl _ _ hU).symm.toLinearMap)
    have hproj_incl : proj.comp incl = LinearMap.id := LinearMap.ext fun t ↦ by
      have h1 : (Submodule.prodEquivOfIsCompl _ _ hU).symm (incl t) =
          (⟨incl t, ⟨t, rfl⟩⟩, 0) :=
        (Submodule.prodEquivOfIsCompl _ _ hU).injective (by
          rw [LinearEquiv.apply_symm_apply]
          change incl t = incl.range.subtype ⟨incl t, ⟨t, rfl⟩⟩ + U.subtype 0; simp)
      change (LinearEquiv.ofInjective incl hincl_inj).symm
        ((Submodule.prodEquivOfIsCompl _ _ hU).symm (incl t)).1 = t
      rw [h1]; exact (LinearEquiv.ofInjective incl hincl_inj).symm_apply_apply t
    let ψ : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin m) K :=
      MvPolynomial.aeval (LinearMap.toMatrix' proj).toMvPolynomial
    have hcomp : φ.comp ψ = AlgHom.id K (MvPolynomial (Fin k) K) :=
      MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, φ, aeval_X]
        change MvPolynomial.bind₁ (LinearMap.toMatrix' incl).toMvPolynomial
          ((LinearMap.toMatrix' proj).toMvPolynomial i) = X i
        rw [← Matrix.toMvPolynomial_mul, ← LinearMap.toMatrix'_comp, hproj_incl,
          LinearMap.toMatrix'_id, Matrix.toMvPolynomial_one]
    exact fun q ↦ ⟨ψ q, AlgHom.congr_fun hcomp q⟩
  have hle_ker : baseIdeal P ≤ RingHom.ker φ.toRingHom := by
    rw [baseIdeal_def, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact MvPolynomial.funext fun t ↦ by
      rw [map_zero]; exact (aeval_toMatrix'_eval incl (P j) t).trans (hvan j _ (eW t).2)
  let π : MvPolynomial (Fin m) K ⧸ baseIdeal P →+* MvPolynomial (Fin k) K :=
    Ideal.Quotient.lift (baseIdeal P) φ.toRingHom fun _ ha ↦ RingHom.mem_ker.mp (hle_ker ha)
  have hdim_le := ringKrullDim_le_of_surjective π fun q ↦ by
    obtain ⟨f, rfl⟩ := hφ_surj q; exact ⟨Ideal.Quotient.mk (baseIdeal P) f, rfl⟩
  rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim_le

/-- **Linear-Subspace Non-CI Obstruction**: over an infinite field `K`, if positive-degree
homogeneous polynomials `P : Fin s → K[X_0, ..., X_{m-1}]` vanish identically on a `K`-linear
subspace `W ⊆ K^m` with `m < Module.finrank K W + s`, then `List.ofFn P` is NOT regular. -/
theorem not_isRegular_of_vanish_on_submodule [Infinite K] {m s : ℕ}
    {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j)) (W : Submodule K (Fin m → K))
    (hvan : ∀ j (w : Fin m → K), w ∈ W → eval w (P j) = 0)
    (hdim : m < Module.finrank K W + s) :
    ¬ IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) := by
  rw [isRegular_mvPolynomial_iff_ringKrullDim_add_eq hd hP]
  intro heq
  have hle : ((Module.finrank K W + s : ℕ) : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := by
    rw [Nat.cast_add, ← heq]
    exact add_le_add_left (finrank_le_ringKrullDim_quotient_of_vanish_on_submodule W hvan) _
  have hnat : Module.finrank K W + s ≤ m := by exact_mod_cast hle
  omega

/-- **Algebraic Linear Specialization CI Criterion (arbitrary field `K`)**: if
`P : Fin s → K[X_0, ..., X_{m-1}]` (`s ≤ m`) are homogeneous of positive degrees, and there exists
an injective linear map `L : (Fin s → K) →ₗ[K] (Fin m → K)` whose polynomial pullback
`φ(P_j) = P_j ∘ L` generates an ideal in `K[T_0, ..., T_{s-1}]` whose radical contains every
variable `X k` (`k : Fin s`), then `List.ofFn P` is regular in `K[X_0, ..., X_{m-1}]`. -/
theorem isRegular_of_linear_pullback_radical {m s : ℕ} (hsm : s ≤ m)
    {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j))
    (L : (Fin s → K) →ₗ[K] (Fin m → K)) (hL : Function.Injective L)
    (hrad : ∀ k : Fin s, (X k : MvPolynomial (Fin s) K) ∈
      (Ideal.span (Set.range fun j : Fin s ↦
        MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial (P j))).radical) :
    IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) := by
  let r := m - s
  let eFin : Fin s ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨Φ, hΦ_inl⟩ := extendInjLinearEquiv eFin L hL
  let ψ : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K := linearPullbackAlgEquiv Φ
  let P' : Fin s → MvPolynomial (Fin m) K := fun j ↦ ψ (P j)
  have hP'_hom : ∀ j, (P' j).IsHomogeneous (d j) := fun j ↦
    isHomogeneous_aeval_toMatrix' Φ.toLinearMap (hP j)
  have hreg_iff : IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) ↔
      IsRegular (MvPolynomial (Fin m) K) (List.ofFn P') := ψ.toAddEquiv.isRegular_congr (by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun j _ x ↦ map_mul ψ (P j) x)
  rw [hreg_iff, isRegular_mvPolynomial_iff_ringKrullDim_add_eq hd hP'_hom]
  let π : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin s) K :=
    MvPolynomial.aeval fun idx ↦ Sum.elim X (fun _ ↦ 0) (eFin.symm idx)
  have hπ_pull : ∀ f : MvPolynomial (Fin m) K,
      π (ψ f) = MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial f := fun f ↦ by
    change (π.comp ψ.toAlgHom) f = _
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun idx ↦ ?_) f
    let incl : (Fin s → K) →ₗ[K] (Fin m → K) :=
      { toFun := fun t k ↦ Sum.elim t (fun _ ↦ 0) (eFin.symm k)
        map_add' := fun _ _ ↦ by funext k; cases h : eFin.symm k <;> simp [h]
        map_smul' := fun _ _ ↦ by funext k; cases h : eFin.symm k <;> simp [h] }
    have hπ_eq : π = MvPolynomial.aeval (LinearMap.toMatrix' incl).toMvPolynomial :=
      MvPolynomial.algHom_ext fun k ↦ by
        simp only [π, aeval_X, Matrix.toMvPolynomial, LinearMap.toMatrix'_apply]
        cases hk : eFin.symm k with
        | inl i' =>
          symm; rw [Finset.sum_eq_single i'
            (fun j _ hj ↦ by simp [incl, hk, Pi.single_eq_of_ne (Ne.symm hj)])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [incl, hk, X]
        | inr _ => simp [incl, hk]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, show ψ (X idx) =
        (LinearMap.toMatrix' Φ.toLinearMap).toMvPolynomial idx from by
      change MvPolynomial.aeval _ (X idx) = _; rw [aeval_X], hπ_eq, aeval_X]
    change MvPolynomial.bind₁ (LinearMap.toMatrix' incl).toMvPolynomial
      ((LinearMap.toMatrix' Φ.toLinearMap).toMvPolynomial idx) = _
    rw [← Matrix.toMvPolynomial_mul, ← LinearMap.toMatrix'_comp,
      show Φ.toLinearMap.comp incl = L from LinearMap.ext fun t ↦ hΦ_inl t]
  let ell : Fin r → MvPolynomial (Fin m) K := fun j ↦ X (eFin (Sum.inr j))
  let J : Ideal (MvPolynomial (Fin m) K) := baseIdeal P' ⊔ Ideal.span (Set.range ell)
  have hsub_mem : ∀ f : MvPolynomial (Fin m) K,
      f - rename (fun i : Fin s ↦ eFin (Sum.inl i)) (π f) ∈ Ideal.span (Set.range ell) := by
    intro f
    have h1 := Ideal.mem_map_of_mem (renameEquiv K eFin).toRingHom
      (sub_rename_inl_aeval_mem_span_inr (K := K) (renameEquiv K eFin.symm f))
    have hmap_span : (Ideal.span (Set.range fun j : Fin r ↦
        (X (Sum.inr j) : MvPolynomial (Fin s ⊕ Fin r) K))).map
        (renameEquiv K eFin).toRingHom = Ideal.span (Set.range ell) := by
      rw [Ideal.map_span, ← Set.range_comp]
      exact congrArg (Ideal.span ∘ Set.range) (funext fun j ↦ by simp [ell])
    rw [hmap_span, map_sub] at h1
    have h1' : f - (renameEquiv K eFin) (rename Sum.inl
        (MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0)) (renameEquiv K eFin.symm f))) ∈
        Ideal.span (Set.range ell) := by simpa using h1
    have h2 : (renameEquiv K eFin) (rename Sum.inl
        (MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0)) (renameEquiv K eFin.symm f))) =
        rename (fun i : Fin s ↦ eFin (Sum.inl i)) (π f) := by
      have hπf : MvPolynomial.aeval (Sum.elim X (fun _ ↦ 0)) (renameEquiv K eFin.symm f) =
          π f := by
        rw [renameEquiv_apply, aeval_rename]; rfl
      rw [hπf, renameEquiv_apply, rename_rename]; rfl
    rwa [h2] at h1'
  have hX_mem : ∀ idx : Fin m, (X idx : MvPolynomial (Fin m) K) ∈ idealOfVars (Fin m) K :=
    fun _ ↦ by rw [← ker_constantCoeff, RingHom.mem_ker]; simp
  have hP'_le : baseIdeal P' ≤ idealOfVars (Fin m) K := by
    rw [baseIdeal_def, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, ← ker_constantCoeff, RingHom.mem_ker]
    exact (hP'_hom j).constantCoeff_eq_zero (by have := hd j; omega)
  have hrad_eq : J.radical = idealOfVars (Fin m) K := le_antisymm
    ((isMaximal_idealOfVars (Fin m) K).isPrime.isRadical.radical_le_iff.mpr
      (sup_le hP'_le (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hX_mem _))))
    (by
      rw [idealOfVars, Ideal.span_le]; rintro _ ⟨idx, rfl⟩
      cases h : eFin.symm idx with
      | inr j =>
        rw [(Equiv.symm_apply_eq eFin).mp h]
        exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
      | inl i =>
        rw [(Equiv.symm_apply_eq eFin).mp h]
        obtain ⟨n, hn⟩ := hrad i
        refine ⟨n, ?_⟩
        have hren : rename (fun a : Fin s ↦ eFin (Sum.inl a)) (X i ^ n) ∈ J := by
          refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
            (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
            (fun c _ _ hg ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hg) hn
          dsimp only at hj; rw [← hj, ← hπ_pull (P j)]
          rw [show rename (fun a : Fin s ↦ eFin (Sum.inl a)) (π (P' j)) =
              P' j - (P' j - rename (fun a : Fin s ↦ eFin (Sum.inl a)) (π (P' j))) by ring]
          exact Ideal.sub_mem _
            (Ideal.mem_sup_left (by rw [baseIdeal_def]; exact Ideal.subset_span ⟨j, rfl⟩))
            (Ideal.mem_sup_right (hsub_mem (P' j)))
        simpa [map_pow, rename_X] using hren)
  have hdim_J : ringKrullDim (MvPolynomial (Fin m) K ⧸ J) = 0 := by
    have hrad_dim : ringKrullDim (MvPolynomial (Fin m) K ⧸ J.radical) =
        ringKrullDim (MvPolynomial (Fin m) K ⧸ J) := by
      rw [ringKrullDim_quotient, ringKrullDim_quotient]
      rw [show PrimeSpectrum.zeroLocus (J.radical : Set (MvPolynomial (Fin m) K)) =
          PrimeSpectrum.zeroLocus (J : Set (MvPolynomial (Fin m) K)) by
        ext p; simp [PrimeSpectrum.mem_zeroLocus]]
    rw [← hrad_dim, hrad_eq, ringKrullDim_eq_of_ringEquiv
      ((Ideal.quotEquivOfEq (ker_constantCoeff (σ := Fin m) (R := K)).symm).trans
        (RingHom.quotientKerEquivOfSurjective fun c ↦ ⟨C c, by simp⟩)),
      ringKrullDim_eq_zero_of_field]
  let A := MvPolynomial (Fin m) K ⧸ baseIdeal P'
  let 𝔪A : Ideal A := (idealOfVars (Fin m) K).map (Ideal.Quotient.mk (baseIdeal P'))
  have h𝔪A_max : 𝔪A.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hP'_le)
  have hdim_ub : ringKrullDim A ≤ (r : WithBot ℕ∞) := by
    have hJ_map : J.map (Ideal.Quotient.mk (baseIdeal P')) =
        Ideal.span (Set.range fun j : Fin r ↦ Ideal.Quotient.mk (baseIdeal P') (ell j)) := by
      dsimp only [J]
      rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp]
      rfl
    have hht := Ideal.height_le_ringKrullDim_quotient_add_encard (p := 𝔪A)
      (Set.range fun j : Fin r ↦ Ideal.Quotient.mk (baseIdeal P') (ell j))
      (by rintro _ ⟨j, rfl⟩; exact Ideal.mem_map_of_mem _ (hX_mem _))
    rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hJ_map.symm).trans
      (DoubleQuot.quotQuotEquivQuotOfLE le_sup_left)), hdim_J, zero_add] at hht
    have henc : (Set.range fun j : Fin r ↦ Ideal.Quotient.mk (baseIdeal P') (ell j)).encard ≤ r :=
      by rw [← Set.image_univ]; exact (Set.encard_image_le _ Set.univ).trans (by simp)
    have hht_le : 𝔪A.height ≤ r := by
      have h1 : (𝔪A.height : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
        hht.trans (by exact_mod_cast henc)
      exact_mod_cast h1
    have hA_dim : ringKrullDim A ≤ 𝔪A.height := by
      rw [ringKrullDim, Order.krullDim]; refine iSup_le fun l ↦ ?_
      obtain ⟨Q₀, hQ₀_min, hQ₀_le⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
      let p : Ideal (MvPolynomial (Fin m) K) := Q₀.comap (Ideal.Quotient.mk (baseIdeal P'))
      have hp_min : p ∈ (baseIdeal P').minimalPrimes := by
        rw [Ideal.minimalPrimes_eq_comap]; exact ⟨Q₀, hQ₀_min, rfl⟩
      have hp_hom := (isHomogeneous_baseIdeal hP'_hom).isHomogeneous_of_mem_minimalPrimes hp_min
      have hQ₀_le_𝔪A : Q₀ ≤ 𝔪A := by
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q₀]
        exact Ideal.map_mono fun f hf ↦ by
          rw [← ker_constantCoeff, RingHom.mem_ker]; by_contra hc
          have h0 : C (constantCoeff f) ∈ p := by
            have hcomp := homogeneousComponent_mem_of_mem hp_hom hf 0
            rwa [homogeneousComponent_zero, ← constantCoeff_eq] at hcomp
          exact hp_min.1.1.ne_top (Ideal.eq_top_of_isUnit_mem p h0 ((IsUnit.mk0 _ hc).map C))
      have : Q₀.IsPrime := hQ₀_min.1.1
      have : IsDomain (A ⧸ Q₀) := (Ideal.Quotient.isDomain_iff_prime Q₀).mpr hQ₀_min.1.1
      have : Algebra.FiniteType K (A ⧸ Q₀) := Algebra.FiniteType.of_surjective
        ((Ideal.Quotient.mkₐ K Q₀).comp (Ideal.Quotient.mkₐ K (baseIdeal P')))
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      let 𝔪Q : Ideal (A ⧸ Q₀) := 𝔪A.map (Ideal.Quotient.mk Q₀)
      have : 𝔪Q.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
        Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hQ₀_le_𝔪A)
      have hl_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Q₀) := by
        rw [ringKrullDim_quotient]
        exact Order.LTSeries.length_le_krullDim
          (⟨l.length, fun i ↦ ⟨l i, hQ₀_le.trans (l.head_le i)⟩, fun i ↦ l.step i⟩ :
            LTSeries (PrimeSpectrum.zeroLocus (Q₀ : Set A)))
      exact hl_le.trans ((TauCeti.height_eq_ringKrullDim_of_isMaximal K 𝔪Q).symm.le.trans
        (by exact_mod_cast Ideal.height_map_quotientMk_le hQ₀_le_𝔪A))
    exact hA_dim.trans (by exact_mod_cast hht_le)
  have hdim_lb : (m : WithBot ℕ∞) ≤ ringKrullDim A + (s : WithBot ℕ∞) := by
    have hht := Ideal.height_le_height_add_encard_of_subset (Set.range P')
      (p := idealOfVars (Fin m) K) (Set.range_subset_iff.mpr fun j ↦ by
        rw [← ker_constantCoeff]
        exact (hP'_hom j).constantCoeff_eq_zero (by have := hd j; omega))
    rw [MvPolynomial.height_eq_natCard_of_isMaximal (idealOfVars (Fin m) K),
      Nat.card_eq_fintype_card, Fintype.card_fin, ← baseIdeal_def] at hht
    have henc : (Set.range P').encard ≤ s := by
      rw [← Set.image_univ]; exact (Set.encard_image_le P' Set.univ).trans (by simp)
    have hle1 : (m : WithBot ℕ∞) ≤ (𝔪A.height : WithBot ℕ∞) + (s : WithBot ℕ∞) := by
      exact_mod_cast hht.trans (add_le_add_right henc _)
    have : 𝔪A.IsPrime := h𝔪A_max.isPrime
    exact hle1.trans (add_le_add_left Ideal.height_le_ringKrullDim_of_isPrime _)
  refine le_antisymm ?_ hdim_lb
  calc ringKrullDim A + (s : WithBot ℕ∞)
      ≤ (r : WithBot ℕ∞) + (s : WithBot ℕ∞) := add_le_add_left hdim_ub _
    _ = ((r + s : ℕ) : WithBot ℕ∞) := by push_cast; rfl
    _ = (m : WithBot ℕ∞) := by rw [show r + s = m by omega]

/-- **Triangular Linear Specialization CI Criterion (arbitrary field `K`)**: if
`P : Fin s → K[X_0, ..., X_{m-1}]` (`s ≤ m`) are positive-degree homogeneous polynomials and
`L : (Fin s → K) →ₗ[K] (Fin m → K)` is injective such that for each `k : Fin s`, the pulled-back
polynomial `φ(P_k) = P_k ∘ L` has the form `c_k * X_k ^ e_k + g_k` with `c_k ≠ 0` and
`g_k ∈ Ideal.span {X i | i < k}`, then `List.ofFn P` is regular in `K[X_0, ..., X_{m-1}]`. -/
theorem isRegular_of_triangular_linear_specialization {m s : ℕ} (hsm : s ≤ m)
    {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j))
    (L : (Fin s → K) →ₗ[K] (Fin m → K)) (hL : Function.Injective L)
    (c : Fin s → K) (hc : ∀ k, c k ≠ 0) (e : Fin s → ℕ)
    (htri : ∀ k : Fin s,
      MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial (P k) - C (c k) * X k ^ e k ∈
        Ideal.span {f : MvPolynomial (Fin s) K | ∃ i : Fin s, i < k ∧ f = X i}) :
    IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) := by
  let I : Ideal (MvPolynomial (Fin s) K) := Ideal.span (Set.range fun j : Fin s ↦
    MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial (P j))
  refine isRegular_of_linear_pullback_radical hsm hd hP L hL fun k ↦ ?_
  have hall : ∀ n (hn : n < s), (X ⟨n, hn⟩ : MvPolynomial (Fin s) K) ∈ I.radical := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; let k' : Fin s := ⟨n, hn⟩
      have hsub : Ideal.span {f : MvPolynomial (Fin s) K | ∃ i : Fin s, i < k' ∧ f = X i} ≤
          I.radical := Ideal.span_le.mpr fun f ⟨i, hik, hfeq⟩ ↦ hfeq ▸ ih i.val hik i.isLt
      have hpow : C (c k') * X k' ^ e k' ∈ I.radical := by
        simpa using Ideal.sub_mem I.radical (Ideal.le_radical (Ideal.subset_span ⟨k', rfl⟩))
          (hsub (htri k'))
      have hXpow : X k' ^ e k' ∈ I.radical := by
        have h2 := Ideal.mul_mem_left I.radical (C (c k')⁻¹) hpow
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc k'), map_one, one_mul] at h2
      obtain ⟨r, hr⟩ := hXpow; exact ⟨e k' * r, by rwa [pow_mul]⟩
  exact hall k.val k.isLt

/-- **Nullstellensatz Linear Specialization CI Criterion (`[IsAlgClosed K]`)**: if
`P : Fin s → K[X_0, ..., X_{m-1}]` (`s ≤ m`) are positive-degree homogeneous polynomials and
`L : (Fin s → K) →ₗ[K] (Fin m → K)` is injective such that `t = 0` is the only solution to
`∀ j, eval (L t) (P j) = 0`, then `List.ofFn P` is regular in `K[X_0, ..., X_{m-1}]`. -/
theorem isRegular_of_linear_zeroLocus_trivial [IsAlgClosed K] {m s : ℕ} (hsm : s ≤ m)
    {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j))
    (L : (Fin s → K) →ₗ[K] (Fin m → K)) (hL : Function.Injective L)
    (htriv : ∀ t : Fin s → K, (∀ j : Fin s, eval (L t) (P j) = 0) → t = 0) :
    IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) := by
  refine isRegular_of_linear_pullback_radical hsm hd hP L hL fun k ↦ ?_
  let J : Ideal (MvPolynomial (Fin s) K) := Ideal.span (Set.range fun j : Fin s ↦
    MvPolynomial.aeval (LinearMap.toMatrix' L).toMvPolynomial (P j))
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) J,
    MvPolynomial.mem_vanishingIdeal_iff]
  intro t ht
  have ht0 : t = 0 := htriv t fun j ↦ by
    rw [← aeval_toMatrix'_eval L (P j) t]
    exact (MvPolynomial.mem_zeroLocus_iff.mp ht) _ (Ideal.subset_span ⟨j, rfl⟩)
  subst ht0; simp

end RegularityCriteria

/-! ### 3. Concrete witnesses over `ℚ` and arbitrary fields -/

section ConcreteWitnesses

/-- Concrete smooth quadric `Q = X 0 * X 3 - X 1 * X 2` in `ℙ^3` over any field `K` (`ℚ`, `ℂ`),
forming a regular sequence of length `1` with Hilbert dimension `2` and projective degree `2`. -/
private theorem smoothQuadric_witness (K : Type*) [Field K] :
    let Q : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2
    let I : Ideal (MvPolynomial (Fin 4) K) := Ideal.ofList [Q]
    MvPolynomial.HasHilbertDimDeg I 2 2 ∧ projIdealDegree I = 2 := by
  intro Q I
  have hQ_hom : Q.IsHomogeneous 2 :=
    ((isHomogeneous_X K (0 : Fin 4)).mul (isHomogeneous_X K 3)).sub
      ((isHomogeneous_X K 1).mul (isHomogeneous_X K 2))
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (eval (![1, 0, 0, 1] : Fin 4 → K)) h0; simp [Q] at h1
  have hreg : IsWeaklyRegular (MvPolynomial (Fin 4) K) (List.ofFn fun _ : Fin 1 ↦ Q) := by
    rw [List.ofFn_succ, List.ofFn_zero, isWeaklyRegular_iff_Fin]
    intro i; fin_cases i
    have hbot : Ideal.ofList (List.take (0 : ℕ) [Q]) •
        (⊤ : Ideal (MvPolynomial (Fin 4) K)) = ⊥ := by simp
    change IsSMulRegular (MvPolynomial (Fin 4) K ⧸
      Ideal.ofList (List.take (0 : ℕ) [Q]) • (⊤ : Ideal (MvPolynomial (Fin 4) K))) Q
    rw [((Submodule.quotEquivOfEqBot _ hbot).isSMulRegular_congr _)]
    exact IsSMulRegular.of_ne_zero hQ_ne
  have hI_eq : Ideal.ofList (List.ofFn fun _ : Fin 1 ↦ Q) = I := by simp [I]
  have hdim : MvPolynomial.HasHilbertDimDeg I 2 2 := by
    rw [← hI_eq]
    simpa using hasHilbertDimDeg_completeIntersection_quadrics (N := 3) (s := 1) (by omega)
      hreg (fun _ ↦ hQ_hom)
  exact ⟨hdim, projIdealDegree_eq_of_hasHilbertDimDeg hdim⟩

/-- Concrete triangular specialization CI witness over `ℚ`: `[X 0 ^ 2, X 1 ^ 2 + X 0 * X 2]` in
`ℚ[X_0, X_1, X_2]` is regular. -/
theorem triangular_ci_witness_rat :
    IsRegular (MvPolynomial (Fin 3) ℚ)
      (List.ofFn ![(X 0 : MvPolynomial (Fin 3) ℚ) ^ 2, X 1 ^ 2 + X 0 * X 2]) := by
  let P : Fin 2 → MvPolynomial (Fin 3) ℚ := ![X 0 ^ 2, X 1 ^ 2 + X 0 * X 2]
  let L : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun t ↦ ![t 0, t 1, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hL : Function.Injective L := fun _ _ h ↦ by
    ext i; fin_cases i
    · simpa [L] using congrFun h 0
    · simpa [L] using congrFun h 1
  have hP_hom : ∀ j : Fin 2, (P j).IsHomogeneous 2 := fun j ↦ by
    fin_cases j
    · simpa [P] using (isHomogeneous_X ℚ (0 : Fin 3)).pow 2
    · exact ((isHomogeneous_X ℚ (1 : Fin 3)).pow 2).add
        ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 2))
  have hmat : ∀ k : Fin 3, (LinearMap.toMatrix' L).toMvPolynomial k =
      ![(X 0 : MvPolynomial (Fin 2) ℚ), X 1, 0] k := fun k ↦ by
    fin_cases k <;> simp [Matrix.toMvPolynomial, LinearMap.toMatrix'_apply, L, Fin.sum_univ_two, X]
  refine isRegular_of_triangular_linear_specialization (d := fun _ ↦ 2) (by omega)
    (fun _ ↦ by omega) hP_hom L hL (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ 2) fun k ↦ ?_
  fin_cases k <;> simp [hmat]

/-- Concrete linear-subspace non-CI witness over `ℚ`: `[X 0 ^ 2, X 0 * X 1]` in `ℚ[X_0, X_1, X_2]`
vanishes on the 2-dimensional plane `{x | x 0 = 0}` (`3 < 2 + 2`), hence is NOT regular. -/
theorem linear_subspace_non_ci_witness_rat :
    ¬ IsRegular (MvPolynomial (Fin 3) ℚ)
      (List.ofFn ![(X 0 : MvPolynomial (Fin 3) ℚ) ^ 2, X 0 * X 1]) := by
  let W : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj (0 : Fin 3))
  have hW_dim : Module.finrank ℚ W = 2 := by
    let e : (Fin 2 → ℚ) ≃ₗ[ℚ] W :=
      { toFun := fun t ↦ ⟨![0, t 0, t 1], by simp [W]⟩
        invFun := fun w ↦ ![w.1 1, w.1 2]
        left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun w ↦ Subtype.ext (by
          ext i; fin_cases i
          · exact (show w.1 0 = 0 from w.2).symm
          · rfl
          · rfl)
        map_add' := fun _ _ ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine not_isRegular_of_vanish_on_submodule (d := fun _ ↦ 2) (fun _ ↦ by omega) (fun j ↦ ?_) W
    (fun j w hw ↦ ?_) (by omega)
  · fin_cases j
    · simpa using (isHomogeneous_X ℚ (0 : Fin 3)).pow 2
    · simpa using (isHomogeneous_X ℚ (0 : Fin 3)).mul (isHomogeneous_X ℚ 1)
  · have hw0 : w 0 = 0 := hw; fin_cases j <;> simp [hw0]

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry
