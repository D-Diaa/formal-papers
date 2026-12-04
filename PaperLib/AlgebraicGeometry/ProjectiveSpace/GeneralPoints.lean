module

public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Basic
public import PaperLib.RingTheory.Ideal.WaldschmidtConstant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# General and Very General Points in Projective Space and Fat-Point Initial Degree

This module develops a coordinate-tuple framework for general and very general configurations of
`s` points in projective space `ℙ^N_K = Projectivization K (Fin (N + 1) → K)` over an arbitrary
field `K`, together with affine coordinate shifts, universal Taylor evaluation matrices, universal
fat-point initial-degree bounds, Zariski openness of initial-degree lower bounds, and the very
general Waldschmidt constant.

1. **Coordinate parameterization**: `Projectivization.IsNonzeroCoordTuple`,
   `Projectivization.pointOfTuple`, `Projectivization.pointSetOfTuple`, and
   `Projectivization.pointSetIdeal`, linking an `s`-tuple `a : Fin s → Fin (N + 1) → K` to the
   finite projective point set `X_a ⊆ ℙ^N_K` and its homogeneous ideal `I(X_a)`.
2. **General and very general points**: `Projectivization.HoldsForGeneralPoints` (principal
   nonempty Zariski-open locus `{F(a) ≠ 0}`) and `Projectivization.HoldsForVeryGeneralPoints`
   (countable intersection `⋂_k {F_k(a) ≠ 0}`), closure under implication, finite and countable
   conjunctions, nonemptiness over `[Infinite K]` and `[Uncountable K]`, and genericity of
   pairwise distinct nonzero tuples.
3. **Affine coordinate shifts, Taylor matrices, and fat-point initial degree**: exponent-degree
   finsets `finsuppDegEqFinset` and `finsuppDegLtFinset`, affine chart shifts `affineCoordShift`
   and `affineCoordShiftInv`, universal Taylor matrices `univTaylorMatrix`, the universal upper
   bound `α(I(X_a)^{(m)}) ≤ d` whenever `s * (N + m - 1).choose N < (N + d).choose N`, and
   Zariski openness of `d ≤ α(I(X_a)^{(m)})` via maximal minors.
4. **Very general Waldschmidt constant**: `Projectivization.veryGeneralWaldschmidt K N s`, its
   nonnegativity, attainment at very general points over `[Uncountable K]`, specialization lower
   bound from a single configuration, monotonicity in `s`, and evaluation `= 1` for `s = 1`.

## Main declarations

* `Projectivization.IsNonzeroCoordTuple`, `Projectivization.isNonzeroCoordTuple_def`,
  `Projectivization.isNonzeroCoordTuple_iff`, `Projectivization.pointOfTuple`,
  `Projectivization.pointOfTuple_def`, `Projectivization.pointSetOfTuple`,
  `Projectivization.mem_pointSetOfTuple_iff`, `Projectivization.card_pointSetOfTuple_le`,
  `Projectivization.card_pointSetOfTuple_eq_of_not_collinear`,
  `Projectivization.pointSetOfTuple_nonempty`, `Projectivization.pointSetIdeal`,
  `Projectivization.pointSetIdeal_def`,
  `Projectivization.isHomogeneous_minimalSymbolicPow_pointSetIdeal`,
  `Projectivization.isHomogeneous_intGrade_minimalSymbolicPow_pointSetIdeal`,
  `Projectivization.minimalSymbolicPow_pointSetIdeal_ne_bot`.
* `Projectivization.HoldsForGeneralPoints`, `Projectivization.holdsForGeneralPoints_def`,
  `Projectivization.holdsForGeneralPoints_iff`, `Projectivization.HoldsForVeryGeneralPoints`,
  `Projectivization.holdsForVeryGeneralPoints_def`,
  `Projectivization.holdsForVeryGeneralPoints_iff`,
  `Projectivization.HoldsForGeneralPoints.toVeryGeneral`,
  `Projectivization.HoldsForGeneralPoints.mono`,
  `Projectivization.HoldsForVeryGeneralPoints.mono`,
  `Projectivization.HoldsForGeneralPoints.and`,
  `Projectivization.HoldsForVeryGeneralPoints.and`,
  `Projectivization.HoldsForVeryGeneralPoints.iInf`,
  `Projectivization.HoldsForGeneralPoints.exists`,
  `Projectivization.HoldsForVeryGeneralPoints.exists`,
  `Projectivization.holdsForGeneralPoints_isNonzeroCoordTuple_and_distinct`.
* `Projectivization.finsuppDegEqFinset`, `Projectivization.finsuppDegEqFinset_def`,
  `Projectivization.mem_finsuppDegEqFinset`, `Projectivization.finsuppDegLtFinset`,
  `Projectivization.finsuppDegLtFinset_def`, `Projectivization.mem_finsuppDegLtFinset`,
  `Projectivization.card_finsuppDegLtFinset`, `Projectivization.affineCoordShift`,
  `Projectivization.affineCoordShift_def`, `Projectivization.affineCoordShift_X`,
  `Projectivization.affineCoordShiftInv`, `Projectivization.affineCoordShiftInv_def`,
  `Projectivization.affineCoordShiftInv_X`, `Projectivization.affineCoordShiftInv_comp_fwd`,
  `Projectivization.affineCoordShift_comp_inv`,
  `Projectivization.isHomogeneous_affineCoordShift`,
  `Projectivization.isHomogeneous_affineCoordShiftInv`,
  `Projectivization.mem_projPointIdeal_pow_of_affineCoordShift_coeff_zero`,
  `Projectivization.univTaylorEntry`, `Projectivization.univTaylorEntry_def`,
  `Projectivization.eval_univTaylorEntry`, `Projectivization.univTaylorMatrix`,
  `Projectivization.univTaylorMatrix_def`, `Projectivization.univTaylorMatrix_apply`,
  `Projectivization.eval_univTaylorMatrix_mulVec`,
  `Projectivization.initialDegree_minimalSymbolicPow_le_of_lt_choose`,
  `Projectivization.initialDegree_minimalSymbolicPow_le_of_binom_interval`,
  `Projectivization.holdsForGeneralPoints_le_initialDegree_of_exists`.
* `Projectivization.veryGeneralWaldschmidt`, `Projectivization.veryGeneralWaldschmidt_def`,
  `Projectivization.veryGeneralWaldschmidt_nonneg`,
  `Projectivization.le_veryGeneralWaldschmidt_of_holdsForVeryGeneralPoints`,
  `Projectivization.holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt`,
  `Projectivization.le_veryGeneralWaldschmidt_iff`,
  `Projectivization.le_veryGeneralWaldschmidt_of_exists`,
  `Projectivization.veryGeneralWaldschmidt_mono_points`,
  `Projectivization.veryGeneralWaldschmidt_one`.
-/

public section

namespace Projectivization

universe u

open scoped BigOperators DirectSum Matrix

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] TauCeti.mvPolynomialIntegerGradedAlgebra

/-! ### 1. Coordinate-Tuple Parameterization of Points in Projective Space -/

section CoordinateTuple

variable {K : Type u} [Field K]

/-- Predicate asserting that every row of a coordinate tuple `a : Fin s → Fin (N + 1) → K` is
nonzero, so that `a` parameterizes an `s`-tuple of points in `ℙ^N_K`. -/
def IsNonzeroCoordTuple {N s : ℕ} (a : Fin s → Fin (N + 1) → K) : Prop :=
  ∀ i : Fin s, a i ≠ 0

/-- Definitional expansion of `Projectivization.IsNonzeroCoordTuple`. -/
theorem isNonzeroCoordTuple_def {N s : ℕ} (a : Fin s → Fin (N + 1) → K) :
    IsNonzeroCoordTuple a = ∀ i : Fin s, a i ≠ 0 := by rfl

/-- Characterization of `Projectivization.IsNonzeroCoordTuple`. -/
@[simp]
theorem isNonzeroCoordTuple_iff {N s : ℕ} {a : Fin s → Fin (N + 1) → K} :
    IsNonzeroCoordTuple a ↔ ∀ i : Fin s, a i ≠ 0 := Iff.rfl

/-- The projective point `[v] ∈ ℙ^N_K` associated to a nonzero coordinate vector
`v : Fin (N + 1) → K`. -/
noncomputable def pointOfTuple {N : ℕ} (v : Fin (N + 1) → K) (hv : v ≠ 0) :
    Projectivization K (Fin (N + 1) → K) :=
  Projectivization.mk K v hv

/-- Definitional expansion of `Projectivization.pointOfTuple`. -/
theorem pointOfTuple_def {N : ℕ} (v : Fin (N + 1) → K) (hv : v ≠ 0) :
    pointOfTuple v hv = Projectivization.mk K v hv := by rfl

/-- The finite set of projective points `{ [a i] | a i ≠ 0 } ⊆ ℙ^N_K` determined by a coordinate
tuple `a : Fin s → Fin (N + 1) → K`. -/
noncomputable def pointSetOfTuple {N s : ℕ} (a : Fin s → Fin (N + 1) → K) :
    Finset (Projectivization K (Fin (N + 1) → K)) := by
  classical
  exact Finset.univ.image fun i : {i : Fin s // a i ≠ 0} ↦ pointOfTuple (a i.1) i.2

/-- Membership criterion for `Projectivization.pointSetOfTuple`: `P ∈ pointSetOfTuple a` if and
only if `P = pointOfTuple (a i) hi` for some index `i : Fin s` with `a i ≠ 0`. -/
@[simp]
theorem mem_pointSetOfTuple_iff {N s : ℕ} {a : Fin s → Fin (N + 1) → K}
    {P : Projectivization K (Fin (N + 1) → K)} :
    P ∈ pointSetOfTuple a ↔ ∃ (i : Fin s) (hi : a i ≠ 0), pointOfTuple (a i) hi = P := by
  classical
  unfold pointSetOfTuple
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]

/-- The point set `pointSetOfTuple a` has cardinality at most `s`. -/
theorem card_pointSetOfTuple_le {N s : ℕ} (a : Fin s → Fin (N + 1) → K) :
    (pointSetOfTuple a).card ≤ s := by
  classical
  unfold pointSetOfTuple
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ]
  exact (Fintype.card_subtype_le _).trans (by simp)

/-- If `a` is a nonzero coordinate tuple whose rows are pairwise non-collinear (i.e., no row is a
scalar multiple of another), then `pointSetOfTuple a` has exact cardinality `s`. -/
theorem card_pointSetOfTuple_eq_of_not_collinear {N s : ℕ} {a : Fin s → Fin (N + 1) → K}
    (ha : IsNonzeroCoordTuple a)
    (hnc : ∀ i j : Fin s, i ≠ j → ∀ c : K, c • a j ≠ a i) :
    (pointSetOfTuple a).card = s := by
  classical
  unfold pointSetOfTuple
  rw [Finset.card_image_of_injective _ (fun x y hxy ↦ Subtype.ext <| by
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (a x.1) (a y.1) _ _).mp hxy
    exact hnc x.1 y.1 hne c hc), Finset.card_univ,
    Fintype.card_congr (Equiv.subtypeUnivEquiv ha), Fintype.card_fin]

/-- Whenever `0 < s` and `a` is a nonzero coordinate tuple, `pointSetOfTuple a` is nonempty. -/
theorem pointSetOfTuple_nonempty {N s : ℕ} {a : Fin s → Fin (N + 1) → K}
    (hs : 0 < s) (ha : IsNonzeroCoordTuple a) : (pointSetOfTuple a).Nonempty :=
  ⟨pointOfTuple (a ⟨0, hs⟩) (ha ⟨0, hs⟩), mem_pointSetOfTuple_iff.mpr ⟨⟨0, hs⟩, ha ⟨0, hs⟩, rfl⟩⟩

/-- The homogeneous vanishing ideal `I(X_a) ⊆ MvPolynomial (Fin (N + 1)) K` of the finite
projective point set `pointSetOfTuple a`. -/
noncomputable def pointSetIdeal {N s : ℕ} (a : Fin s → Fin (N + 1) → K) :
    Ideal (MvPolynomial (Fin (N + 1)) K) :=
  (MvPolynomial.projPointsIdeal
    (pointSetOfTuple a : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal

/-- Definitional expansion of `Projectivization.pointSetIdeal`. -/
theorem pointSetIdeal_def {N s : ℕ} (a : Fin s → Fin (N + 1) → K) :
    pointSetIdeal a = (MvPolynomial.projPointsIdeal
      (pointSetOfTuple a : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal := by rfl

/-- Every minimal-prime symbolic power of `pointSetIdeal a` is homogeneous for the standard
`ℕ`-grading `MvPolynomial.homogeneousSubmodule`. -/
theorem isHomogeneous_minimalSymbolicPow_pointSetIdeal {N s : ℕ}
    (a : Fin s → Fin (N + 1) → K) (m : ℕ) :
    ((pointSetIdeal a).minimalSymbolicPow m).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
  MvPolynomial.isHomogeneous_minimalSymbolicPow_projPointsIdeal (pointSetOfTuple a) m

/-- Every minimal-prime symbolic power of `pointSetIdeal a` is homogeneous for the standard
`ℤ`-grading `TauCeti.mvPolynomialIntegerGrade`. -/
theorem isHomogeneous_intGrade_minimalSymbolicPow_pointSetIdeal {N s : ℕ}
    (a : Fin s → Fin (N + 1) → K) (m : ℕ) :
    ((pointSetIdeal a).minimalSymbolicPow m).IsHomogeneous
      (TauCeti.mvPolynomialIntegerGrade K (N + 1)) := by
  classical
  have hhom := isHomogeneous_minimalSymbolicPow_pointSetIdeal a m
  have hgen : (pointSetIdeal a).minimalSymbolicPow m =
      Ideal.span {f ∈ (pointSetIdeal a).minimalSymbolicPow m | ∃ d : ℕ, f.IsHomogeneous d} := by
    refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr fun _ hf ↦ hf.1)
    rw [← MvPolynomial.sum_homogeneousComponent f]
    exact Ideal.sum_mem _ fun d _ ↦ Ideal.subset_span
      ⟨MvPolynomial.homogeneousComponent_mem_of_mem hhom hf d, d,
        MvPolynomial.homogeneousComponent_isHomogeneous d f⟩
  rw [hgen]
  refine Ideal.homogeneous_span _ _ fun _ ⟨_, d, hd⟩ ↦ ⟨(d : ℤ), ?_⟩
  rw [TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]; exact hd

/-- Whenever `1 ≤ N`, every minimal-prime symbolic power of `pointSetIdeal a` is nonzero. -/
theorem minimalSymbolicPow_pointSetIdeal_ne_bot {N s : ℕ} (hN : 1 ≤ N)
    (a : Fin s → Fin (N + 1) → K) (m : ℕ) : (pointSetIdeal a).minimalSymbolicPow m ≠ ⊥ := by
  have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact MvPolynomial.minimalSymbolicPow_projPointsIdeal_ne_bot (pointSetOfTuple a) m

end CoordinateTuple

/-! ### 2. General and Very General Points in `ℙ^N_K` -/

section GeneralPoints

/-- A predicate `P` on `s`-tuples of homogeneous coordinate vectors in `ℙ^N_K` **holds for general
points** if there exists a nonzero parameter polynomial `F ∈ K[Z_{i, j}]` whose nonvanishing locus
implies `P`. -/
def HoldsForGeneralPoints (K : Type u) [Field K] (N s : ℕ)
    (P : (Fin s → Fin (N + 1) → K) → Prop) : Prop :=
  ∃ F : MvPolynomial (Fin s × Fin (N + 1)) K, F ≠ 0 ∧
    ∀ a : Fin s → Fin (N + 1) → K, MvPolynomial.eval (Function.uncurry a) F ≠ 0 → P a

/-- Definitional expansion of `Projectivization.HoldsForGeneralPoints`. -/
theorem holdsForGeneralPoints_def (K : Type u) [Field K] (N s : ℕ)
    (P : (Fin s → Fin (N + 1) → K) → Prop) :
    HoldsForGeneralPoints K N s P =
      ∃ F : MvPolynomial (Fin s × Fin (N + 1)) K, F ≠ 0 ∧
        ∀ a : Fin s → Fin (N + 1) → K,
          MvPolynomial.eval (Function.uncurry a) F ≠ 0 → P a := by rfl

/-- A predicate `P` on `s`-tuples of homogeneous coordinate vectors in `ℙ^N_K` **holds for very
general points** if there exists a countable sequence of nonzero parameter polynomials
`F : ℕ → K[Z_{i, j}]` whose common nonvanishing locus implies `P`. -/
def HoldsForVeryGeneralPoints (K : Type u) [Field K] (N s : ℕ)
    (P : (Fin s → Fin (N + 1) → K) → Prop) : Prop :=
  ∃ F : ℕ → MvPolynomial (Fin s × Fin (N + 1)) K, (∀ k : ℕ, F k ≠ 0) ∧
    ∀ a : Fin s → Fin (N + 1) → K,
      (∀ k : ℕ, MvPolynomial.eval (Function.uncurry a) (F k) ≠ 0) → P a

/-- Definitional expansion of `Projectivization.HoldsForVeryGeneralPoints`. -/
theorem holdsForVeryGeneralPoints_def (K : Type u) [Field K] (N s : ℕ)
    (P : (Fin s → Fin (N + 1) → K) → Prop) :
    HoldsForVeryGeneralPoints K N s P =
      ∃ F : ℕ → MvPolynomial (Fin s × Fin (N + 1)) K, (∀ k : ℕ, F k ≠ 0) ∧
        ∀ a : Fin s → Fin (N + 1) → K,
          (∀ k : ℕ, MvPolynomial.eval (Function.uncurry a) (F k) ≠ 0) → P a := by rfl

section GeneralPointsProps

variable {K : Type u} [Field K]

/-- Characterization of `Projectivization.HoldsForGeneralPoints`. -/
theorem holdsForGeneralPoints_iff {N s : ℕ} {P : (Fin s → Fin (N + 1) → K) → Prop} :
    HoldsForGeneralPoints K N s P ↔
      ∃ F : MvPolynomial (Fin s × Fin (N + 1)) K, F ≠ 0 ∧
        ∀ a : Fin s → Fin (N + 1) → K, MvPolynomial.eval (Function.uncurry a) F ≠ 0 → P a := Iff.rfl

/-- Characterization of `Projectivization.HoldsForVeryGeneralPoints`. -/
theorem holdsForVeryGeneralPoints_iff {N s : ℕ} {P : (Fin s → Fin (N + 1) → K) → Prop} :
    HoldsForVeryGeneralPoints K N s P ↔
      ∃ F : ℕ → MvPolynomial (Fin s × Fin (N + 1)) K, (∀ k : ℕ, F k ≠ 0) ∧
        ∀ a : Fin s → Fin (N + 1) → K,
          (∀ k : ℕ, MvPolynomial.eval (Function.uncurry a) (F k) ≠ 0) → P a := Iff.rfl

/-- Any property holding for general points also holds for very general points. -/
theorem HoldsForGeneralPoints.toVeryGeneral {N s : ℕ} {P : (Fin s → Fin (N + 1) → K) → Prop}
    (h : HoldsForGeneralPoints K N s P) : HoldsForVeryGeneralPoints K N s P :=
  let ⟨F, hF0, hFP⟩ := h; ⟨fun _ ↦ F, fun _ ↦ hF0, fun a ha ↦ hFP a (ha 0)⟩

/-- General-point validity is upward closed under pointwise implication. -/
theorem HoldsForGeneralPoints.mono {N s : ℕ} {P Q : (Fin s → Fin (N + 1) → K) → Prop}
    (hP : HoldsForGeneralPoints K N s P) (hPQ : ∀ a, P a → Q a) :
    HoldsForGeneralPoints K N s Q :=
  let ⟨F, hF0, hFP⟩ := hP; ⟨F, hF0, fun a ha ↦ hPQ a (hFP a ha)⟩

/-- Very-general-point validity is upward closed under pointwise implication. -/
theorem HoldsForVeryGeneralPoints.mono {N s : ℕ} {P Q : (Fin s → Fin (N + 1) → K) → Prop}
    (hP : HoldsForVeryGeneralPoints K N s P) (hPQ : ∀ a, P a → Q a) :
    HoldsForVeryGeneralPoints K N s Q :=
  let ⟨F, hF0, hFP⟩ := hP; ⟨F, hF0, fun a ha ↦ hPQ a (hFP a ha)⟩

/-- General-point validity is closed under finite conjunction. -/
theorem HoldsForGeneralPoints.and {N s : ℕ} {P Q : (Fin s → Fin (N + 1) → K) → Prop}
    (hP : HoldsForGeneralPoints K N s P) (hQ : HoldsForGeneralPoints K N s Q) :
    HoldsForGeneralPoints K N s (fun a ↦ P a ∧ Q a) := by
  obtain ⟨F₁, hF₁, hP₁⟩ := hP; obtain ⟨F₂, hF₂, hQ₂⟩ := hQ
  refine ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  exact ⟨hP₁ a (left_ne_zero_of_mul ha), hQ₂ a (right_ne_zero_of_mul ha)⟩

/-- Very-general-point validity is closed under finite conjunction. -/
theorem HoldsForVeryGeneralPoints.and {N s : ℕ} {P Q : (Fin s → Fin (N + 1) → K) → Prop}
    (hP : HoldsForVeryGeneralPoints K N s P) (hQ : HoldsForVeryGeneralPoints K N s Q) :
    HoldsForVeryGeneralPoints K N s (fun a ↦ P a ∧ Q a) := by
  obtain ⟨F₁, hF₁, hP₁⟩ := hP; obtain ⟨F₂, hF₂, hQ₂⟩ := hQ
  refine ⟨fun k ↦ F₁ k * F₂ k, fun k ↦ mul_ne_zero (hF₁ k) (hF₂ k), fun a ha ↦ ⟨hP₁ a fun k ↦ ?_,
    hQ₂ a fun k ↦ ?_⟩⟩
  · exact left_ne_zero_of_mul (by simpa [map_mul] using ha k)
  · exact right_ne_zero_of_mul (by simpa [map_mul] using ha k)

/-- Very-general-point validity is closed under countable intersection. -/
theorem HoldsForVeryGeneralPoints.iInf {N s : ℕ} {P : ℕ → (Fin s → Fin (N + 1) → K) → Prop}
    (hP : ∀ n : ℕ, HoldsForVeryGeneralPoints K N s (P n)) :
    HoldsForVeryGeneralPoints K N s (fun a ↦ ∀ n : ℕ, P n a) := by
  choose F hF0 hFP using hP
  refine ⟨fun k ↦ F (Nat.unpair k).1 (Nat.unpair k).2,
    fun k ↦ hF0 (Nat.unpair k).1 (Nat.unpair k).2, fun a ha n ↦
    hFP n a fun j ↦ by simpa [Nat.unpair_pair] using ha (Nat.pair n j)⟩

private lemma exists_eval_ne_zero_fin [Infinite K] :
    ∀ (n : ℕ) (G : MvPolynomial (Fin n) K), G ≠ 0 → ∃ x : Fin n → K, MvPolynomial.eval x G ≠ 0
  | 0, G, hG => by
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) G
    exact ⟨Fin.elim0, by simpa using fun hc ↦ hG (by simp [hc])⟩
  | n + 1, G, hG => by
    classical
    let p : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n G
    have hp0 : p ≠ 0 := fun h0 ↦ hG ((MvPolynomial.finSuccEquiv K n).injective (by simp [p, h0]))
    obtain ⟨y, hy⟩ :=
      exists_eval_ne_zero_fin n p.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    let q : Polynomial K := p.map (MvPolynomial.eval y)
    have hq0 : q ≠ 0 := fun h0 ↦ hy <| by
      have hc := congrArg (fun r : Polynomial K ↦ r.coeff p.natDegree) h0
      simpa [q] using hc
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff (Finset.finite_toSet q.roots.toFinset)).nonempty
    refine ⟨Fin.cons t y, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact fun hev ↦ ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr hev))

private lemma exists_forall_eval_ne_zero_fin [Uncountable K] :
    ∀ (n : ℕ) (G : ℕ → MvPolynomial (Fin n) K),
      (∀ k : ℕ, G k ≠ 0) → ∃ x : Fin n → K, ∀ k : ℕ, MvPolynomial.eval x (G k) ≠ 0
  | 0, G, hG => ⟨Fin.elim0, fun k ↦ by
      obtain ⟨c, hc⟩ := MvPolynomial.C_surjective (Fin 0) (G k)
      rw [← hc, MvPolynomial.eval_C]
      exact fun h0 ↦ hG k (by rw [← hc, h0, map_zero])⟩
  | n + 1, G, hG => by
    classical
    let p : ℕ → Polynomial (MvPolynomial (Fin n) K) := fun k ↦ MvPolynomial.finSuccEquiv K n (G k)
    have hp0 : ∀ k, p k ≠ 0 := fun k h0 ↦
      hG k ((MvPolynomial.finSuccEquiv K n).injective (by simp [p, h0]))
    obtain ⟨y, hy⟩ := exists_forall_eval_ne_zero_fin n (fun k ↦ (p k).leadingCoeff)
      (fun k ↦ Polynomial.leadingCoeff_ne_zero.mpr (hp0 k))
    let q : ℕ → Polynomial K := fun k ↦ (p k).map (MvPolynomial.eval y)
    have hq0 : ∀ k, q k ≠ 0 := fun k h0 ↦ hy k <| by
      have hc := congrArg (fun r : Polynomial K ↦ r.coeff (p k).natDegree) h0
      simpa [q] using hc
    have hbad : (⋃ k : ℕ, ((q k).roots.toFinset : Set K)).Countable :=
      Set.countable_iUnion fun k ↦ (Finset.finite_toSet _).countable
    have hne : (Set.univ \ ⋃ k : ℕ, ((q k).roots.toFinset : Set K)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact Set.not_countable_univ (hbad.mono hempty)
    obtain ⟨t, _, ht⟩ := hne
    refine ⟨Fin.cons t y, fun k ↦ ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact fun hev ↦ ht (Set.mem_iUnion.mpr ⟨k,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hq0 k)).mpr hev)⟩)

/-- Over an infinite field `K`, every property holding for general points in `ℙ^N_K` is realized by
at least one coordinate tuple. -/
theorem HoldsForGeneralPoints.exists [Infinite K] {N s : ℕ}
    {P : (Fin s → Fin (N + 1) → K) → Prop} (h : HoldsForGeneralPoints K N s P) :
    ∃ a : Fin s → Fin (N + 1) → K, P a := by
  obtain ⟨F, hF0, hFP⟩ := h
  let e : Fin s × Fin (N + 1) ≃ Fin (s * (N + 1)) := finProdFinEquiv
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_fin (s * (N + 1)) (MvPolynomial.rename e F)
    (fun h0 ↦ hF0 (MvPolynomial.rename_injective e e.injective (by simpa using h0)))
  exact ⟨fun i j ↦ x (e (i, j)), hFP _ (by rwa [MvPolynomial.eval_rename] at hx)⟩

/-- Over an uncountable field `K`, every property holding for very general points in `ℙ^N_K` is
realized by at least one coordinate tuple. -/
theorem HoldsForVeryGeneralPoints.exists [Uncountable K] {N s : ℕ}
    {P : (Fin s → Fin (N + 1) → K) → Prop} (h : HoldsForVeryGeneralPoints K N s P) :
    ∃ a : Fin s → Fin (N + 1) → K, P a := by
  obtain ⟨F, hF0, hFP⟩ := h
  let e : Fin s × Fin (N + 1) ≃ Fin (s * (N + 1)) := finProdFinEquiv
  obtain ⟨x, hx⟩ := exists_forall_eval_ne_zero_fin (s * (N + 1))
    (fun k ↦ MvPolynomial.rename e (F k))
    (fun k h0 ↦ hF0 k (MvPolynomial.rename_injective e e.injective (by simpa using h0)))
  exact ⟨fun i j ↦ x (e (i, j)),
    hFP _ fun k ↦ by have hk := hx k; rwa [MvPolynomial.eval_rename] at hk⟩

/-- Whenever `1 ≤ N`, general `s`-tuples in `ℙ^N_K` are nonzero coordinate tuples defining `s`
pairwise distinct projective points. -/
theorem holdsForGeneralPoints_isNonzeroCoordTuple_and_distinct (N s : ℕ) (hN : 1 ≤ N) :
    HoldsForGeneralPoints K N s
      (fun a ↦ IsNonzeroCoordTuple a ∧ (pointSetOfTuple a).card = s) := by
  classical
  let j0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  let j1 : Fin (N + 1) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  let pairs : Finset (Fin s × Fin s) := Finset.univ.filter fun p ↦ p.1 < p.2
  let detPoly : Fin s × Fin s → MvPolynomial (Fin s × Fin (N + 1)) K := fun p ↦
    MvPolynomial.X (p.1, j0) * MvPolynomial.X (p.2, j1) -
      MvPolynomial.X (p.2, j0) * MvPolynomial.X (p.1, j1)
  have hdet_ne : ∀ p ∈ pairs, detPoly p ≠ 0 := fun p hp h0 ↦ by
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    let v : Fin s × Fin (N + 1) → K := fun q ↦ if q = (p.1, j0) ∨ q = (p.2, j1) then 1 else 0
    have hev := congrArg (MvPolynomial.eval v) h0
    simp [detPoly, v, hne.symm, hj01] at hev
  let F : MvPolynomial (Fin s × Fin (N + 1)) K :=
    (∏ i : Fin s, MvPolynomial.X (i, j0)) * ∏ p ∈ pairs, detPoly p
  refine ⟨F, mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr hdet_ne), fun a ha ↦ ?_⟩
  simp only [F, map_mul, map_prod, MvPolynomial.eval_X] at ha
  have ha_nz : IsNonzeroCoordTuple a := fun i h0 ↦
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) i (Finset.mem_univ i) (congrFun h0 j0)
  refine ⟨ha_nz, card_pointSetOfTuple_eq_of_not_collinear ha_nz fun i k hik c hc ↦ ?_⟩
  have hdet_prod := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)
  have hpair_ne : a i j0 * a k j1 - a k j0 * a i j1 ≠ 0 := by
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · simpa [detPoly] using hdet_prod (i, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · have hp := hdet_prod (k, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      simp only [detPoly, map_sub, map_mul, MvPolynomial.eval_X, Function.uncurry_apply_pair] at hp
      exact fun h0 ↦ hp (by linear_combination -h0)
  have h0 := congrFun hc j0
  have h1 := congrFun hc j1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  exact hpair_ne (by linear_combination -a k j1 * h0 + a k j0 * h1)

end GeneralPointsProps

end GeneralPoints

/-! ### 3. Fat-Point Initial Degree Bound and Zariski Openness -/

section FatPointInitialDegree

/-- The finite set of multi-indices `α : Fin N →₀ ℕ` of total degree equal to `d`. -/
noncomputable def finsuppDegEqFinset (N d : ℕ) : Finset (Fin N →₀ ℕ) :=
  (Finset.univ : Finset (Fin N)).finsuppAntidiag d

/-- Definitional expansion of `Projectivization.finsuppDegEqFinset`. -/
theorem finsuppDegEqFinset_def (N d : ℕ) :
    finsuppDegEqFinset N d = (Finset.univ : Finset (Fin N)).finsuppAntidiag d := by rfl

/-- Characterization of membership in `Projectivization.finsuppDegEqFinset`. -/
@[simp]
theorem mem_finsuppDegEqFinset {N d : ℕ} {α : Fin N →₀ ℕ} :
    α ∈ finsuppDegEqFinset N d ↔ α.degree = d := by
  simp [finsuppDegEqFinset_def, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

/-- The finite set of multi-indices `α : Fin N →₀ ℕ` of total degree strictly less than `m`. -/
noncomputable def finsuppDegLtFinset (N m : ℕ) : Finset (Fin N →₀ ℕ) :=
  (Finset.range m).biUnion fun r ↦ finsuppDegEqFinset N r

/-- Definitional expansion of `Projectivization.finsuppDegLtFinset`. -/
theorem finsuppDegLtFinset_def (N m : ℕ) :
    finsuppDegLtFinset N m = (Finset.range m).biUnion fun r ↦ finsuppDegEqFinset N r := by rfl

/-- Characterization of membership in `Projectivization.finsuppDegLtFinset`. -/
@[simp]
theorem mem_finsuppDegLtFinset {N m : ℕ} {α : Fin N →₀ ℕ} :
    α ∈ finsuppDegLtFinset N m ↔ α.degree < m := by
  simp only [finsuppDegLtFinset_def, Finset.mem_biUnion, Finset.mem_range, mem_finsuppDegEqFinset]
  exact ⟨fun ⟨_, hr, hdeg⟩ ↦ hdeg.symm ▸ hr, fun h ↦ ⟨α.degree, h, rfl⟩⟩

/-- Cardinality of `Projectivization.finsuppDegLtFinset N m`: `0` when `m = 0`, and
`(N + m - 1).choose N` otherwise. -/
theorem card_finsuppDegLtFinset (N m : ℕ) :
    (finsuppDegLtFinset N m).card = if m = 0 then 0 else (N + m - 1).choose N := by
  cases m with
  | zero => simp [finsuppDegLtFinset_def]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_succ_sub_one, finsuppDegLtFinset_def]
    rw [Finset.card_biUnion]
    · simp only [finsuppDegEqFinset_def, Finset.card_finsuppAntidiag_nat_eq_multichoose,
        Finset.card_univ, Fintype.card_fin]
      rw [Nat.sum_range_multichoose, add_comm]
    · exact fun r _ r' _ hne ↦ Finset.disjoint_left.mpr fun α hr hr' ↦
        hne ((mem_finsuppDegEqFinset.mp hr).symm.trans (mem_finsuppDegEqFinset.mp hr'))

private lemma degree_single_add_erase {N : ℕ} (j₀ : Fin (N + 1)) (γ : Fin (N + 1) →₀ ℕ) :
    γ j₀ + (γ.erase j₀).degree = γ.degree := by
  have h := congrArg Finsupp.degree (Finsupp.single_add_erase j₀ γ)
  rwa [map_add, Finsupp.degree_single] at h

section AffineCoordShift

variable {K : Type u} [Field K]

/-- Affine coordinate-shift `K`-algebra endomorphism on `MvPolynomial (Fin (N + 1)) K` sending
`X j₀ ↦ X j₀` and `X j ↦ X j + v j * X j₀` (`j ≠ j₀`), which translates the affine chart
`X j₀ = 1` centered at `v` (with `v j₀ = 1`) to the coordinate origin `(1, 0, ..., 0)`. -/
noncomputable def affineCoordShift {N : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K) :
    MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin (N + 1)) K :=
  MvPolynomial.aeval fun j ↦
    if j = j₀ then MvPolynomial.X j₀
    else MvPolynomial.X j + MvPolynomial.C (v j) * MvPolynomial.X j₀

/-- Definitional expansion of `Projectivization.affineCoordShift`. -/
theorem affineCoordShift_def {N : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K) :
    affineCoordShift j₀ v = MvPolynomial.aeval fun j ↦
      if j = j₀ then MvPolynomial.X j₀
      else MvPolynomial.X j + MvPolynomial.C (v j) * MvPolynomial.X j₀ := by rfl

/-- Action of `Projectivization.affineCoordShift` on coordinate indeterminates. -/
@[simp]
theorem affineCoordShift_X {N : ℕ} (j₀ j : Fin (N + 1)) (v : Fin (N + 1) → K) :
    affineCoordShift j₀ v (MvPolynomial.X j) =
      if j = j₀ then MvPolynomial.X j₀
      else MvPolynomial.X j + MvPolynomial.C (v j) * MvPolynomial.X j₀ := by
  rw [affineCoordShift_def, MvPolynomial.aeval_X]

/-- Inverse affine coordinate-shift `K`-algebra endomorphism on `MvPolynomial (Fin (N + 1)) K`
sending `X j₀ ↦ X j₀` and `X j ↦ X j - v j * X j₀` (`j ≠ j₀`). -/
noncomputable def affineCoordShiftInv {N : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K) :
    MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin (N + 1)) K :=
  MvPolynomial.aeval fun j ↦
    if j = j₀ then MvPolynomial.X j₀
    else MvPolynomial.X j - MvPolynomial.C (v j) * MvPolynomial.X j₀

/-- Definitional expansion of `Projectivization.affineCoordShiftInv`. -/
theorem affineCoordShiftInv_def {N : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K) :
    affineCoordShiftInv j₀ v = MvPolynomial.aeval fun j ↦
      if j = j₀ then MvPolynomial.X j₀
      else MvPolynomial.X j - MvPolynomial.C (v j) * MvPolynomial.X j₀ := by rfl

/-- Action of `Projectivization.affineCoordShiftInv` on coordinate indeterminates. -/
@[simp]
theorem affineCoordShiftInv_X {N : ℕ} (j₀ j : Fin (N + 1)) (v : Fin (N + 1) → K) :
    affineCoordShiftInv j₀ v (MvPolynomial.X j) =
      if j = j₀ then MvPolynomial.X j₀
      else MvPolynomial.X j - MvPolynomial.C (v j) * MvPolynomial.X j₀ := by
  rw [affineCoordShiftInv_def, MvPolynomial.aeval_X]

/-- `affineCoordShiftInv j₀ v` is a left inverse of `affineCoordShift j₀ v`. -/
theorem affineCoordShiftInv_comp_fwd {N : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K)
    (p : MvPolynomial (Fin (N + 1)) K) :
    affineCoordShiftInv j₀ v (affineCoordShift j₀ v p) = p := by
  rw [← AlgHom.comp_apply]
  have hid : (affineCoordShiftInv j₀ v).comp (affineCoordShift j₀ v) = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, affineCoordShift_X, AlgHom.id_apply]
      split_ifs with hjj <;> simp [hjj]
  rw [hid, AlgHom.id_apply]

/-- `affineCoordShift j₀ v` is a left inverse of `affineCoordShiftInv j₀ v`. -/
theorem affineCoordShift_comp_inv {N : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K)
    (p : MvPolynomial (Fin (N + 1)) K) :
    affineCoordShift j₀ v (affineCoordShiftInv j₀ v p) = p := by
  rw [← AlgHom.comp_apply]
  have hid : (affineCoordShift j₀ v).comp (affineCoordShiftInv j₀ v) = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, affineCoordShiftInv_X, AlgHom.id_apply]
      split_ifs with hjj <;> simp [hjj]
  rw [hid, AlgHom.id_apply]

/-- `affineCoordShift j₀ v` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_affineCoordShift {N d : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K)
    {f : MvPolynomial (Fin (N + 1)) K} (hf : f.IsHomogeneous d) :
    (affineCoordShift j₀ v f).IsHomogeneous d := by
  rw [affineCoordShift_def, ← one_mul d]
  refine hf.aeval _ fun j ↦ ?_
  split_ifs
  · exact MvPolynomial.isHomogeneous_X K j₀
  · exact (MvPolynomial.isHomogeneous_X K j).add (MvPolynomial.isHomogeneous_C_mul_X (v j) j₀)

/-- `affineCoordShiftInv j₀ v` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_affineCoordShiftInv {N d : ℕ} (j₀ : Fin (N + 1)) (v : Fin (N + 1) → K)
    {f : MvPolynomial (Fin (N + 1)) K} (hf : f.IsHomogeneous d) :
    (affineCoordShiftInv j₀ v f).IsHomogeneous d := by
  rw [affineCoordShiftInv_def, ← one_mul d]
  refine hf.aeval _ fun j ↦ ?_
  split_ifs
  · exact MvPolynomial.isHomogeneous_X K j₀
  · exact (MvPolynomial.isHomogeneous_X K j).sub (MvPolynomial.isHomogeneous_C_mul_X (v j) j₀)

/-- A degree-`d` homogeneous polynomial `f` lies in `I([v])^m` whenever every low-degree affine
coefficient (`α.degree < m`) of `affineCoordShift j₀ ((v j₀)⁻¹ • v) f` vanishes. -/
theorem mem_projPointIdeal_pow_of_affineCoordShift_coeff_zero {N m d : ℕ}
    {v : Fin (N + 1) → K} {j₀ : Fin (N + 1)} (hj₀ : v j₀ ≠ 0)
    {f : MvPolynomial (Fin (N + 1)) K} (hf : f.IsHomogeneous d)
    (hcoeff : ∀ α : Fin N →₀ ℕ, α.degree < m →
      (affineCoordShift j₀ ((v j₀)⁻¹ • v) f).coeff
        (α.mapDomain j₀.succAbove + Finsupp.single j₀ (d - α.degree)) = 0) :
    f ∈ (MvPolynomial.projPointIdeal (pointOfTuple v (fun h ↦ hj₀ (congrFun h j₀)))).toIdeal ^ m :=
  by
  classical
  let hv : v ≠ 0 := fun h ↦ hj₀ (congrFun h j₀)
  let w : Fin (N + 1) → K := (v j₀)⁻¹ • v
  have hw₀ : w j₀ = 1 := by simp [w, inv_mul_cancel₀ hj₀]
  have hw_ne : w ≠ 0 := fun h ↦ one_ne_zero (hw₀ ▸ congrFun h j₀)
  have hmk : Projectivization.mk K w hw_ne = pointOfTuple v hv := by
    rw [pointOfTuple_def, Projectivization.mk_eq_mk_iff']; exact ⟨(v j₀)⁻¹, rfl⟩
  rw [MvPolynomial.mem_projPointIdeal_pow_iff_of_isHomogeneous hf m,
    MvPolynomial.orderAt_rep_eq_of_mk_eq hw_ne hmk hf]
  let g : MvPolynomial (Fin (N + 1)) K := affineCoordShift j₀ w f
  have hg_hom : g.IsHomogeneous d := isHomogeneous_affineCoordShift j₀ w hf
  have hord_eq : g.orderAt (Pi.single j₀ 1) ≤ f.orderAt w := by
    have h1 := MvPolynomial.orderAt_le_orderAt_aeval
      (fun j : Fin (N + 1) ↦ if j = j₀ then MvPolynomial.X j₀
        else MvPolynomial.X j - MvPolynomial.C (w j) * MvPolynomial.X j₀) w g
    have hev : (fun j : Fin (N + 1) ↦ MvPolynomial.eval w (if j = j₀ then MvPolynomial.X j₀
        else MvPolynomial.X j - MvPolynomial.C (w j) * MvPolynomial.X j₀)) = Pi.single j₀ 1 := by
      ext j; split_ifs with hjj
      · subst hjj; simp [hw₀]
      · simp [hjj, hw₀]
    have hcomp : MvPolynomial.aeval (fun j : Fin (N + 1) ↦ if j = j₀ then MvPolynomial.X j₀
        else MvPolynomial.X j - MvPolynomial.C (w j) * MvPolynomial.X j₀) g = f :=
      affineCoordShiftInv_comp_fwd j₀ w f
    rwa [hev, hcomp] at h1
  refine le_trans ?_ hord_eq
  rw [MvPolynomial.le_orderAt_iff]
  intro β hβ
  have hβ_lt : β.degree < m := by exact_mod_cast hβ
  rw [g.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hγ_deg : γ.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hg_hom (MvPolynomial.mem_support_iff.mp hγ)
  have hγ_er_ge : m ≤ (γ.erase j₀).degree := by
    by_contra! hlt
    let α : Fin N →₀ ℕ := Finsupp.onFinset Finset.univ (fun r ↦ γ (j₀.succAbove r))
      (fun _ _ ↦ Finset.mem_univ _)
    have hα_map : α.mapDomain j₀.succAbove = γ.erase j₀ := by
      ext j
      by_cases hjj : j = j₀
      · subst hjj
        rw [Finsupp.erase_same]
        refine Finsupp.mapDomain_of_notMem_range α j ?_
        rintro ⟨r, hr⟩; exact Fin.succAbove_ne j r hr
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjj
        rw [Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := j₀)),
          Finsupp.erase_ne hjj]
        simp [α]
    have hα_deg : α.degree = (γ.erase j₀).degree := by rw [← hα_map, Finsupp.degree_mapDomain]
    have hsum := degree_single_add_erase j₀ γ
    have hγ_eq : γ = α.mapDomain j₀.succAbove + Finsupp.single j₀ (d - α.degree) := by
      rw [hα_map, show d - α.degree = γ j₀ by omega, add_comm (γ.erase j₀),
        Finsupp.single_add_erase]
    exact MvPolynomial.mem_support_iff.mp hγ (hγ_eq.symm ▸ hcoeff α (hα_deg.symm ▸ hlt))
  have htay_mon : MvPolynomial.taylor (Pi.single j₀ 1) (MvPolynomial.monomial γ (g.coeff γ)) =
      MvPolynomial.monomial (γ.erase j₀) (g.coeff γ) *
        (MvPolynomial.X j₀ + 1 : MvPolynomial (Fin (N + 1)) K) ^ γ j₀ := by
    have hγ_eq : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
      rw [add_comm (γ.erase j₀), Finsupp.single_add_erase]
    conv_lhs =>
      arg 2
      arg 1
      rw [hγ_eq]
    rw [MvPolynomial.monomial_add_single, map_mul, map_pow, MvPolynomial.taylor_X]
    have her : MvPolynomial.aeval (fun j : Fin (N + 1) ↦ MvPolynomial.X j +
        MvPolynomial.C ((Pi.single j₀ (1 : K)) j))
        (MvPolynomial.monomial (γ.erase j₀) (g.coeff γ)) =
        MvPolynomial.monomial (γ.erase j₀) (g.coeff γ) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjj : j ≠ j₀ := by rintro rfl; simp at hj
      simp [hjj]
    rw [MvPolynomial.taylor_apply, her, Pi.single_eq_same, map_one]
  rw [htay_mon]
  by_contra hne
  obtain ⟨u, hu, z, _, huz⟩ :=
    Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne))
  have hu_eq : u = γ.erase j₀ := by
    rw [MvPolynomial.support_monomial, ite_eq_right (MvPolynomial.mem_support_iff.mp hγ),
      Finset.mem_singleton] at hu
    exact hu
  have hdeg_le : (γ.erase j₀).degree ≤ β.degree := by
    rw [← huz, hu_eq, map_add]; exact Nat.le_add_right _ _
  omega

private lemma finrank_homogeneousSubmodule_fin (N d : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d) = (N + d).choose N := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show N + 1 + d - 1 = N + d by omega, Nat.choose_symm_add]

/-- **Universal fat-point initial-degree upper bound**: for any `s`-tuple `a` of coordinate vectors
in `ℙ^N_K` and any `m, d : ℕ`, if `s * (N + m - 1).choose N < (N + d).choose N`, then the
`m`-th minimal symbolic power of `pointSetIdeal a` contains a nonzero homogeneous polynomial of
degree `d`, so its initial degree is at most `d`. -/
theorem initialDegree_minimalSymbolicPow_le_of_lt_choose {N s m d : ℕ}
    (a : Fin s → Fin (N + 1) → K)
    (hlt : s * (N + m - 1).choose N < (N + d).choose N) :
    ((pointSetIdeal a).minimalSymbolicPow m).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ d := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Ideal.minimalSymbolicPow_zero, Ideal.initialDegree_top]; exact zero_le
  let V := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d
  let Idx := Fin s × finsuppDegLtFinset N m
  let jPick : Fin s → Fin (N + 1) := fun i ↦
    if h : ∃ j : Fin (N + 1), a i j ≠ 0 then h.choose else 0
  have hjPick : ∀ i : Fin s, a i ≠ 0 → a i (jPick i) ≠ 0 := fun i hi ↦ by
    have hex : ∃ j : Fin (N + 1), a i j ≠ 0 := by by_contra! hall; exact hi (funext hall)
    simp only [jPick, hex, ↓reduceDIte]; exact hex.choose_spec
  let φ : V →ₗ[K] (Idx → K) :=
    { toFun := fun f p ↦
        if a p.1 ≠ 0 then
          (affineCoordShift (jPick p.1) ((a p.1 (jPick p.1))⁻¹ • a p.1) f.1).coeff
            (p.2.1.mapDomain (jPick p.1).succAbove + Finsupp.single (jPick p.1) (d - p.2.1.degree))
        else 0
      map_add' := fun f g ↦ funext fun p ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, AddMonoidAlgebra.coeff_add]
        split_ifs <;> simp
      map_smul' := fun c f ↦ funext fun p ↦ by
        simp only [Pi.smul_apply, SetLike.val_smul, map_smul, MvPolynomial.coeff_smul,
          smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hcard_idx : Fintype.card Idx = s * (N + m - 1).choose N := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      card_finsuppDegLtFinset, hm0, ↓reduceIte]
  have hfin_V : Module.finrank K V = (N + d).choose N := finrank_homogeneousSubmodule_fin N d
  have hker_pos : 0 < Module.finrank K (LinearMap.ker φ) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_le : Module.finrank K (LinearMap.range φ) ≤ Fintype.card Idx := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range φ)
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨f, hf_ker, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hf_val_ne : (f.1 : MvPolynomial (Fin (N + 1)) K) ≠ 0 := fun h0 ↦ hf0 (Subtype.ext h0)
  have hf_hom : f.1.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2
  have hf_mem : f.1 ∈ (pointSetIdeal a).minimalSymbolicPow m := by
    rw [pointSetIdeal_def, MvPolynomial.minimalSymbolicPow_projPointsIdeal, Ideal.mem_iInf]
    intro P; rw [Ideal.mem_iInf]; intro hP
    obtain ⟨i, hi, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
    refine mem_projPointIdeal_pow_of_affineCoordShift_coeff_zero (hjPick i hi) hf_hom fun α hα ↦ ?_
    have h0 := congrFun (LinearMap.mem_ker.mp hf_ker) (i, ⟨α, mem_finsuppDegLtFinset.mpr hα⟩)
    simpa [φ, hi] using h0
  exact Ideal.initialDegree_le_of_mem hf_mem
    ((MvPolynomial.mem_homogeneousSubmodule d f.1).mpr hf_hom) hf_val_ne

/-- **Binomial-interval initial-degree upper bound**: if
`(d + N - 1).choose N ≤ s * (N + m - 1).choose N < (d + N).choose N`, then the `m`-th minimal
symbolic power of `pointSetIdeal a` has initial degree at most `d`. -/
theorem initialDegree_minimalSymbolicPow_le_of_binom_interval {N s m d : ℕ}
    (a : Fin s → Fin (N + 1) → K)
    (h : (d + N - 1).choose N ≤ s * (N + m - 1).choose N ∧
      s * (N + m - 1).choose N < (d + N).choose N) :
    ((pointSetIdeal a).minimalSymbolicPow m).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ d :=
  initialDegree_minimalSymbolicPow_le_of_lt_choose a (by rw [add_comm N d]; exact h.2)

/-- The `(i, α, β)` entry of the universal Taylor evaluation matrix in `K[Z_{i, j}]`, equal to
the `α`-th Taylor coefficient of `X^β` at the `i`-th point variable vector `(Z_{i, 0}, ...,
Z_{i, N})`. -/
noncomputable def univTaylorEntry {N s : ℕ} (i : Fin s) (α β : Fin (N + 1) →₀ ℕ) :
    MvPolynomial (Fin s × Fin (N + 1)) K :=
  MvPolynomial.rename (fun j : Fin (N + 1) ↦ (i, j))
    ((MvPolynomial.taylor (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
      (MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial β (1 : K)))).coeff α)

/-- Definitional expansion of `Projectivization.univTaylorEntry`. -/
theorem univTaylorEntry_def {N s : ℕ} (i : Fin s) (α β : Fin (N + 1) →₀ ℕ) :
    univTaylorEntry (K := K) i α β =
      MvPolynomial.rename (fun j : Fin (N + 1) ↦ (i, j))
        ((MvPolynomial.taylor (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
          (MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial β (1 : K)))).coeff α) := by rfl

/-- Evaluating `univTaylorEntry i α β` at a coordinate tuple `a` yields the `α`-th Taylor
coefficient of `X^β` at `a i`. -/
@[simp]
theorem eval_univTaylorEntry {N s : ℕ} (a : Fin s → Fin (N + 1) → K) (i : Fin s)
    (α β : Fin (N + 1) →₀ ℕ) :
    MvPolynomial.eval (Function.uncurry a) (univTaylorEntry (K := K) i α β) =
      (MvPolynomial.taylor (a i) (MvPolynomial.monomial β (1 : K))).coeff α := by
  rw [univTaylorEntry_def, MvPolynomial.eval_rename]
  exact MvPolynomial.eval_coeff_taylor_map_C (MvPolynomial.monomial β (1 : K)) (a i) α

end AffineCoordShift

/-- The universal Taylor evaluation matrix `M_{m, e}(Z)` over `K[Z_{i, j}]`, with rows indexed by
`(i, α)` (`i : Fin s`, `α.degree < m`) and columns indexed by monomials `β` of degree `e`. -/
noncomputable def univTaylorMatrix (K : Type u) [Field K] (N s m e : ℕ) :
    Matrix (Fin s × finsuppDegLtFinset (N + 1) m) (finsuppDegEqFinset (N + 1) e)
      (MvPolynomial (Fin s × Fin (N + 1)) K) :=
  Matrix.of fun row col ↦ univTaylorEntry row.1 row.2.1 col.1

/-- Definitional expansion of `Projectivization.univTaylorMatrix`. -/
theorem univTaylorMatrix_def (K : Type u) [Field K] (N s m e : ℕ) :
    univTaylorMatrix K N s m e =
      Matrix.of fun row col ↦ univTaylorEntry row.1 row.2.1 col.1 := by rfl

/-- Entry formula for `Projectivization.univTaylorMatrix`. -/
@[simp]
theorem univTaylorMatrix_apply (K : Type u) [Field K] {N s m e : ℕ}
    (row : Fin s × finsuppDegLtFinset (N + 1) m) (col : finsuppDegEqFinset (N + 1) e) :
    univTaylorMatrix K N s m e row col = univTaylorEntry row.1 row.2.1 col.1 := by rfl

section UniversalTaylorEval

variable {K : Type u} [Field K]

/-- Multiplying the evaluation of `univTaylorMatrix K N s m e` at `a` by the coefficient vector of
a degree-`e` homogeneous polynomial `f` yields the Taylor coefficients `(taylor (a i) f).coeff α`.
-/
theorem eval_univTaylorMatrix_mulVec {N s m e : ℕ} (a : Fin s → Fin (N + 1) → K)
    (f : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e)
    (row : Fin s × finsuppDegLtFinset (N + 1) m) :
    ((univTaylorMatrix K N s m e).map (MvPolynomial.eval (Function.uncurry a)) *ᵥ
      fun col : finsuppDegEqFinset (N + 1) e ↦ f.1.coeff col.1) row =
      (MvPolynomial.taylor (a row.1) f.1).coeff row.2.1 := by
  classical
  let hf : f.1.IsHomogeneous e := (MvPolynomial.mem_homogeneousSubmodule e f.1).mp f.2
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, univTaylorMatrix_apply,
    eval_univTaylorEntry]
  conv_rhs => rw [f.1.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hsum_eq :
      ∑ col : finsuppDegEqFinset (N + 1) e,
        (MvPolynomial.taylor (a row.1) (MvPolynomial.monomial col.1 (1 : K))).coeff row.2.1 *
          f.1.coeff col.1 =
      ∑ col : finsuppDegEqFinset (N + 1) e,
        (MvPolynomial.taylor (a row.1) (MvPolynomial.monomial col.1 (f.1.coeff col.1))).coeff
          row.2.1 := Finset.sum_congr rfl fun col _ ↦ by
    conv_rhs =>
      rw [← mul_one (f.1.coeff col.1), ← MvPolynomial.C_mul_monomial, map_mul,
        MvPolynomial.taylor_C, MvPolynomial.coeff_C_mul]
    rw [mul_comm]
  rw [hsum_eq, Finset.sum_coe_sort (finsuppDegEqFinset (N + 1) e)
    (fun β ↦ (MvPolynomial.taylor (a row.1) (MvPolynomial.monomial β (f.1.coeff β))).coeff row.2.1)]
  symm
  refine Finset.sum_subset (fun β hβ ↦ mem_finsuppDegEqFinset.mpr ?_) fun β _ hβ ↦ ?_
  · rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hβ)
  · rw [MvPolynomial.notMem_support_iff.mp hβ, map_zero, map_zero, AddMonoidAlgebra.coeff_zero]
    rfl

private lemma mulVec_univTaylorMatrix_eq_zero_iff {N s m e : ℕ} {a : Fin s → Fin (N + 1) → K}
    (ha : IsNonzeroCoordTuple a) (f : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e) :
    ((univTaylorMatrix K N s m e).map (MvPolynomial.eval (Function.uncurry a)) *ᵥ
      fun col : finsuppDegEqFinset (N + 1) e ↦ f.1.coeff col.1) = 0 ↔
      f.1 ∈ (pointSetIdeal a).minimalSymbolicPow m := by
  have hf : f.1.IsHomogeneous e := (MvPolynomial.mem_homogeneousSubmodule e f.1).mp f.2
  rw [pointSetIdeal_def, MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
    (pointSetOfTuple a) hf m]
  refine ⟨fun h0 P hP ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq hi rfl hf,
      MvPolynomial.le_orderAt_iff]
    intro α hα
    have hrow := congrFun h0 (i, ⟨α, mem_finsuppDegLtFinset.mpr (by exact_mod_cast hα)⟩)
    rwa [eval_univTaylorMatrix_mulVec] at hrow
  · ext ⟨i, ⟨α, hα⟩⟩
    rw [eval_univTaylorMatrix_mulVec]
    have hord := hall (pointOfTuple (a i) (ha i)) (mem_pointSetOfTuple_iff.mpr ⟨i, ha i, rfl⟩)
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq (ha i) rfl hf,
      MvPolynomial.le_orderAt_iff] at hord
    exact hord α (by exact_mod_cast mem_finsuppDegLtFinset.mp hα)

private lemma mulVec_injective_univTaylorMatrix_iff {N s m e : ℕ} {a : Fin s → Fin (N + 1) → K}
    (ha : IsNonzeroCoordTuple a) :
    Function.Injective
        ((univTaylorMatrix K N s m e).map (MvPolynomial.eval (Function.uncurry a))).mulVec ↔
      ∀ f : MvPolynomial (Fin (N + 1)) K,
        f ∈ (pointSetIdeal a).minimalSymbolicPow m → f ≠ 0 → ¬ f.IsHomogeneous e := by
  classical
  let M := (univTaylorMatrix K N s m e).map (MvPolynomial.eval (Function.uncurry a))
  refine ⟨fun hinj f hfI hf0 hfhom ↦ ?_, fun hno ↦ ?_⟩
  · have hmul0 : M *ᵥ (fun col : finsuppDegEqFinset (N + 1) e ↦ f.coeff col.1) = 0 :=
      (mulVec_univTaylorMatrix_eq_zero_iff ha ⟨f, hfhom⟩).mpr hfI
    have hvec0 : (fun col : finsuppDegEqFinset (N + 1) e ↦ f.coeff col.1) = 0 :=
      hinj (by simpa [M] using hmul0)
    apply hf0; ext β; rw [AddMonoidAlgebra.coeff_zero]; change f.coeff β = 0
    by_cases hdeg : β.degree = e
    · exact congrFun hvec0 ⟨β, mem_finsuppDegEqFinset.mpr hdeg⟩
    · exact hfhom.coeff_eq_zero hdeg
  · rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let f : MvPolynomial (Fin (N + 1)) K :=
      ∑ col : finsuppDegEqFinset (N + 1) e, MvPolynomial.monomial col.1 (v col)
    have hfhom : f.IsHomogeneous e := MvPolynomial.IsHomogeneous.sum _ _ _ fun col _ ↦
      MvPolynomial.isHomogeneous_monomial (v col) (mem_finsuppDegEqFinset.mp col.2)
    have hfcoeff : ∀ col : finsuppDegEqFinset (N + 1) e, f.coeff col.1 = v col := fun col ↦ by
      simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single col (fun col' _ hne ↦ by
        simp [show col'.1 ≠ col.1 from fun h ↦ hne (Subtype.ext h)])
        (fun h ↦ absurd (Finset.mem_univ col) h)]
      simp
    have hvec : (fun col : finsuppDegEqFinset (N + 1) e ↦ f.coeff col.1) = v := funext hfcoeff
    have hfI : f ∈ (pointSetIdeal a).minimalSymbolicPow m :=
      (mulVec_univTaylorMatrix_eq_zero_iff ha ⟨f, hfhom⟩).mp (hvec ▸ LinearMap.mem_ker.mp hv)
    have hf0 : f = 0 := by by_contra hne; exact hno f hfI hne hfhom
    ext col; rw [← hfcoeff col, hf0, AddMonoidAlgebra.coeff_zero]; rfl

private lemma minimalSymbolicPow_pointSetIdeal_eq_bot_of_N_zero {s m : ℕ}
    {a : Fin s → Fin (0 + 1) → K} (hm : 0 < m) (hne : (pointSetOfTuple a).Nonempty) :
    (pointSetIdeal a).minimalSymbolicPow m = ⊥ := by
  obtain ⟨P, hP⟩ := hne
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have he_hom := MvPolynomial.homogeneousComponent_isHomogeneous e f
  have hord := (MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
    (pointSetOfTuple a) he_hom m).mp (MvPolynomial.homogeneousComponent_mem_of_mem
      (isHomogeneous_minimalSymbolicPow_pointSetIdeal a m) hf e) P hP
  have hev0 : MvPolynomial.eval P.rep (MvPolynomial.homogeneousComponent e f) = 0 :=
    MvPolynomial.orderAt_pos_iff.mp (lt_of_lt_of_le (by exact_mod_cast hm) hord)
  have hconst : MvPolynomial.homogeneousComponent e f =
      MvPolynomial.C ((MvPolynomial.homogeneousComponent e f).coeff (Finsupp.single 0 e)) *
        (MvPolynomial.X 0) ^ e := by
    ext α
    have hα : α = Finsupp.single 0 (α 0) := by ext j; fin_cases j; simp
    rw [hα, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hae : α 0 = e
    · subst hae; simp
    · have hne_s : Finsupp.single (0 : Fin 1) e ≠ Finsupp.single (0 : Fin 1) (α 0) := fun h ↦
        hae (by simpa using DFunLike.congr_fun h.symm (0 : Fin 1))
      rw [ite_eq_right hne_s, mul_zero]; exact he_hom.coeff_eq_zero (by simp [hae])
  rw [hconst, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at hev0
  have hrep0 : P.rep 0 ≠ 0 := fun h0 ↦ P.rep_ne_zero (funext fun j ↦ by fin_cases j; exact h0)
  rw [hconst, (mul_eq_zero.mp hev0).resolve_right (pow_ne_zero e hrep0), map_zero, zero_mul]

/-- **Zariski openness of initial-degree lower bounds**: if there exists a nonzero coordinate tuple
`a₀` whose `m`-th minimal symbolic power `(pointSetIdeal a₀).minimalSymbolicPow m` has initial
degree at least `(d : ℕ∞)`, then the same lower bound holds for general points `a`. -/
theorem holdsForGeneralPoints_le_initialDegree_of_exists (N s m d : ℕ)
    (hex : ∃ a : Fin s → Fin (N + 1) → K,
      IsNonzeroCoordTuple a ∧
        (d : ℕ∞) ≤ ((pointSetIdeal a).minimalSymbolicPow m).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :
    HoldsForGeneralPoints K N s
      (fun a ↦ (d : ℕ∞) ≤ ((pointSetIdeal a).minimalSymbolicPow m).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) := by
  classical
  obtain ⟨a₀, ha₀_nz, ha₀_le⟩ := hex
  have hminor : ∀ e : Fin d,
      ∃ (r : Fin (Fintype.card (finsuppDegEqFinset (N + 1) e.1)) ↪
          Fin s × finsuppDegLtFinset (N + 1) m)
        (c : Fin (Fintype.card (finsuppDegEqFinset (N + 1) e.1)) ↪
          finsuppDegEqFinset (N + 1) e.1),
      MvPolynomial.eval (Function.uncurry a₀)
        (((univTaylorMatrix K N s m e.1).submatrix r c).det) ≠ 0 := fun e ↦ by
    have hinj : Function.Injective
        ((univTaylorMatrix K N s m e.1).map (MvPolynomial.eval (Function.uncurry a₀))).mulVec :=
      (mulVec_injective_univTaylorMatrix_iff ha₀_nz).mpr fun f hfI hf0 hfhom ↦
        hf0 ((Ideal.le_initialDegree_iff _ _).mp ha₀_le e.1 (Nat.cast_lt.mpr e.2) f hfI
          ((MvPolynomial.mem_homogeneousSubmodule e.1 f).mpr hfhom))
    obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
      ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj).ge
    exact ⟨r, c, by simpa only [RingHom.map_det_submatrix] using hdet⟩
  choose r c hdet using hminor
  choose j0 hj0 using fun i : Fin s ↦ (by
    by_contra! hall; exact ha₀_nz i (funext hall) : ∃ j : Fin (N + 1), a₀ i j ≠ 0)
  let F : MvPolynomial (Fin s × Fin (N + 1)) K :=
    (∏ i : Fin s, MvPolynomial.X (i, j0 i)) *
      ∏ e : Fin d, ((univTaylorMatrix K N s m e.1).submatrix (r e) (c e)).det
  have hFa₀ : MvPolynomial.eval (Function.uncurry a₀) F ≠ 0 := by
    simp only [F, map_mul, map_prod, MvPolynomial.eval_X, Function.uncurry_apply_pair]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hj0 i)
      (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hdet e)
  refine ⟨F, fun h0 ↦ hFa₀ (by rw [h0, map_zero]), fun a ha ↦ ?_⟩
  simp only [F, map_mul, map_prod, MvPolynomial.eval_X, Function.uncurry_apply_pair] at ha
  have ha_nz : IsNonzeroCoordTuple a := fun i h0 ↦
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) i (Finset.mem_univ i) (congrFun h0 (j0 i))
  rw [Ideal.le_initialDegree_iff]
  intro e he f hfI hf𝒜
  by_contra hf0
  have he_lt : e < d := Nat.cast_lt.mp he
  have hdet_e :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) ⟨e, he_lt⟩ (Finset.mem_univ _)
  have hrank_eq :
      ((univTaylorMatrix K N s m e).map (MvPolynomial.eval (Function.uncurry a))).rank =
        Fintype.card (finsuppDegEqFinset (N + 1) e) :=
    le_antisymm (Matrix.rank_le_card_width _)
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨r ⟨e, he_lt⟩, c ⟨e, he_lt⟩, by simpa only [RingHom.map_det_submatrix] using hdet_e⟩)
  exact (mulVec_injective_univTaylorMatrix_iff ha_nz).mp
    ((Matrix.rank_eq_card_iff_mulVec_injective _).mp hrank_eq) f hfI hf0
    ((MvPolynomial.mem_homogeneousSubmodule e f).mp hf𝒜)

end UniversalTaylorEval

end FatPointInitialDegree

/-! ### 4. Very General Waldschmidt Constant -/

section VeryGeneralWaldschmidt

/-- The **very general Waldschmidt constant** `\widehat{α}_{N, s}(K)` of `s` points in `ℙ^N_K`,
defined as the supremum of all real lower bounds `c` for
`(pointSetIdeal a).waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)` that
hold for very general `s`-tuples `a`. -/
noncomputable def veryGeneralWaldschmidt (K : Type u) [Field K] (N s : ℕ) : ℝ :=
  sSup {c : ℝ | HoldsForVeryGeneralPoints K N s (fun a ↦ c ≤
    (pointSetIdeal a).waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))}

/-- Definitional expansion of `Projectivization.veryGeneralWaldschmidt`. -/
theorem veryGeneralWaldschmidt_def (K : Type u) [Field K] (N s : ℕ) :
    veryGeneralWaldschmidt K N s =
      sSup {c : ℝ | HoldsForVeryGeneralPoints K N s
        (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))} := by rfl

private lemma zero_mem_veryGeneralWaldschmidtSet (K : Type u) [Field K] (N s : ℕ) :
    (0 : ℝ) ∈ {c : ℝ | HoldsForVeryGeneralPoints K N s
      (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))} :=
  ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ _ ↦ Ideal.waldschmidtConstant_nonneg _ _⟩

/-- The very general Waldschmidt constant is always nonnegative. -/
theorem veryGeneralWaldschmidt_nonneg (K : Type u) [Field K] (N s : ℕ) :
    0 ≤ veryGeneralWaldschmidt K N s := by
  rw [veryGeneralWaldschmidt_def]
  by_cases hbdd : BddAbove {c : ℝ | HoldsForVeryGeneralPoints K N s
      (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))}
  · exact le_csSup hbdd (zero_mem_veryGeneralWaldschmidtSet K N s)
  · rw [Real.sSup_of_not_bddAbove hbdd]

section VeryGeneralWaldschmidtProps

variable {K : Type u} [Field K]

private lemma waldschmidtConstant_pointSetIdeal_le_points {N s : ℕ}
    (a : Fin s → Fin (N + 1) → K) :
    (pointSetIdeal a).waldschmidtConstant
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ (s : ℝ) := by
  have h1 := Ideal.waldschmidtConstant_le_div
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (pointSetIdeal a) one_ne_zero
  simp only [Nat.cast_one, div_one] at h1
  refine h1.trans (Nat.cast_le.mpr ?_)
  rcases eq_or_ne N 0 with rfl | hN0
  · by_cases hempty : pointSetOfTuple a = ∅
    · rw [pointSetIdeal_def, hempty, Finset.coe_empty, MvPolynomial.projPointsIdeal_empty,
        HomogeneousIdeal.toIdeal_top, Ideal.minimalSymbolicPow_top, Ideal.initialDegree_top,
        ENat.toNat_zero]
      exact Nat.zero_le s
    · rw [minimalSymbolicPow_pointSetIdeal_eq_bot_of_N_zero Nat.one_pos
        (Finset.nonempty_iff_ne_empty.mpr hempty), Ideal.initialDegree_bot, ENat.toNat_top]
      exact Nat.zero_le s
  · refine ENat.toNat_le_of_le_natCast (initialDegree_minimalSymbolicPow_le_of_lt_choose a ?_)
    rw [show (N + 1 - 1).choose N = 1 by rw [Nat.add_sub_cancel, Nat.choose_self], mul_one]
    have hchoose_ge : s + 1 ≤ (N + s).choose N := calc
      s + 1 = (s + 1).choose s := (Nat.choose_succ_self_right s).symm
      _ ≤ (N + s).choose s := Nat.choose_le_choose s (by omega)
      _ = (N + s).choose N := by rw [add_comm N s, Nat.choose_symm_add]
    omega

private lemma bddAbove_veryGeneralWaldschmidtSet [Uncountable K] (N s : ℕ) :
    BddAbove {c : ℝ | HoldsForVeryGeneralPoints K N s
      (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))} :=
  ⟨(s : ℝ), fun _ hc ↦
    let ⟨a, ha⟩ := hc.exists
    ha.trans (waldschmidtConstant_pointSetIdeal_le_points a)⟩

/-- Over an uncountable field `K`, any lower bound `c` for
`(pointSetIdeal a).waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)`
holding for very general points satisfies `c ≤ veryGeneralWaldschmidt K N s`. -/
theorem le_veryGeneralWaldschmidt_of_holdsForVeryGeneralPoints [Uncountable K]
    {N s : ℕ} {c : ℝ}
    (h : HoldsForVeryGeneralPoints K N s
      (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))) :
    c ≤ veryGeneralWaldschmidt K N s :=
  le_csSup (bddAbove_veryGeneralWaldschmidtSet (K := K) N s) h

/-- Over any field `K`, the supremum `veryGeneralWaldschmidt K N s` is itself attained as a lower
bound for very general points. -/
theorem holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt (N s : ℕ) :
    HoldsForVeryGeneralPoints K N s
      (fun a ↦ veryGeneralWaldschmidt K N s ≤ (pointSetIdeal a).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) := by
  let S : Set ℝ := {c : ℝ | HoldsForVeryGeneralPoints K N s
    (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))}
  have hstep : ∀ n : ℕ, HoldsForVeryGeneralPoints K N s
      (fun a ↦ veryGeneralWaldschmidt K N s - 1 / ((n : ℝ) + 1) ≤
        (pointSetIdeal a).waldschmidtConstant
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) := fun n ↦ by
    have hlt : veryGeneralWaldschmidt K N s - 1 / ((n : ℝ) + 1) < sSup S := by
      rw [veryGeneralWaldschmidt_def]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change sSup S - 1 / ((n : ℝ) + 1) < sSup S
      linarith
    obtain ⟨c, hcS, hltc⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_veryGeneralWaldschmidtSet K N s⟩ hlt
    exact hcS.mono fun _ ha ↦ hltc.le.trans ha
  refine (HoldsForVeryGeneralPoints.iInf hstep).mono fun a hall ↦ ?_
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  linarith [hall n]

/-- Over an uncountable field `K`, `c ≤ veryGeneralWaldschmidt K N s` holds if and only if
`c ≤ (pointSetIdeal a).waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)`
holds for very general points `a`. -/
theorem le_veryGeneralWaldschmidt_iff [Uncountable K] {N s : ℕ} {c : ℝ} :
    c ≤ veryGeneralWaldschmidt K N s ↔
      HoldsForVeryGeneralPoints K N s
        (fun a ↦ c ≤ (pointSetIdeal a).waldschmidtConstant
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :=
  ⟨fun hc ↦ (holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt (K := K) N s).mono
      fun _ ha ↦ hc.trans ha,
    le_veryGeneralWaldschmidt_of_holdsForVeryGeneralPoints⟩

/-- **Specialization principle for the very general Waldschmidt constant**: over an uncountable
field `K`, if there exists a single nonzero coordinate tuple `a₀` with
`c ≤ (pointSetIdeal a₀).waldschmidtConstant (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)`,
then `c ≤ veryGeneralWaldschmidt K N s`. -/
theorem le_veryGeneralWaldschmidt_of_exists [Uncountable K] (N s : ℕ) {c : ℝ}
    (hex : ∃ a : Fin s → Fin (N + 1) → K,
      IsNonzeroCoordTuple a ∧
        c ≤ (pointSetIdeal a).waldschmidtConstant
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :
    c ≤ veryGeneralWaldschmidt K N s := by
  obtain ⟨a₀, ha₀_nz, ha₀_c⟩ := hex
  rcases eq_or_ne N 0 with rfl | hN0
  · have hwc0 : (pointSetIdeal a₀).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin 1) K) ≤ 0 := by
      have h1 := Ideal.waldschmidtConstant_le_div
        (MvPolynomial.homogeneousSubmodule (Fin 1) K) (pointSetIdeal a₀) one_ne_zero
      simp only [Nat.cast_one, div_one] at h1
      refine h1.trans ?_
      by_cases hempty : pointSetOfTuple a₀ = ∅
      · rw [pointSetIdeal_def, hempty, Finset.coe_empty, MvPolynomial.projPointsIdeal_empty,
          HomogeneousIdeal.toIdeal_top, Ideal.minimalSymbolicPow_top, Ideal.initialDegree_top,
          ENat.toNat_zero, Nat.cast_zero]
      · rw [minimalSymbolicPow_pointSetIdeal_eq_bot_of_N_zero Nat.one_pos
          (Finset.nonempty_iff_ne_empty.mpr hempty), Ideal.initialDegree_bot, ENat.toNat_top,
          Nat.cast_zero]
    exact (ha₀_c.trans hwc0).trans (veryGeneralWaldschmidt_nonneg K 0 s)
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  rw [le_veryGeneralWaldschmidt_iff]
  have hstep : ∀ k : ℕ, HoldsForVeryGeneralPoints K N s
      (fun a ↦ (⌈c * ((k + 1 : ℕ) : ℝ)⌉₊ : ℕ∞) ≤
        ((pointSetIdeal a).minimalSymbolicPow (k + 1)).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) := fun k ↦ by
    refine (holdsForGeneralPoints_le_initialDegree_of_exists N s (k + 1)
      ⌈c * ((k + 1 : ℕ) : ℝ)⌉₊ ⟨a₀, ha₀_nz, ?_⟩).toVeryGeneral
    have hm := (Ideal.le_waldschmidtConstant_iff _ _).mp ha₀_c (k + 1) (Nat.succ_ne_zero k)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))] at hm
    have hnat := Nat.ceil_le.mpr hm
    have hne_top := Ideal.initialDegree_homogeneousSubmodule_ne_top
      (isHomogeneous_minimalSymbolicPow_pointSetIdeal a₀ (k + 1))
      (minimalSymbolicPow_pointSetIdeal_ne_bot hN a₀ (k + 1))
    rw [← ENat.natCast_toNat hne_top]
    exact Nat.cast_le.mpr hnat
  refine (HoldsForVeryGeneralPoints.iInf hstep).mono fun a hall ↦ ?_
  rw [Ideal.le_waldschmidtConstant_iff]
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
  have hne_top := Ideal.initialDegree_homogeneousSubmodule_ne_top
    (isHomogeneous_minimalSymbolicPow_pointSetIdeal a (k + 1))
    (minimalSymbolicPow_pointSetIdeal_ne_bot hN a (k + 1))
  have hk := hall k
  rw [← ENat.natCast_toNat hne_top, Nat.cast_le] at hk
  exact Nat.ceil_le.mp hk

/-- **Monotonicity in the number of points**: over an uncountable field `K` with `1 ≤ N`, adding
points cannot decrease the very general Waldschmidt constant:
`veryGeneralWaldschmidt K N s₁ ≤ veryGeneralWaldschmidt K N s₂` for `s₁ ≤ s₂`. -/
theorem veryGeneralWaldschmidt_mono_points [Uncountable K] {N s₁ s₂ : ℕ} (hN : 1 ≤ N)
    (h : s₁ ≤ s₂) : veryGeneralWaldschmidt K N s₁ ≤ veryGeneralWaldschmidt K N s₂ := by
  rw [le_veryGeneralWaldschmidt_iff]
  obtain ⟨F, hF0, hFP⟩ := holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt (K := K) N s₁
  let emb : Fin s₁ × Fin (N + 1) → Fin s₂ × Fin (N + 1) := fun p ↦ (Fin.castLE h p.1, p.2)
  have hemb_inj : Function.Injective emb := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq ↦ by
    simp only [emb, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at hpq
    exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
  refine ⟨fun k ↦ MvPolynomial.rename emb (F k),
    fun k h0 ↦ hF0 k (MvPolynomial.rename_injective emb hemb_inj (by simpa using h0)),
    fun a ha ↦ ?_⟩
  let a₁ : Fin s₁ → Fin (N + 1) → K := fun i ↦ a (Fin.castLE h i)
  refine (hFP a₁ fun k ↦ by have hk := ha k; rwa [MvPolynomial.eval_rename] at hk).trans ?_
  rw [Ideal.le_waldschmidtConstant_iff]
  intro m hm
  have hideal_le : (pointSetIdeal a).minimalSymbolicPow m ≤
      (pointSetIdeal a₁).minimalSymbolicPow m := by
    rw [pointSetIdeal_def, pointSetIdeal_def, MvPolynomial.minimalSymbolicPow_projPointsIdeal,
      MvPolynomial.minimalSymbolicPow_projPointsIdeal]
    exact le_iInf₂ fun P hP ↦ iInf₂_le P <| by
      obtain ⟨i, hi, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
      exact mem_pointSetOfTuple_iff.mpr ⟨Fin.castLE h i, hi, rfl⟩
  have hne_top := Ideal.initialDegree_homogeneousSubmodule_ne_top
    (isHomogeneous_minimalSymbolicPow_pointSetIdeal a m)
    (minimalSymbolicPow_pointSetIdeal_ne_bot hN a m)
  have hinit_le :
      (((pointSetIdeal a₁).minimalSymbolicPow m).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat ≤
      (((pointSetIdeal a).minimalSymbolicPow m).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat :=
    ENat.toNat_le_of_le_natCast <|
      (Ideal.initialDegree_anti (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) hideal_le).trans
        (ENat.natCast_toNat hne_top).ge
  exact (Ideal.waldschmidtConstant_le_div _ (pointSetIdeal a₁) hm).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hinit_le) (Nat.cast_nonneg m))

/-- For a single point in `ℙ^N_K` (`1 ≤ N`) over an uncountable field `K`, the very general
Waldschmidt constant equals `1`. -/
theorem veryGeneralWaldschmidt_one [Uncountable K] {N : ℕ} (hN : 1 ≤ N) :
    veryGeneralWaldschmidt K N 1 = 1 := by
  have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha_nz, ha_le⟩ :=
      ((holdsForGeneralPoints_isNonzeroCoordTuple_and_distinct (K := K) N 1 hN).toVeryGeneral.and
        (holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt (K := K) N 1)).exists
    have hset : pointSetOfTuple a = {pointOfTuple (a 0) (ha_nz.1 0)} := by
      ext P; simp only [mem_pointSetOfTuple_iff, Finset.mem_singleton]
      exact ⟨fun ⟨i, _, hP⟩ ↦ by cases Fin.eq_zero i; exact hP.symm,
        fun hP ↦ ⟨0, ha_nz.1 0, hP.symm⟩⟩
    have hwc : (pointSetIdeal a).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) = 1 := by
      rw [pointSetIdeal_def, hset, Finset.coe_singleton, MvPolynomial.projPointsIdeal_singleton]
      exact MvPolynomial.waldschmidtConstant_projPointIdeal _
    exact hwc ▸ ha_le
  · have hne : (Pi.single (0 : Fin (N + 1)) (1 : K) : Fin (N + 1) → K) ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0; simp at h00
    refine le_veryGeneralWaldschmidt_of_exists N 1
      ⟨fun _ : Fin 1 ↦ Pi.single (0 : Fin (N + 1)) (1 : K), fun _ ↦ hne, ?_⟩
    have hset : pointSetOfTuple (fun _ : Fin 1 ↦ Pi.single (0 : Fin (N + 1)) (1 : K)) =
        {pointOfTuple (Pi.single 0 1) hne} := by
      ext P; simp only [mem_pointSetOfTuple_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, hP⟩ ↦ hP.symm, fun hP ↦ ⟨0, hne, hP.symm⟩⟩
    rw [pointSetIdeal_def, hset, Finset.coe_singleton, MvPolynomial.projPointsIdeal_singleton,
      MvPolynomial.waldschmidtConstant_projPointIdeal]

end VeryGeneralWaldschmidtProps

end VeryGeneralWaldschmidt

end Projectivization
