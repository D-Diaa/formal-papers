/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import PaperLib.Combinatorics.Additive.PartitionRank.Defs

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Schmidt Rank (Strength) of Homogeneous Polynomials and the Kazhdan–Ziegler Bridge

This module develops the theory of **Schmidt rank** (also known as **strength**, introduced by
Schmidt and studied by Ananyan–Hochster and Kazhdan–Ziegler) for homogeneous multivariate
polynomials `P : MvPolynomial σ R`, together with variable restrictions and the Kazhdan–Ziegler
correspondence with Naslund's partition rank (`PaperLib.Function.partitionRank`) on symmetric
tensors. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Schmidt rank**: a polynomial `P` of degree `d` has Schmidt rank one
   (`PaperLib.MvPolynomial.IsSchmidtRankOne`) if it factors as `Q * R'` with `Q` homogeneous of
   degree `e` and `R'` homogeneous of degree `d - e` for some `1 ≤ e < d`. A polynomial has
   Schmidt rank at most `k` (`PaperLib.MvPolynomial.HasSchmidtRankLe`) if it is a finite sum of at
   most `k` Schmidt-rank-one polynomials, and `PaperLib.MvPolynomial.schmidtRank d P` is the
   infimum of all such `k`. For `d ≥ 2`, every homogeneous degree-`d` polynomial admits a finite
   decomposition, yielding subadditivity, monotonicity, and nonzero scalar invariance over a field.
2. **Variable restriction**: `MvPolynomial.restrictVars` preserves homogeneity, Schmidt-rank-one
   factorizations, and Schmidt-rank upper bounds.
3. **Symmetric-tensor correspondence**: over a finite variable set `[Fintype σ]`, the linear maps
   `PaperLib.MvPolynomial.tensorToPoly` (summing `C (T x) * ∏ j, X (x j)`) and
   `PaperLib.MvPolynomial.polyToTensor` (assigning to `x` the factorial-weighted coefficient
   `(∏ u, (tupleDeg x u)!) * P.coeff (tupleDeg x)`) satisfy
   `tensorToPoly (polyToTensor d P) = (d.factorial : R) • P` for homogeneous degree-`d` polynomials
   `P`, commute with variable restriction, and produce symmetric tensors.
4. **Kazhdan–Ziegler partition-rank bridge**: `tensorToPoly` maps partition-rank-one tensors to
   Schmidt-rank-one polynomials, yielding `schmidtRank d (tensorToPoly T) ≤ partitionRank T` and
   (over a field `K` of characteristic `0` or `> d`)
   `schmidtRank d P ≤ partitionRank (polyToTensor d P)`. Conversely, `polyToTensor d (Q * R')`
   decomposes into `d.choose e` bipartition-rank-one summands, yielding
   `partitionRank (polyToTensor d P) ≤ schmidtRank d P * d.choose (d / 2)`.

## Main definitions

* `PaperLib.MvPolynomial.IsSchmidtRankOne`, `PaperLib.MvPolynomial.HasSchmidtRankLe`,
  `PaperLib.MvPolynomial.schmidtRank`: Schmidt-rank-one predicate, bounded-rank predicate, and
  Schmidt rank (strength) of multivariate polynomials.
* `PaperLib.MvPolynomial.tupleDegOn`, `PaperLib.MvPolynomial.tupleDeg`,
  `PaperLib.MvPolynomial.tensorToPolyOn`, `PaperLib.MvPolynomial.tensorToPoly`,
  `PaperLib.MvPolynomial.polyToTensorOn`, `PaperLib.MvPolynomial.polyToTensor`: multi-degree of
  variable tuples and the correspondence between symmetric tensors and homogeneous polynomials.

## Main results

* `PaperLib.MvPolynomial.exists_hasSchmidtRankLe`, `PaperLib.MvPolynomial.schmidtRank_le_iff`,
  `PaperLib.MvPolynomial.hasSchmidtRankLe_schmidtRank`, `PaperLib.MvPolynomial.schmidtRank_add_le`,
  `PaperLib.MvPolynomial.schmidtRank_sum_le`, `PaperLib.MvPolynomial.schmidtRank_smul_eq`:
  existence, attainment, subadditivity, and nonzero scalar invariance of Schmidt rank.
* `PaperLib.MvPolynomial.IsHomogeneous.restrictVars`,
  `PaperLib.MvPolynomial.IsSchmidtRankOne.restrictVars`,
  `PaperLib.MvPolynomial.HasSchmidtRankLe.restrictVars`,
  `PaperLib.MvPolynomial.schmidtRank_restrictVars_le`: preservation and monotonicity under variable
  restriction.
* `PaperLib.MvPolynomial.tensorToPoly_polyToTensor`,
  `PaperLib.MvPolynomial.polyToTensor_restrictVars`: Kazhdan–Ziegler inversion identity and
  compatibility with variable restriction.
* `PaperLib.MvPolynomial.isSchmidtRankOne_tensorToPoly_of_isPartitionRankOne`,
  `PaperLib.MvPolynomial.schmidtRank_tensorToPoly_le_partitionRank`,
  `PaperLib.MvPolynomial.polyToTensor_mul_eq_sum_bipartitions`,
  `PaperLib.MvPolynomial.partitionRank_polyToTensor_le_mul_choose`,
  `PaperLib.MvPolynomial.factorial_ne_zero_of_char_zero_or_gt`,
  `PaperLib.MvPolynomial.schmidtRank_le_partitionRank_polyToTensor`: quantitative Kazhdan–Ziegler
  bounds comparing Schmidt rank and partition rank.

## References

* W. M. Schmidt, *The density of integer points on homogeneous varieties*, Acta Math. **154**
  (1985), 243–296, doi:10.1007/bf02392473.
* T. Ananyan and M. Hochster, *Small subalgebras of polynomial rings and Stillman's Conjecture*,
  J. Amer. Math. Soc. **33** (2020), 291–309, doi:10.1090/jams/932.
* D. Kazhdan and T. Ziegler, *Properties of High Rank Subvarieties of Affine Spaces*, Geom. Funct.
  Anal. **30** (2020), 1063–1096, doi:10.1007/s00039-020-00542-4.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics **128**,
  American Mathematical Society, 2012, doi:10.1090/gsm/128.
* D. Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics **150**, Springer, 1995,
  doi:10.1007/978-1-4612-5350-1.
-/

public section

open MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### 1. Schmidt Rank (Strength) of Homogeneous Polynomials -/

section SchmidtRank

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `P : MvPolynomial σ R` has *Schmidt rank one* (with respect to degree `d`) if it
factors as a product `Q * R'` of homogeneous polynomials of positive degrees `e` and `d - e` with
`1 ≤ e < d`. -/
def IsSchmidtRankOne (d : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∃ (e : ℕ) (Q R' : MvPolynomial σ R),
    1 ≤ e ∧ e < d ∧ Q.IsHomogeneous e ∧ R'.IsHomogeneous (d - e) ∧ P = Q * R'

/-- Definitional unfolding lemma for `IsSchmidtRankOne`. -/
theorem isSchmidtRankOne_def (d : ℕ) (P : MvPolynomial σ R) :
    IsSchmidtRankOne d P =
      ∃ (e : ℕ) (Q R' : MvPolynomial σ R),
        1 ≤ e ∧ e < d ∧ Q.IsHomogeneous e ∧ R'.IsHomogeneous (d - e) ∧ P = Q * R' := by
  rw [IsSchmidtRankOne]

/-- Characterization of `IsSchmidtRankOne` as an equivalence. -/
theorem isSchmidtRankOne_iff {d : ℕ} {P : MvPolynomial σ R} :
    IsSchmidtRankOne d P ↔
      ∃ (e : ℕ) (Q R' : MvPolynomial σ R),
        1 ≤ e ∧ e < d ∧ Q.IsHomogeneous e ∧ R'.IsHomogeneous (d - e) ∧ P = Q * R' := by
  rw [isSchmidtRankOne_def]

/-- Every Schmidt-rank-one polynomial of degree `d` is homogeneous of degree `d`. -/
theorem IsSchmidtRankOne.isHomogeneous {d : ℕ} {P : MvPolynomial σ R}
    (h : IsSchmidtRankOne d P) : P.IsHomogeneous d := by
  rcases isSchmidtRankOne_iff.mp h with ⟨e, Q, R', -, hed, hQ, hR', rfl⟩
  have hsum : e + (d - e) = d := Nat.add_sub_of_le hed.le
  simpa [hsum] using hQ.mul hR'

/-- Scalar multiplication preserves Schmidt-rank-one polynomials. -/
theorem IsSchmidtRankOne.smul {d : ℕ} {P : MvPolynomial σ R}
    (h : IsSchmidtRankOne d P) (c : R) : IsSchmidtRankOne d (c • P) := by
  rcases isSchmidtRankOne_iff.mp h with ⟨e, Q, R', h1e, hed, hQ, hR', rfl⟩
  refine isSchmidtRankOne_iff.mpr ⟨e, C c * Q, R', h1e, hed, hQ.C_mul c, hR', ?_⟩
  rw [smul_eq_C_mul, mul_assoc]

/-- A polynomial `P : MvPolynomial σ R` has *Schmidt rank at most `k`* (in degree `d`) if it is a
finite sum of `m ≤ k` Schmidt-rank-one polynomials of degree `d`. -/
def HasSchmidtRankLe (d : ℕ) (P : MvPolynomial σ R) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → MvPolynomial σ R),
    m ≤ k ∧ (∀ i, IsSchmidtRankOne d (S i)) ∧ P = ∑ i, S i

/-- Definitional unfolding lemma for `HasSchmidtRankLe`. -/
theorem hasSchmidtRankLe_def (d : ℕ) (P : MvPolynomial σ R) (k : ℕ) :
    HasSchmidtRankLe d P k =
      ∃ (m : ℕ) (S : Fin m → MvPolynomial σ R),
        m ≤ k ∧ (∀ i, IsSchmidtRankOne d (S i)) ∧ P = ∑ i, S i := by
  rw [HasSchmidtRankLe]

/-- A polynomial has Schmidt rank at most `0` if and only if it is `0`. -/
@[simp]
theorem hasSchmidtRankLe_zero_iff {d : ℕ} {P : MvPolynomial σ R} :
    HasSchmidtRankLe d P 0 ↔ P = 0 := by
  rw [hasSchmidtRankLe_def]
  constructor
  · rintro ⟨m, S, hm, -, rfl⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  · rintro rfl
    exact ⟨0, Fin.elim0, le_rfl, fun i ↦ i.elim0, by simp⟩

/-- Monotonicity of `HasSchmidtRankLe` in the rank bound. -/
theorem HasSchmidtRankLe.mono {d : ℕ} {P : MvPolynomial σ R} {k₁ k₂ : ℕ}
    (h : HasSchmidtRankLe d P k₁) (hle : k₁ ≤ k₂) : HasSchmidtRankLe d P k₂ := by
  rw [hasSchmidtRankLe_def] at h ⊢
  rcases h with ⟨m, S, hm, hS, hP⟩
  exact ⟨m, S, hm.trans hle, hS, hP⟩

/-- Every polynomial with a finite Schmidt-rank decomposition in degree `d` is homogeneous of
degree `d`. -/
theorem HasSchmidtRankLe.isHomogeneous {d k : ℕ} {P : MvPolynomial σ R}
    (h : HasSchmidtRankLe d P k) : P.IsHomogeneous d := by
  rw [hasSchmidtRankLe_def] at h
  rcases h with ⟨m, S, -, hS, rfl⟩
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ (hS i).isHomogeneous

/-- Every Schmidt-rank-one polynomial has Schmidt rank at most `1`. -/
theorem IsSchmidtRankOne.hasSchmidtRankLe_one {d : ℕ} {P : MvPolynomial σ R}
    (h : IsSchmidtRankOne d P) : HasSchmidtRankLe d P 1 := by
  rw [hasSchmidtRankLe_def]
  exact ⟨1, fun _ ↦ P, le_rfl, fun _ ↦ h, by simp⟩

/-- Subadditivity of `HasSchmidtRankLe` under addition. -/
theorem HasSchmidtRankLe.add {d k₁ k₂ : ℕ} {P₁ P₂ : MvPolynomial σ R}
    (h₁ : HasSchmidtRankLe d P₁ k₁) (h₂ : HasSchmidtRankLe d P₂ k₂) :
    HasSchmidtRankLe d (P₁ + P₂) (k₁ + k₂) := by
  rw [hasSchmidtRankLe_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨m₁, S₁, hm₁, hS₁, rfl⟩
  rcases h₂ with ⟨m₂, S₂, hm₂, hS₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append S₁ S₂, Nat.add_le_add hm₁ hm₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [Fin.append_left] using hS₁ a
    · simpa [Fin.append_right] using hS₂ b
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

/-- Subadditivity of `HasSchmidtRankLe` over finite sums. -/
theorem hasSchmidtRankLe_sum {α : Type*} (s : Finset α) {d : ℕ}
    {P : α → MvPolynomial σ R} {k : α → ℕ}
    (h : ∀ a ∈ s, HasSchmidtRankLe d (P a) (k a)) :
    HasSchmidtRankLe d (∑ a ∈ s, P a) (∑ a ∈ s, k a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Scalar multiplication preserves `HasSchmidtRankLe`. -/
theorem HasSchmidtRankLe.smul {d k : ℕ} {P : MvPolynomial σ R}
    (h : HasSchmidtRankLe d P k) (c : R) : HasSchmidtRankLe d (c • P) k := by
  rw [hasSchmidtRankLe_def] at h ⊢
  rcases h with ⟨m, S, hm, hS, rfl⟩
  refine ⟨m, fun i ↦ c • S i, hm, fun i ↦ (hS i).smul c, ?_⟩
  rw [Finset.smul_sum]

/-- The *Schmidt rank* (or *strength*) of `P : MvPolynomial σ R` in degree `d` is the infimum of
all `k : ℕ` such that `HasSchmidtRankLe d P k`. -/
noncomputable def schmidtRank (d : ℕ) (P : MvPolynomial σ R) : ℕ :=
  sInf {k : ℕ | HasSchmidtRankLe d P k}

/-- Definitional unfolding lemma for `schmidtRank`. -/
theorem schmidtRank_def (d : ℕ) (P : MvPolynomial σ R) :
    schmidtRank d P = sInf {k : ℕ | HasSchmidtRankLe d P k} := by
  rw [schmidtRank]

/-- The Schmidt rank of the zero polynomial is `0`. -/
@[simp]
theorem schmidtRank_zero (d : ℕ) : schmidtRank d (0 : MvPolynomial σ R) = 0 := by
  rw [schmidtRank_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (hasSchmidtRankLe_zero_iff.mpr rfl))

/-- Any witness to `HasSchmidtRankLe d P k` upper-bounds `schmidtRank d P` by `k`. -/
theorem HasSchmidtRankLe.schmidtRank_le {d k : ℕ} {P : MvPolynomial σ R}
    (h : HasSchmidtRankLe d P k) : schmidtRank d P ≤ k := by
  rw [schmidtRank_def]
  exact Nat.sInf_le h

/-- Every Schmidt-rank-one polynomial has Schmidt rank at most `1`. -/
theorem IsSchmidtRankOne.schmidtRank_le_one {d : ℕ} {P : MvPolynomial σ R}
    (h : IsSchmidtRankOne d P) : schmidtRank d P ≤ 1 :=
  h.hasSchmidtRankLe_one.schmidtRank_le

/-- Every monomial of degree `d ≥ 2` has Schmidt rank one. -/
private theorem isSchmidtRankOne_monomial {d : ℕ} (hd : 2 ≤ d)
    (α : σ →₀ ℕ) (hα : α.degree = d) (c : R) :
    IsSchmidtRankOne d (monomial α c) := by
  classical
  have hne : α.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    subst hempty
    simp at hα
    omega
  rcases hne with ⟨i, hi⟩
  have h1 : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hsplit : Finsupp.single i 1 + (α - Finsupp.single i 1) = α := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hj : j = i
    · subst hj
      simp [Nat.add_sub_of_le h1]
    · rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero, zero_add]
  have hdeg : (α - Finsupp.single i 1).degree = d - 1 := by
    have hadd : (Finsupp.single i 1).degree + (α - Finsupp.single i 1).degree = α.degree := by
      rw [← map_add, hsplit]
    rw [Finsupp.degree_single, hα] at hadd
    omega
  refine isSchmidtRankOne_iff.mpr
    ⟨1, C c * X i, monomial (α - Finsupp.single i 1) 1, le_rfl, by omega,
      isHomogeneous_C_mul_X c i, isHomogeneous_monomial 1 hdeg, ?_⟩
  rw [X, mul_assoc, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one, hsplit]

/-- Every homogeneous polynomial of degree `d ≥ 2` admits a finite Schmidt-rank decomposition. -/
theorem exists_hasSchmidtRankLe {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : ∃ k, HasSchmidtRankLe d P k := by
  refine ⟨P.support.card, ?_⟩
  rw [P.as_sum]
  have hsum := hasSchmidtRankLe_sum P.support
    (P := fun α ↦ monomial α (P.coeff α)) (k := fun _ ↦ 1) (d := d)
    (fun α hα ↦ by
      have hdeg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hP (Finsupp.mem_support_iff.mp hα)
      exact (isSchmidtRankOne_monomial hd α hdeg (P.coeff α)).hasSchmidtRankLe_one)
  simpa using hsum

/-- For a homogeneous polynomial of degree `d ≥ 2`, `schmidtRank d P ≤ k` holds if and only if
`HasSchmidtRankLe d P k`. -/
theorem schmidtRank_le_iff {d k : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : schmidtRank d P ≤ k ↔ HasSchmidtRankLe d P k := by
  constructor
  · intro hle
    have hne : {r : ℕ | HasSchmidtRankLe d P r}.Nonempty := exists_hasSchmidtRankLe hd hP
    rw [schmidtRank_def] at hle
    exact (Nat.sInf_mem hne).mono hle
  · exact HasSchmidtRankLe.schmidtRank_le

/-- For a homogeneous polynomial of degree `d ≥ 2`, the infimum `schmidtRank d P` is attained. -/
theorem hasSchmidtRankLe_schmidtRank {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : HasSchmidtRankLe d P (schmidtRank d P) :=
  (schmidtRank_le_iff hd hP).mp le_rfl

/-- Subadditivity of `schmidtRank` under addition of homogeneous polynomials of degree `d ≥ 2`. -/
theorem schmidtRank_add_le {d : ℕ} (hd : 2 ≤ d) {P₁ P₂ : MvPolynomial σ R}
    (hP₁ : P₁.IsHomogeneous d) (hP₂ : P₂.IsHomogeneous d) :
    schmidtRank d (P₁ + P₂) ≤ schmidtRank d P₁ + schmidtRank d P₂ :=
  ((hasSchmidtRankLe_schmidtRank hd hP₁).add
    (hasSchmidtRankLe_schmidtRank hd hP₂)).schmidtRank_le

/-- Subadditivity of `schmidtRank` over finite sums of homogeneous polynomials of degree `d ≥ 2`. -/
theorem schmidtRank_sum_le {α : Type*} (s : Finset α) {d : ℕ} (hd : 2 ≤ d)
    {P : α → MvPolynomial σ R} (hP : ∀ a ∈ s, (P a).IsHomogeneous d) :
    schmidtRank d (∑ a ∈ s, P a) ≤ ∑ a ∈ s, schmidtRank d (P a) :=
  (hasSchmidtRankLe_sum s fun a ha ↦
    hasSchmidtRankLe_schmidtRank hd (hP a ha)).schmidtRank_le

/-- Over a field `K`, scaling a polynomial by a nonzero scalar preserves its Schmidt rank. -/
theorem schmidtRank_smul_eq {K : Type*} [Field K] {d : ℕ} {c : K} (hc : c ≠ 0)
    (P : MvPolynomial σ K) : schmidtRank d (c • P) = schmidtRank d P := by
  have hset : {k : ℕ | HasSchmidtRankLe d (c • P) k} = {k : ℕ | HasSchmidtRankLe d P k} := by
    ext k
    constructor
    · intro h
      simpa [inv_smul_smul₀ hc] using h.smul c⁻¹
    · intro h
      exact h.smul c
  simp only [schmidtRank_def, hset]

end SchmidtRank

/-! ### 2. Variable Restriction -/

section RestrictVars

variable {σ R : Type*} [CommSemiring R]

/-- Variable restriction sends constant polynomials to themselves. -/
theorem restrictVars_C (U : Set σ) (r : R) :
    restrictVars U (C r : MvPolynomial σ R) = C r := by
  classical
  rw [restrictVars_def, aeval_C, algebraMap_eq]

/-- Variable restriction commutes with addition. -/
theorem restrictVars_add (U : Set σ) (P Q : MvPolynomial σ R) :
    restrictVars U (P + Q) = restrictVars U P + restrictVars U Q :=
  map_add (restrictVars U) P Q

/-- Variable restriction commutes with multiplication. -/
theorem restrictVars_mul (U : Set σ) (P Q : MvPolynomial σ R) :
    restrictVars U (P * Q) = restrictVars U P * restrictVars U Q :=
  map_mul (restrictVars U) P Q

/-- Variable restriction commutes with scalar multiplication. -/
theorem restrictVars_smul (U : Set σ) (c : R) (P : MvPolynomial σ R) :
    restrictVars U (c • P) = c • restrictVars U P :=
  map_smul (restrictVars U) c P

/-- Variable restriction preserves homogeneity of any degree `d`. -/
theorem IsHomogeneous.restrictVars {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) (U : Set σ) : (restrictVars U P).IsHomogeneous d := by
  classical
  rw [restrictVars_def]
  have h1 := hP.aeval (fun i ↦ if hi : i ∈ U then (X ⟨i, hi⟩ : MvPolynomial U R) else 0)
    (fun i ↦ by
      split_ifs
      · exact isHomogeneous_X R _
      · exact isHomogeneous_zero (↑U) R 1)
  simpa using h1

/-- Variable restriction preserves Schmidt-rank-one polynomials. -/
theorem IsSchmidtRankOne.restrictVars {d : ℕ} {P : MvPolynomial σ R}
    (h : IsSchmidtRankOne d P) (U : Set σ) :
    IsSchmidtRankOne d (MvPolynomial.restrictVars U P) := by
  rcases isSchmidtRankOne_iff.mp h with ⟨e, Q, R', h1e, hed, hQ, hR', rfl⟩
  exact isSchmidtRankOne_iff.mpr
    ⟨e, MvPolynomial.restrictVars U Q, MvPolynomial.restrictVars U R', h1e, hed,
      IsHomogeneous.restrictVars hQ U, IsHomogeneous.restrictVars hR' U,
      map_mul (MvPolynomial.restrictVars U) Q R'⟩

/-- Variable restriction preserves `HasSchmidtRankLe`. -/
theorem HasSchmidtRankLe.restrictVars {d k : ℕ} {P : MvPolynomial σ R}
    (h : HasSchmidtRankLe d P k) (U : Set σ) :
    HasSchmidtRankLe d (MvPolynomial.restrictVars U P) k := by
  rw [hasSchmidtRankLe_def] at h ⊢
  rcases h with ⟨m, S, hm, hS, rfl⟩
  exact ⟨m, fun i ↦ MvPolynomial.restrictVars U (S i), hm, fun i ↦ (hS i).restrictVars U,
    map_sum (MvPolynomial.restrictVars U) S Finset.univ⟩

/-- Restricting variables does not increase the Schmidt rank of a homogeneous polynomial of
degree `d ≥ 2`. -/
theorem schmidtRank_restrictVars_le {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) (U : Set σ) :
    schmidtRank d (MvPolynomial.restrictVars U P) ≤ schmidtRank d P :=
  ((hasSchmidtRankLe_schmidtRank hd hP).restrictVars U).schmidtRank_le

end RestrictVars

/-! ### 3. Tuple Degrees and Symmetric-Tensor Correspondence -/

section SymmetricTensor

/-- Helper identity expressing `∏ j ∈ s, X (x j)` as
`monomial (∑ j ∈ s, Finsupp.single (x j) 1) 1`. -/
private theorem monomial_sum_single_one {ι σ R : Type*} [CommSemiring R]
    (x : ι → σ) (s : Finset ι) :
    monomial (∑ j ∈ s, Finsupp.single (x j) 1) (1 : R) = ∏ j ∈ s, X (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, X, monomial_mul_monomial, one_mul]

/-- Multi-degree `σ →₀ ℕ` of a tuple `x : ι → σ` indexed by a finite type `ι`. -/
noncomputable def tupleDegOn {ι σ : Type*} [Fintype ι] (x : ι → σ) : σ →₀ ℕ :=
  ∑ j : ι, Finsupp.single (x j) 1

/-- Definitional unfolding lemma for `tupleDegOn`. -/
theorem tupleDegOn_def {ι σ : Type*} [Fintype ι] (x : ι → σ) :
    tupleDegOn x = ∑ j : ι, Finsupp.single (x j) 1 := by
  rw [tupleDegOn]

/-- The total degree of `tupleDegOn x` equals `Fintype.card ι`. -/
@[simp]
theorem degree_tupleDegOn {ι σ : Type*} [Fintype ι] (x : ι → σ) :
    (tupleDegOn x).degree = Fintype.card ι := by
  simp [tupleDegOn_def, map_sum]

/-- The monomial with multi-degree `tupleDegOn x` equals `∏ j : ι, X (x j)`. -/
theorem monomial_tupleDegOn {ι σ R : Type*} [Fintype ι] [CommSemiring R] (x : ι → σ) :
    (monomial (tupleDegOn x) (1 : R)) = ∏ j : ι, X (x j) := by
  rw [tupleDegOn_def]
  exact monomial_sum_single_one x Finset.univ

/-- Reindexing a tuple along an equivalence preserves `tupleDegOn`. -/
theorem tupleDegOn_comp_equiv {ι₁ ι₂ σ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₂ → σ) (e : ι₁ ≃ ι₂) :
    tupleDegOn (x ∘ e) = tupleDegOn x := by
  simpa [tupleDegOn_def] using
    Fintype.sum_equiv e (fun j ↦ Finsupp.single (x (e j)) 1)
      (fun j ↦ Finsupp.single (x j) 1) (fun _ ↦ rfl)

/-- Multi-degree `σ →₀ ℕ` of a `d`-tuple `x : Fin d → σ`. -/
noncomputable def tupleDeg {σ : Type*} {d : ℕ} (x : Fin d → σ) : σ →₀ ℕ :=
  tupleDegOn x

/-- Definitional unfolding lemma for `tupleDeg`. -/
theorem tupleDeg_def {σ : Type*} {d : ℕ} (x : Fin d → σ) :
    tupleDeg x = ∑ j : Fin d, Finsupp.single (x j) 1 := by
  rw [tupleDeg, tupleDegOn_def]

/-- The total degree of `tupleDeg x` equals `d`. -/
@[simp]
theorem degree_tupleDeg {σ : Type*} {d : ℕ} (x : Fin d → σ) :
    (tupleDeg x).degree = d := by
  rw [tupleDeg, degree_tupleDegOn, Fintype.card_fin]

/-- Permuting coordinates leaves `tupleDeg` invariant. -/
theorem tupleDeg_comp_perm {σ : Type*} {d : ℕ} (x : Fin d → σ) (π : Equiv.Perm (Fin d)) :
    tupleDeg (x ∘ π) = tupleDeg x :=
  tupleDegOn_comp_equiv x π

/-- The monomial with multi-degree `tupleDeg x` equals `∏ j : Fin d, X (x j)`. -/
theorem monomial_tupleDeg {σ R : Type*} [CommSemiring R] {d : ℕ} (x : Fin d → σ) :
    (monomial (tupleDeg x) (1 : R)) = ∏ j : Fin d, X (x j) :=
  monomial_tupleDegOn x

/-- The homogeneous polynomial of degree `Fintype.card ι` associated to a tensor
`T : (ι → σ) → R`. -/
noncomputable def tensorToPolyOn {ι σ R : Type*} [Fintype ι] [Fintype σ] [CommSemiring R]
    (T : (ι → σ) → R) : MvPolynomial σ R := by
  classical
  exact ∑ x : ι → σ, C (T x) * ∏ j : ι, X (x j)

/-- Definitional unfolding lemma for `tensorToPolyOn`. -/
theorem tensorToPolyOn_def {ι σ R : Type*} [Fintype ι] [Fintype σ] [CommSemiring R]
    (T : (ι → σ) → R) :
    tensorToPolyOn T = (by classical exact ∑ x : ι → σ, C (T x) * ∏ j : ι, X (x j)) := by
  rw [tensorToPolyOn]

/-- `tensorToPolyOn T` is homogeneous of degree `Fintype.card ι`. -/
theorem isHomogeneous_tensorToPolyOn {ι σ R : Type*} [Fintype ι] [Fintype σ] [CommSemiring R]
    (T : (ι → σ) → R) : (tensorToPolyOn T).IsHomogeneous (Fintype.card ι) := by
  classical
  rw [tensorToPolyOn_def]
  refine IsHomogeneous.sum _ _ _ fun x _ ↦ ?_
  have hprod : (∏ j : ι, (X (x j) : MvPolynomial σ R)).IsHomogeneous (Fintype.card ι) := by
    simpa using IsHomogeneous.prod Finset.univ (fun j : ι ↦ (X (x j) : MvPolynomial σ R))
      (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X R (x j))
  exact hprod.C_mul (T x)

/-- The homogeneous degree-`d` polynomial `∑ x, C (T x) * ∏ j, X (x j)` associated to a `d`-way
array tensor `T : (Fin d → σ) → R`. -/
noncomputable def tensorToPoly {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (T : (Fin d → σ) → R) : MvPolynomial σ R :=
  tensorToPolyOn T

/-- Definitional unfolding lemma for `tensorToPoly`. -/
theorem tensorToPoly_def {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (T : (Fin d → σ) → R) :
    tensorToPoly T = ∑ x : Fin d → σ, C (T x) * ∏ j : Fin d, X (x j) := by
  rw [tensorToPoly, tensorToPolyOn_def]
  convert rfl

/-- `tensorToPoly` sends the zero tensor to the zero polynomial. -/
@[simp]
theorem tensorToPoly_zero {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ} :
    tensorToPoly (0 : (Fin d → σ) → R) = 0 := by
  simp [tensorToPoly_def]

/-- `tensorToPoly` commutes with addition. -/
theorem tensorToPoly_add {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (T₁ T₂ : (Fin d → σ) → R) :
    tensorToPoly (T₁ + T₂) = tensorToPoly T₁ + tensorToPoly T₂ := by
  simp [tensorToPoly_def, add_mul, Finset.sum_add_distrib]

/-- `tensorToPoly` commutes with scalar multiplication. -/
theorem tensorToPoly_smul {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (c : R) (T : (Fin d → σ) → R) :
    tensorToPoly (c • T) = c • tensorToPoly T := by
  simp [tensorToPoly_def, smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- `tensorToPoly` commutes with finite sums. -/
theorem tensorToPoly_sum {α σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (s : Finset α) (T : α → (Fin d → σ) → R) :
    tensorToPoly (∑ a ∈ s, T a) = ∑ a ∈ s, tensorToPoly (T a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorToPoly_add, ih]

/-- `tensorToPoly T` is homogeneous of degree `d`. -/
theorem isHomogeneous_tensorToPoly {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (T : (Fin d → σ) → R) : (tensorToPoly T).IsHomogeneous d := by
  have h := isHomogeneous_tensorToPolyOn T
  rwa [Fintype.card_fin] at h

/-- The symmetric tensor on a finite mode set `ι` associated to a polynomial `P : MvPolynomial σ R`,
weighting each coefficient `P.coeff (tupleDegOn x)` by `∏ u : σ, (tupleDegOn x u)!`. -/
noncomputable def polyToTensorOn (ι : Type*) [Fintype ι] {σ R : Type*} [Fintype σ]
    [CommSemiring R] (P : MvPolynomial σ R) : (ι → σ) → R :=
  fun x ↦ (∏ u : σ, ((tupleDegOn x u).factorial : R)) * P.coeff (tupleDegOn x)

/-- Definitional unfolding lemma for `polyToTensorOn`. -/
theorem polyToTensorOn_def (ι : Type*) [Fintype ι] {σ R : Type*} [Fintype σ]
    [CommSemiring R] (P : MvPolynomial σ R) :
    polyToTensorOn ι P =
      fun x ↦ (∏ u : σ, ((tupleDegOn x u).factorial : R)) * P.coeff (tupleDegOn x) := by
  ext x
  rfl

/-- Evaluation formula for `polyToTensorOn`. -/
theorem polyToTensorOn_apply (ι : Type*) [Fintype ι] {σ R : Type*} [Fintype σ]
    [CommSemiring R] (P : MvPolynomial σ R) (x : ι → σ) :
    polyToTensorOn ι P x =
      (∏ u : σ, ((tupleDegOn x u).factorial : R)) * P.coeff (tupleDegOn x) := by
  rw [polyToTensorOn_def]

/-- The symmetric `d`-way tensor associated to a polynomial `P : MvPolynomial σ R`, mapping
`x : Fin d → σ` to `(∏ u : σ, (tupleDeg x u)!) * P.coeff (tupleDeg x)`. -/
noncomputable def polyToTensor {σ R : Type*} [Fintype σ] [CommSemiring R]
    (d : ℕ) (P : MvPolynomial σ R) : (Fin d → σ) → R :=
  polyToTensorOn (Fin d) P

/-- Definitional unfolding lemma for `polyToTensor`. -/
theorem polyToTensor_def {σ R : Type*} [Fintype σ] [CommSemiring R]
    (d : ℕ) (P : MvPolynomial σ R) :
    polyToTensor d P =
      fun x ↦ (∏ u : σ, ((tupleDeg x u).factorial : R)) * P.coeff (tupleDeg x) := by
  ext x
  rfl

/-- Evaluation formula for `polyToTensor`. -/
theorem polyToTensor_apply {σ R : Type*} [Fintype σ] [CommSemiring R]
    (d : ℕ) (P : MvPolynomial σ R) (x : Fin d → σ) :
    polyToTensor d P x = (∏ u : σ, ((tupleDeg x u).factorial : R)) * P.coeff (tupleDeg x) := by
  rw [polyToTensor_def]

/-- `polyToTensor d` sends the zero polynomial to the zero tensor. -/
@[simp]
theorem polyToTensor_zero {σ R : Type*} [Fintype σ] [CommSemiring R] (d : ℕ) :
    polyToTensor d (0 : MvPolynomial σ R) = 0 := by
  ext x
  simp [polyToTensor_apply]

/-- `polyToTensor d` commutes with addition. -/
theorem polyToTensor_add {σ R : Type*} [Fintype σ] [CommSemiring R] (d : ℕ)
    (P Q : MvPolynomial σ R) :
    polyToTensor d (P + Q) = polyToTensor d P + polyToTensor d Q := by
  ext x
  simp [polyToTensor_apply, mul_add]

/-- `polyToTensor d` commutes with scalar multiplication. -/
theorem polyToTensor_smul {σ R : Type*} [Fintype σ] [CommSemiring R] (d : ℕ)
    (c : R) (P : MvPolynomial σ R) :
    polyToTensor d (c • P) = c • polyToTensor d P := by
  ext x
  simp [polyToTensor_apply, smul_eq_mul, mul_left_comm]

/-- `polyToTensor d` commutes with finite sums. -/
theorem polyToTensor_sum {α σ R : Type*} [Fintype σ] [CommSemiring R] (d : ℕ)
    (s : Finset α) (P : α → MvPolynomial σ R) :
    polyToTensor d (∑ a ∈ s, P a) = ∑ a ∈ s, polyToTensor d (P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, polyToTensor_add, ih]

/-- `polyToTensor d P` is a symmetric tensor: permuting coordinates leaves its entries
unchanged. -/
theorem polyToTensor_comp_perm {σ R : Type*} [Fintype σ] [CommSemiring R] (d : ℕ)
    (P : MvPolynomial σ R) (π : Equiv.Perm (Fin d)) (x : Fin d → σ) :
    polyToTensor d P (x ∘ π) = polyToTensor d P x := by
  simp [polyToTensor_apply, tupleDeg_comp_perm]

end SymmetricTensor

/-! ### 4. Kazhdan–Ziegler Bridge with Partition Rank -/

section KazhdanZieglerBridge

private theorem equivFunOnFinite_symm_eq_iff {σ : Type*} [Finite σ]
    (k : σ → ℕ) (α : σ →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm k = α ↔ k = (fun u ↦ α u) := by
  constructor
  · rintro rfl; ext u; rfl
  · intro hk; ext u; exact congrFun hk u

private theorem prod_X_pow_univ_eq_monomial {σ R : Type*} [Fintype σ] [CommSemiring R]
    (k : σ → ℕ) :
    (∏ u : σ, (X u : MvPolynomial σ R) ^ k u) =
      monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  have hku : k u = 0 := by
    simpa [Finsupp.mem_support_iff] using hu
  simp [hku]

private theorem sum_fintype_eq_degree {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) :
    ∑ u : σ, α u = α.degree := by
  rw [Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
    Finsupp.notMem_support_iff.mp hu).symm

/-- Combinatorial multinomial count: for any multi-degree `α : σ →₀ ℕ` of total degree `d`, the
number of tuples `x : Fin d → σ` with `tupleDeg x = α` times `∏ u, (α u)!` equals `d!`. -/
private theorem card_filter_tupleDeg_mul_prod_factorial {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} (α : σ →₀ ℕ) (hα : α.degree = d) :
    (Finset.univ.filter fun x : Fin d → σ ↦ tupleDeg x = α).card *
      (∏ u : σ, (α u).factorial) = d.factorial := by
  have hsum_deg : ∑ u : σ, α u = d := (sum_fintype_eq_degree α).trans hα
  -- Step 1: Extract the `X ^ α` coefficient of `(∑ u, X u) ^ d` via tuple expansion.
  have h1 : ((∑ u : σ, (X u : MvPolynomial σ ℕ)) ^ d).coeff α =
      (Finset.univ.filter fun x : Fin d → σ ↦ tupleDeg x = α).card := by
    have hpow : (∑ u : σ, (X u : MvPolynomial σ ℕ)) ^ d =
        ∑ x : Fin d → σ, monomial (tupleDeg x) (1 : ℕ) := by
      calc
        (∑ u : σ, (X u : MvPolynomial σ ℕ)) ^ d
            = ∏ _j : Fin d, ∑ u : σ, (X u : MvPolynomial σ ℕ) := by simp
        _ = ∑ x : Fin d → σ, ∏ j : Fin d, (X (x j) : MvPolynomial σ ℕ) :=
            Fintype.prod_sum (fun (_ : Fin d) (u : σ) ↦ (X u : MvPolynomial σ ℕ))
        _ = ∑ x : Fin d → σ, monomial (tupleDeg x) (1 : ℕ) := by
            refine Finset.sum_congr rfl fun x _ ↦ (monomial_tupleDeg x).symm
    rw [hpow, coeff_sum]
    simp [coeff_monomial, Finset.sum_boole]
  -- Step 2: Extract the same coefficient via the multinomial expansion.
  have h2 : ((∑ u : σ, (X u : MvPolynomial σ ℕ)) ^ d).coeff α =
      Nat.multinomial Finset.univ (fun u ↦ α u) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, coeff_sum]
    have hmem : (fun u : σ ↦ α u) ∈ Finset.univ.piAntidiag d := by
      rw [Finset.mem_piAntidiag]
      exact ⟨hsum_deg, fun u _ ↦ Finset.mem_univ u⟩
    have hterm : ∀ k ∈ Finset.univ.piAntidiag d,
        ((Nat.multinomial Finset.univ k : MvPolynomial σ ℕ) *
          ∏ u : σ, (X u : MvPolynomial σ ℕ) ^ k u).coeff α =
          if k = (fun u ↦ α u) then Nat.multinomial Finset.univ k else 0 := by
      intro k _
      rw [prod_X_pow_univ_eq_monomial, ← C_eq_natCast, C_mul_monomial, mul_one, coeff_monomial]
      simp [equivFunOnFinite_symm_eq_iff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hmem]
  -- Step 3: Equate the two counts and apply `Nat.multinomial_spec`.
  have hcard : (Finset.univ.filter fun x : Fin d → σ ↦ tupleDeg x = α).card =
      Nat.multinomial Finset.univ (fun u ↦ α u) := h1.symm.trans h2
  rw [hcard, mul_comm, Nat.multinomial_spec, hsum_deg]

/-- **Kazhdan–Ziegler inversion identity**: for any homogeneous polynomial `P` of degree `d`,
applying `tensorToPoly` to `polyToTensor d P` recovers `(d.factorial : R) • P`. -/
theorem tensorToPoly_polyToTensor {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    tensorToPoly (polyToTensor d P) = (d.factorial : R) • P := by
  classical
  ext α
  rw [tensorToPoly_def, coeff_sum, coeff_smul, smul_eq_mul]
  have hterm : ∀ x : Fin d → σ,
      (C (polyToTensor d P x) * ∏ j : Fin d, (X (x j) : MvPolynomial σ R)).coeff α =
        if tupleDeg x = α then (∏ u : σ, ((α u).factorial : R)) * P.coeff α else 0 := by
    intro x
    rw [← monomial_tupleDeg, C_mul_monomial, mul_one, coeff_monomial]
    split_ifs with h
    · subst h
      simp [polyToTensor_apply]
    · rfl
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hα : α.degree = d
  · have hcount := card_filter_tupleDeg_mul_prod_factorial α hα
    have hcast : ((Finset.univ.filter fun x : Fin d → σ ↦ tupleDeg x = α).card : R) *
        (∏ u : σ, ((α u).factorial : R)) = (d.factorial : R) := by
      have h := congrArg (Nat.cast (R := R)) hcount
      simpa [Nat.cast_mul, Nat.cast_prod] using h
    rw [← mul_assoc, hcast]
  · have hcoeff : P.coeff α = 0 := hP.coeff_eq_zero hα
    simp [hcoeff]

/-- `polyToTensor` commutes with restricting variables to a finite subset `U : Finset σ`. -/
theorem polyToTensor_restrictVars {σ R : Type*} [Fintype σ] [CommSemiring R]
    (d : ℕ) (U : Finset σ) (P : MvPolynomial σ R) (x : Fin d → U) :
    polyToTensor d (restrictVars (U : Set σ) P) x =
      polyToTensor d P (fun j ↦ (x j).1) := by
  classical
  have hmap : (tupleDeg x).mapDomain (Subtype.val : ↥(U : Set σ) → σ) =
      tupleDeg (fun j ↦ (x j).1) := by
    rw [tupleDeg_def, tupleDeg_def]
    change Finsupp.mapDomain.addMonoidHom (Subtype.val : ↥(U : Set σ) → σ)
      (∑ j : Fin d, Finsupp.single (x j) 1) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finsupp.mapDomain_single
  have hprod : (∏ u : U, ((tupleDeg x u).factorial : R)) =
      ∏ u : σ, ((tupleDeg (fun j ↦ (x j).1) u).factorial : R) := by
    rw [← hmap]
    symm
    calc
      (∏ u : σ, (((tupleDeg x).mapDomain (Subtype.val : ↥(U : Set σ) → σ) u).factorial : R))
          = ∏ u ∈ U,
              (((tupleDeg x).mapDomain (Subtype.val : ↥(U : Set σ) → σ) u).factorial : R) := by
              refine (Finset.prod_subset (Finset.subset_univ U) fun u _ hu ↦ ?_).symm
              have hzero : (tupleDeg x).mapDomain (Subtype.val : ↥(U : Set σ) → σ) u = 0 :=
                Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨v, hv⟩, rfl⟩; exact hu hv)
              simp [hzero]
      _ = ∏ u : U,
            (((tupleDeg x).mapDomain (Subtype.val : ↥(U : Set σ) → σ) u.1).factorial : R) := by
            exact (Finset.prod_coe_sort U _).symm
      _ = ∏ u : U, ((tupleDeg x u).factorial : R) := by
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  simp only [polyToTensor_apply, coeff_restrictVars]
  refine congrArg₂ (· * ·) ?_ (congrArg P.coeff hmap)
  convert hprod using 1

/-- `tensorToPoly` sends every partition-rank-one tensor to a Schmidt-rank-one polynomial. -/
theorem isSchmidtRankOne_tensorToPoly_of_isPartitionRankOne {σ R : Type*} [Fintype σ]
    [CommSemiring R] {d : ℕ} {T : (Fin d → σ) → R} (hT : Function.IsPartitionRankOne T) :
    IsSchmidtRankOne d (tensorToPoly T) := by
  classical
  rcases Function.isPartitionRankOne_iff_bipartition.mp hT with ⟨A, hA, hAc, f, g, hfg⟩
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (↑Aᶜ : Type _) := Fintype.ofFinite _
  let e : ℕ := Fintype.card A
  have hcard_sum : Fintype.card A + Fintype.card (↑Aᶜ : Type _) = d := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ A))
    rw [Fintype.card_sum, Fintype.card_fin] at h1
    exact h1
  have h1e : 1 ≤ e := by
    have : Nonempty A := hA.to_subtype
    exact Fintype.card_pos
  have h1ec : 1 ≤ Fintype.card (↑Aᶜ : Type _) := by
    have : Nonempty (↑Aᶜ : Type _) := hAc.to_subtype
    exact Fintype.card_pos
  have hed : e < d := by omega
  have hde : Fintype.card (↑Aᶜ : Type _) = d - e := by omega
  let Q : MvPolynomial σ R := tensorToPolyOn f
  let R' : MvPolynomial σ R := tensorToPolyOn g
  refine isSchmidtRankOne_iff.mpr
    ⟨e, Q, R', h1e, hed, isHomogeneous_tensorToPolyOn f, ?_, ?_⟩
  · simpa [hde] using isHomogeneous_tensorToPolyOn g
  · rw [tensorToPoly_def]
    have hQeq : Q = ∑ y : A → σ, C (f y) * ∏ j : A, X (y j) := by
      rw [show Q = tensorToPolyOn f from rfl, tensorToPolyOn_def]
      convert rfl
    have hReq : R' = ∑ z : ↑Aᶜ → σ, C (g z) * ∏ j : ↑Aᶜ, X (z j) := by
      rw [show R' = tensorToPolyOn g from rfl, tensorToPolyOn_def]
      convert rfl
    rw [hQeq, hReq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hpair :
        (∑ y : A → σ, ∑ z : ↑Aᶜ → σ,
          (C (f y) * ∏ j : A, X (y j)) * (C (g z) * ∏ j : ↑Aᶜ, X (z j))) =
        ∑ p : (A → σ) × (↑Aᶜ → σ),
          (C (f p.1) * ∏ j : A, X (p.1 j)) * (C (g p.2) * ∏ j : ↑Aᶜ, X (p.2 j)) :=
      (Fintype.sum_prod_type
        (fun p : (A → σ) × (↑Aᶜ → σ) ↦
          (C (f p.1) * ∏ j : A, X (p.1 j)) * (C (g p.2) * ∏ j : ↑Aᶜ, X (p.2 j)))).symm
    rw [hpair]
    let equiv : (Fin d → σ) ≃ (A → σ) × (↑Aᶜ → σ) :=
      ((Equiv.sumCompl (· ∈ A)).symm.arrowCongr (Equiv.refl σ)).trans
        (Equiv.sumArrowEquivProdArrow A (↑Aᶜ) σ)
    refine Fintype.sum_equiv equiv _ _ fun x ↦ ?_
    have heq1 : (equiv x).1 = fun j : A ↦ x j.1 := by ext j; rfl
    have heq2 : (equiv x).2 = fun j : ↑Aᶜ ↦ x j.1 := by ext j; rfl
    rw [heq1, heq2, hfg x, map_mul]
    have hprod : (∏ j : A, (X (x j.1) : MvPolynomial σ R)) *
        (∏ j : ↑Aᶜ, (X (x j.1) : MvPolynomial σ R)) = ∏ j : Fin d, X (x j) := by
      convert Fintype.prod_subtype_mul_prod_subtype (· ∈ A)
        (fun j ↦ (X (x j) : MvPolynomial σ R))
    calc
      C (f fun j ↦ x j.1) * C (g fun j ↦ x j.1) * ∏ j : Fin d, X (x j)
          = C (f fun j ↦ x j.1) * C (g fun j ↦ x j.1) *
              ((∏ j : A, X (x j.1)) * (∏ j : ↑Aᶜ, X (x j.1))) := by rw [hprod]
      _ = C (f fun j ↦ x j.1) * (∏ j : A, X (x j.1)) *
            (C (g fun j ↦ x j.1) * (∏ j : ↑Aᶜ, X (x j.1))) := by ring

/-- `tensorToPoly` maps tensors of partition rank at most `k` to polynomials of Schmidt rank at
most `k`. -/
theorem hasSchmidtRankLe_tensorToPoly_of_hasPartitionRankLe {σ R : Type*} [Fintype σ]
    [CommSemiring R] {d k : ℕ} {T : (Fin d → σ) → R} (hT : Function.HasPartitionRankLe T k) :
    HasSchmidtRankLe d (tensorToPoly T) k := by
  rw [Function.hasPartitionRankLe_def] at hT
  rw [hasSchmidtRankLe_def]
  rcases hT with ⟨m, S, hm, hS, rfl⟩
  refine ⟨m, fun i ↦ tensorToPoly (S i), hm,
    fun i ↦ isSchmidtRankOne_tensorToPoly_of_isPartitionRankOne (hS i), ?_⟩
  exact tensorToPoly_sum Finset.univ S

/-- For `d ≥ 2`, the Schmidt rank of `tensorToPoly T` is bounded above by the partition rank
of `T`. -/
theorem schmidtRank_tensorToPoly_le_partitionRank {σ R : Type*} [Fintype σ] [CommSemiring R]
    {d : ℕ} (hd : 2 ≤ d) (T : (Fin d → σ) → R) :
    schmidtRank d (tensorToPoly T) ≤ Function.partitionRank T := by
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  exact (hasSchmidtRankLe_tensorToPoly_of_hasPartitionRankLe
    (Function.hasPartitionRankLe_partitionRank hcard T)).schmidtRank_le

/-- Combinatorial subset-multiplicity identity: for any tuple `x : Fin d → σ` and any
multi-degree `β` with `β ≤ tupleDeg x`, the number of subsets `A : Finset (Fin d)` whose
restricted multi-degree equals `β` is `∏ u : σ, (tupleDeg x u).choose (β u)`. -/
private theorem card_filter_subset_tupleDeg_eq {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}
    (x : Fin d → σ) (β : σ →₀ ℕ) (hβ : ∀ u, β u ≤ tupleDeg x u) :
    (Finset.univ.filter fun A : Finset (Fin d) ↦
        (∑ j ∈ A, Finsupp.single (x j) 1) = β).card =
      ∏ u : σ, (tupleDeg x u).choose (β u) := by
  have hdeg_fiber : ∀ u : σ, (Finset.univ.filter fun j : Fin d ↦ x j = u).card =
      tupleDeg x u := by
    intro u
    rw [tupleDeg_def]
    change _ = Finsupp.applyAddHom u (∑ j : Fin d, Finsupp.single (x j) 1)
    rw [map_sum]
    simp [Finsupp.single_apply, Finset.sum_boole]
  -- Step 1: Extract the `X ^ β` coefficient of `∏ j, (X (x j) + 1)` via subsets `A`.
  have hleft : (∏ j : Fin d, ((X (x j) : MvPolynomial σ ℕ) + 1)).coeff β =
      (Finset.univ.filter fun A : Finset (Fin d) ↦
        (∑ j ∈ A, Finsupp.single (x j) 1) = β).card := by
    have hexp : (∏ j : Fin d, ((X (x j) : MvPolynomial σ ℕ) + 1)) =
        ∑ A : Finset (Fin d), monomial (∑ j ∈ A, Finsupp.single (x j) 1) (1 : ℕ) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp only [Finset.prod_const_one, mul_one]
      exact (monomial_sum_single_one x A).symm
    rw [hexp, coeff_sum]
    simp [coeff_monomial, Finset.sum_boole]
  -- Step 2: Group by coordinate values `u : σ` and apply the binomial theorem.
  have hright : (∏ j : Fin d, ((X (x j) : MvPolynomial σ ℕ) + 1)).coeff β =
      ∏ u : σ, (tupleDeg x u).choose (β u) := by
    have hgroup : (∏ j : Fin d, ((X (x j) : MvPolynomial σ ℕ) + 1)) =
        ∏ u : σ, ((X u : MvPolynomial σ ℕ) + 1) ^ (tupleDeg x u) := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := x)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      calc
        ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ x j = u), ((X (x j) : MvPolynomial σ ℕ) + 1)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin d ↦ x j = u),
                ((X u : MvPolynomial σ ℕ) + 1) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              rw [(Finset.mem_filter.mp hj).2]
        _ = ((X u : MvPolynomial σ ℕ) + 1) ^ (tupleDeg x u) := by
              rw [Finset.prod_const, hdeg_fiber u]
    have hexp2 : (∏ u : σ, ((X u : MvPolynomial σ ℕ) + 1) ^ (tupleDeg x u)) =
        ∑ k ∈ Fintype.piFinset (fun u : σ ↦ Finset.range (tupleDeg x u + 1)),
          monomial (Finsupp.equivFunOnFinite.symm k)
            (∏ u : σ, (tupleDeg x u).choose (k u)) := by
      calc
        (∏ u : σ, ((X u : MvPolynomial σ ℕ) + 1) ^ (tupleDeg x u))
            = ∏ u : σ, ∑ m ∈ Finset.range (tupleDeg x u + 1),
                (X u : MvPolynomial σ ℕ) ^ m * ((tupleDeg x u).choose m : MvPolynomial σ ℕ) := by
              refine Finset.prod_congr rfl fun u _ ↦ ?_
              rw [add_pow]
              refine Finset.sum_congr rfl fun m _ ↦ by simp
        _ = ∑ k ∈ Fintype.piFinset (fun u : σ ↦ Finset.range (tupleDeg x u + 1)),
              ∏ u : σ, ((X u : MvPolynomial σ ℕ) ^ k u *
                ((tupleDeg x u).choose (k u) : MvPolynomial σ ℕ)) := by
              rw [Finset.prod_univ_sum]
        _ = ∑ k ∈ Fintype.piFinset (fun u : σ ↦ Finset.range (tupleDeg x u + 1)),
              monomial (Finsupp.equivFunOnFinite.symm k)
                (∏ u : σ, (tupleDeg x u).choose (k u)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.prod_mul_distrib, prod_X_pow_univ_eq_monomial, mul_comm]
              have hcast : (∏ u : σ, ((tupleDeg x u).choose (k u) : MvPolynomial σ ℕ)) =
                  C (∏ u : σ, (tupleDeg x u).choose (k u)) := by
                simp [map_prod]
              rw [hcast, C_mul_monomial, mul_one]
    rw [hgroup, hexp2, coeff_sum]
    have hmem : (fun u : σ ↦ β u) ∈
        Fintype.piFinset (fun u : σ ↦ Finset.range (tupleDeg x u + 1)) := by
      rw [Fintype.mem_piFinset]
      intro u
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hβ u))
    have hterm : ∀ k ∈ Fintype.piFinset (fun u : σ ↦ Finset.range (tupleDeg x u + 1)),
        (monomial (Finsupp.equivFunOnFinite.symm k)
          (∏ u : σ, (tupleDeg x u).choose (k u))).coeff β =
          if k = (fun u ↦ β u) then ∏ u : σ, (tupleDeg x u).choose (k u) else 0 := by
      intro k _
      rw [coeff_monomial]
      simp [equivFunOnFinite_symm_eq_iff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hmem]
  exact hleft.symm.trans hright

/-- **Product-bipartition formula for `polyToTensor`**: for a homogeneous polynomial `Q` of
degree `e` and any polynomial `R'`, the tensor `polyToTensor d (Q * R')` decomposes as a sum over
all `e`-element subsets `A ⊆ Fin d` of products of `polyToTensorOn A Q` and
`polyToTensorOn Aᶜ R'`. -/
theorem polyToTensor_mul_eq_sum_bipartitions {σ R : Type*} [Fintype σ] [CommSemiring R]
    {d e : ℕ} {Q R' : MvPolynomial σ R}
    (hQ : Q.IsHomogeneous e) (x : Fin d → σ) :
    polyToTensor d (Q * R') x =
      ∑ A ∈ Finset.powersetCard e (Finset.univ : Finset (Fin d)),
        polyToTensorOn A Q (fun j ↦ x j.1) *
          polyToTensorOn (Aᶜ : Finset (Fin d)) R' (fun j ↦ x j.1) := by
  classical
  let α : σ →₀ ℕ := tupleDeg x
  let degA : Finset (Fin d) → σ →₀ ℕ := fun A ↦ ∑ j ∈ A, Finsupp.single (x j) 1
  have hdegA_eq : ∀ A : Finset (Fin d), tupleDegOn (fun j : A ↦ x j.1) = degA A := fun A ↦ by
    rw [tupleDegOn_def]
    exact Finset.sum_attach A (fun j ↦ Finsupp.single (x j) 1)
  have haddA : ∀ A : Finset (Fin d), degA A + degA Aᶜ = α := fun A ↦ by
    simp only [degA, α, tupleDeg_def]
    exact Finset.sum_add_sum_compl A (fun j ↦ Finsupp.single (x j) 1)
  have hdeg_card : ∀ A : Finset (Fin d), (degA A).degree = A.card := fun A ↦ by
    simp [degA, map_sum]
  -- Step 1: Extend the sum from `e`-element subsets to all `A ⊆ Fin d` using homogeneity of `Q`.
  have hrhs_all :
      (∑ A ∈ Finset.powersetCard e (Finset.univ : Finset (Fin d)),
        polyToTensorOn A Q (fun j ↦ x j.1) *
          polyToTensorOn (Aᶜ : Finset (Fin d)) R' (fun j ↦ x j.1)) =
      ∑ A : Finset (Fin d),
        ((∏ u : σ, ((degA A u).factorial : R)) * Q.coeff (degA A)) *
          ((∏ u : σ, ((degA Aᶜ u).factorial : R)) * R'.coeff (degA Aᶜ)) := by
    simp_rw [polyToTensorOn_apply, hdegA_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA ↦ ?_
    have hne : A.card ≠ e := by
      intro hc
      exact hA (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hc⟩)
    have hcoeff : Q.coeff (degA A) = 0 := hQ.coeff_eq_zero (by rw [hdeg_card]; exact hne)
    rw [hcoeff, mul_zero, zero_mul]
  rw [hrhs_all]
  -- Step 2: Partition all subsets `A` into fibers over `(degA A, degA Aᶜ) ∈ Finset.antidiagonal α`.
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset (Fin d))),
      (degA A, degA Aᶜ) ∈ Finset.antidiagonal α := fun A _ ↦
    Finset.mem_antidiagonal.mpr (haddA A)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [polyToTensor_apply, coeff_mul, Finset.mul_sum]
  -- Step 3: Match each `(β, γ)` summand using `card_filter_subset_tupleDeg_eq`.
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rcases pq with ⟨β, γ⟩
  have hβγ : β + γ = α := Finset.mem_antidiagonal.mp hpq
  have hβle : ∀ u, β u ≤ α u := fun u ↦ by
    have := congrArg (fun f : σ →₀ ℕ ↦ f u) hβγ
    simp only [Finsupp.coe_add, Pi.add_apply] at this
    omega
  have hfiber : (Finset.univ.filter fun A : Finset (Fin d) ↦ (degA A, degA Aᶜ) = (β, γ)) =
      (Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact And.left
    · intro hA
      refine ⟨hA, ?_⟩
      have hsum := haddA A
      rw [hA, ← hβγ] at hsum
      exact add_left_cancel hsum
  have hsum_fiber :
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) ↦ (degA A, degA Aᶜ) = (β, γ)),
        ((∏ u : σ, ((degA A u).factorial : R)) * Q.coeff (degA A)) *
          ((∏ u : σ, ((degA Aᶜ u).factorial : R)) * R'.coeff (degA Aᶜ))) =
      ((Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β).card : R) *
        (((∏ u : σ, ((β u).factorial : R)) * Q.coeff β) *
          ((∏ u : σ, ((γ u).factorial : R)) * R'.coeff γ)) := by
    rw [hfiber]
    calc
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) ↦ degA A = β),
          ((∏ u : σ, ((degA A u).factorial : R)) * Q.coeff (degA A)) *
            ((∏ u : σ, ((degA Aᶜ u).factorial : R)) * R'.coeff (degA Aᶜ)))
          = ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin d) ↦ degA A = β),
              (((∏ u : σ, ((β u).factorial : R)) * Q.coeff β) *
                ((∏ u : σ, ((γ u).factorial : R)) * R'.coeff γ)) := by
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            have hAβ : degA A = β := (Finset.mem_filter.mp hA).2
            have hAγ : degA Aᶜ = γ := by
              have hsum := haddA A
              rw [hAβ, ← hβγ] at hsum
              exact add_left_cancel hsum
            rw [hAβ, hAγ]
      _ = ((Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β).card : R) *
            (((∏ u : σ, ((β u).factorial : R)) * Q.coeff β) *
              ((∏ u : σ, ((γ u).factorial : R)) * R'.coeff γ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_fiber]
  have hcard : (Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β).card =
      ∏ u : σ, (α u).choose (β u) :=
    card_filter_subset_tupleDeg_eq x β hβle
  have hfact_nat : (∏ u : σ, (α u).choose (β u)) *
      (∏ u : σ, (β u).factorial) * (∏ u : σ, (γ u).factorial) =
      ∏ u : σ, (α u).factorial := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hsum_u : β u + γ u = α u := by
      simpa using congrArg (fun f : σ →₀ ℕ ↦ f u) hβγ
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (β u) (γ u))
    rw [Nat.add_sub_cancel_left] at hch
    rw [← hsum_u, hch]
  have hfact : ((Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β).card : R) *
      (∏ u : σ, ((β u).factorial : R)) * (∏ u : σ, ((γ u).factorial : R)) =
      ∏ u : σ, ((α u).factorial : R) := by
    rw [hcard]
    have h := congrArg (Nat.cast (R := R)) hfact_nat
    simpa [Nat.cast_mul, Nat.cast_prod] using h
  calc
    (∏ u : σ, ((α u).factorial : R)) * (Q.coeff β * R'.coeff γ)
        = (((Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β).card : R) *
            (∏ u : σ, ((β u).factorial : R)) * (∏ u : σ, ((γ u).factorial : R))) *
            (Q.coeff β * R'.coeff γ) := by rw [hfact]
    _ = ((Finset.univ.filter fun A : Finset (Fin d) ↦ degA A = β).card : R) *
          (((∏ u : σ, ((β u).factorial : R)) * Q.coeff β) *
            ((∏ u : σ, ((γ u).factorial : R)) * R'.coeff γ)) := by ring

/-- Every Schmidt-rank-one polynomial of degree `d` maps under `polyToTensor d` to a tensor of
partition rank at most `d.choose (d / 2)`. -/
theorem hasPartitionRankLe_polyToTensor_of_isSchmidtRankOne {σ R : Type*} [Fintype σ]
    [CommSemiring R] {d : ℕ} {P : MvPolynomial σ R} (hP : IsSchmidtRankOne d P) :
    Function.HasPartitionRankLe (polyToTensor d P) (d.choose (d / 2)) := by
  classical
  rcases isSchmidtRankOne_iff.mp hP with ⟨e, Q, R', h1e, hed, hQ, -, rfl⟩
  have hdecomp : polyToTensor d (Q * R') =
      ∑ A ∈ Finset.powersetCard e (Finset.univ : Finset (Fin d)),
        fun x : Fin d → σ ↦
          polyToTensorOn A Q (fun j ↦ x j.1) *
            polyToTensorOn (Aᶜ : Finset (Fin d)) R' (fun j ↦ x j.1) := by
    ext x
    rw [Finset.sum_apply]
    exact polyToTensor_mul_eq_sum_bipartitions hQ x
  rw [hdecomp]
  have hterm : ∀ A ∈ Finset.powersetCard e (Finset.univ : Finset (Fin d)),
      Function.HasPartitionRankLe
        (fun x : Fin d → σ ↦
          polyToTensorOn A Q (fun j ↦ x j.1) *
            polyToTensorOn (Aᶜ : Finset (Fin d)) R' (fun j ↦ x j.1)) 1 := by
    intro A hA
    have hcardA : A.card = e := (Finset.mem_powersetCard.mp hA).2
    refine (Function.isPartitionRankOne_iff_bipartition.mpr ?_).hasPartitionRankLe_one
    refine ⟨(A : Set (Fin d)), ?_, ?_,
      polyToTensorOn A Q,
      fun y ↦ polyToTensorOn (Aᶜ : Finset (Fin d)) R'
        (fun j ↦ y ⟨j.1, Finset.mem_compl.mp j.2⟩),
      fun _ ↦ rfl⟩
    · exact Finset.card_pos.mp (by omega)
    · have hcardAc : (Aᶜ : Finset (Fin d)).card = d - e := by
        rw [Finset.card_compl, Fintype.card_fin, hcardA]
      rcases Finset.card_pos.mp (show 0 < (Aᶜ : Finset (Fin d)).card by omega) with ⟨j, hj⟩
      exact ⟨j, Finset.mem_compl.mp hj⟩
  have hsum := Function.hasPartitionRankLe_sum
    (Finset.powersetCard e (Finset.univ : Finset (Fin d))) hterm
  have hle : (∑ _A ∈ Finset.powersetCard e (Finset.univ : Finset (Fin d)), (1 : ℕ)) ≤
      d.choose (d / 2) := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_middle e d
  exact hsum.mono hle

/-- If `P` has Schmidt rank at most `k` in degree `d`, then `polyToTensor d P` has partition rank
at most `k * d.choose (d / 2)`. -/
theorem hasPartitionRankLe_polyToTensor_of_hasSchmidtRankLe {σ R : Type*} [Fintype σ]
    [CommSemiring R] {d k : ℕ} {P : MvPolynomial σ R} (hP : HasSchmidtRankLe d P k) :
    Function.HasPartitionRankLe (polyToTensor d P) (k * d.choose (d / 2)) := by
  rw [hasSchmidtRankLe_def] at hP
  rcases hP with ⟨m, S, hm, hS, rfl⟩
  rw [polyToTensor_sum]
  have hsum := Function.hasPartitionRankLe_sum (Finset.univ : Finset (Fin m))
    (fun i _ ↦ hasPartitionRankLe_polyToTensor_of_isSchmidtRankOne (hS i))
  have hle : (∑ _i : Fin m, d.choose (d / 2)) ≤ k * d.choose (d / 2) := by
    simpa using Nat.mul_le_mul_right (d.choose (d / 2)) hm
  exact hsum.mono hle

/-- **Kazhdan–Ziegler upper bound**: for any homogeneous polynomial `P` of degree `d ≥ 2`, the
partition rank of `polyToTensor d P` is at most `schmidtRank d P * d.choose (d / 2)`. -/
theorem partitionRank_polyToTensor_le_mul_choose {σ R : Type*} [Fintype σ] [CommSemiring R]
    {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    Function.partitionRank (polyToTensor d P) ≤ schmidtRank d P * d.choose (d / 2) :=
  (hasPartitionRankLe_polyToTensor_of_hasSchmidtRankLe
    (hasSchmidtRankLe_schmidtRank hd hP)).partitionRank_le

/-- Over a field `K` whose characteristic is `0` or strictly greater than `d`, `d!` is nonzero
in `K`. -/
theorem factorial_ne_zero_of_char_zero_or_gt {K : Type*} [Field K] {d : ℕ}
    (hchar : ringChar K = 0 ∨ d < ringChar K) : (d.factorial : K) ≠ 0 := by
  rw [ne_eq, ringChar.spec]
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff]
    exact Nat.factorial_ne_zero d
  · have hprime : Nat.Prime (ringChar K) := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
      · exact hp
      · omega
    exact (hprime.dvd_factorial.not).mpr (not_le.mpr hlt)

/-- **Kazhdan–Ziegler lower bound**: over a field `K` of characteristic `0` or strictly greater
than `d`, for any homogeneous polynomial `P` of degree `d ≥ 2`, the Schmidt rank of `P` is bounded
above by the partition rank of `polyToTensor d P`. -/
theorem schmidtRank_le_partitionRank_polyToTensor {σ K : Type*} [Fintype σ] [Field K]
    {d : ℕ} (hd : 2 ≤ d) (hchar : ringChar K = 0 ∨ d < ringChar K)
    {P : MvPolynomial σ K} (hP : P.IsHomogeneous d) :
    schmidtRank d P ≤ Function.partitionRank (polyToTensor d P) := by
  have hfac : (d.factorial : K) ≠ 0 := factorial_ne_zero_of_char_zero_or_gt hchar
  calc
    schmidtRank d P = schmidtRank d ((d.factorial : K) • P) :=
      (schmidtRank_smul_eq hfac P).symm
    _ = schmidtRank d (tensorToPoly (polyToTensor d P)) := by
      rw [tensorToPoly_polyToTensor hP]
    _ ≤ Function.partitionRank (polyToTensor d P) :=
      schmidtRank_tensorToPoly_le_partitionRank hd (polyToTensor d P)

end KazhdanZieglerBridge

/-! ### 5. Concrete Non-Degenerate Examples -/

section Examples

private theorem eval_of_isHomogeneous_one_fin2 {Q : MvPolynomial (Fin 2) ℚ}
    (hQ : Q.IsHomogeneous 1) (v : Fin 2 → ℚ) :
    eval v Q = Q.coeff (Finsupp.single 0 1) * v 0 + Q.coeff (Finsupp.single 1 1) * v 1 := by
  rw [Q.as_sum, map_sum]
  have hsub : Q.support ⊆ {Finsupp.single 0 1, Finsupp.single 1 1} := by
    intro α hα
    have hdeg : α.degree = 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hQ (Finsupp.mem_support_iff.mp hα)
    have hsum : α 0 + α 1 = 1 := by
      have := sum_fintype_eq_degree α
      rw [Fin.sum_univ_two, hdeg] at this
      exact this
    have hcases : (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      ext i
      fin_cases i <;> simp [h0, h1]
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
      ext i
      fin_cases i <;> simp [h0, h1]
  have hsum_eq :
      (∑ α ∈ Q.support, eval v (monomial α (Q.coeff α))) =
        ∑ α ∈ ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)),
          eval v (monomial α (Q.coeff α)) := by
    refine Finset.sum_subset hsub fun α _ hα ↦ ?_
    have hzero : Q.coeff α = 0 := Finsupp.notMem_support_iff.mp hα
    simp [hzero]
  rw [hsum_eq]
  have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp at this
  rw [Finset.sum_pair hne]
  simp [eval_monomial]

/- Concrete rank-`1` example: `X 0 * X 1` in `MvPolynomial (Fin 2) ℚ` has Schmidt rank `1`. -/
example : schmidtRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) = 1 := by
  have h1 : IsSchmidtRankOne 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) :=
    isSchmidtRankOne_iff.mpr
      ⟨1, X 0, X 1, le_rfl, by omega, isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1, rfl⟩
  have hle : schmidtRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) ≤ 1 :=
    h1.schmidtRank_le_one
  have hne : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) ≠ 0 := by
    intro h
    have hev := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℚ))) h
    simp at hev
  have hpos : 1 ≤ schmidtRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) := by
    by_contra hlt
    have hzero : schmidtRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) = 0 := by omega
    have hle0 : HasSchmidtRankLe 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) 0 := by
      rw [← hzero]
      exact hasSchmidtRankLe_schmidtRank le_rfl h1.isHomogeneous
    exact hne (hasSchmidtRankLe_zero_iff.mp hle0)
  omega

/- Concrete rank-`2` example: `X 0 ^ 2 + X 1 ^ 2` in `MvPolynomial (Fin 2) ℚ` has Schmidt
rank `2` (since it is irreducible over `ℚ` and splits as a sum of two squares). -/
example : schmidtRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2) = 2 := by
  let P : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 ^ 2
  have hsq0 : IsSchmidtRankOne 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) :=
    isSchmidtRankOne_iff.mpr
      ⟨1, X 0, X 0, le_rfl, by omega, isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 0, sq _⟩
  have hsq1 : IsSchmidtRankOne 2 ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) :=
    isSchmidtRankOne_iff.mpr
      ⟨1, X 1, X 1, le_rfl, by omega, isHomogeneous_X ℚ 1, isHomogeneous_X ℚ 1, sq _⟩
  have hle2 : HasSchmidtRankLe 2 P 2 :=
    hsq0.hasSchmidtRankLe_one.add hsq1.hasSchmidtRankLe_one
  have hhom : P.IsHomogeneous 2 := hle2.isHomogeneous
  have hupper : schmidtRank 2 P ≤ 2 := hle2.schmidtRank_le
  have hnot1 : ¬ HasSchmidtRankLe 2 P 1 := by
    intro hle1
    rw [hasSchmidtRankLe_def] at hle1
    rcases hle1 with ⟨m, S, hm, hS, hP⟩
    have hm_ne : m ≠ 0 := by
      rintro rfl
      have hev := congrArg (eval ![1, 0]) hP
      simp [P] at hev
    have hm1 : m = 1 := by omega
    subst hm1
    have hP1 : IsSchmidtRankOne 2 P := by
      have hS0 : P = S 0 := by simpa using hP
      rw [hS0]
      exact hS 0
    rcases isSchmidtRankOne_iff.mp hP1 with ⟨e, Q, R', h1e, hed, hQ, hR', hmul⟩
    have he1 : e = 1 := by omega
    subst he1
    have hQ1 : Q.IsHomogeneous 1 := hQ
    have hR1 : R'.IsHomogeneous 1 := by simpa using hR'
    set a : ℚ := Q.coeff (Finsupp.single 0 1)
    set b : ℚ := Q.coeff (Finsupp.single 1 1)
    set c : ℚ := R'.coeff (Finsupp.single 0 1)
    set d : ℚ := R'.coeff (Finsupp.single 1 1)
    have hev10 : (1 : ℚ) = a * c := by
      have h := congrArg (eval ![1, 0]) hmul
      rw [map_mul, eval_of_isHomogeneous_one_fin2 hQ1, eval_of_isHomogeneous_one_fin2 hR1] at h
      simpa [P] using h
    have hev01 : (1 : ℚ) = b * d := by
      have h := congrArg (eval ![0, 1]) hmul
      rw [map_mul, eval_of_isHomogeneous_one_fin2 hQ1, eval_of_isHomogeneous_one_fin2 hR1] at h
      simpa [P] using h
    have hev11 : (2 : ℚ) = (a + b) * (c + d) := by
      have h := congrArg (eval ![1, 1]) hmul
      rw [map_mul, eval_of_isHomogeneous_one_fin2 hQ1, eval_of_isHomogeneous_one_fin2 hR1] at h
      have hP11 : eval ![1, 1] P = 2 := by norm_num [P]
      rw [hP11] at h
      simpa using h
    have hlin : a * d + b * c = 0 := by linarith
    have hsq : (a * d) ^ 2 + (b * c) ^ 2 = -2 := by
      nlinarith [hev10, hev01, hlin]
    nlinarith [sq_nonneg (a * d), sq_nonneg (b * c)]
  have hlower : 2 ≤ schmidtRank 2 P := by
    by_contra hlt
    exact hnot1 ((schmidtRank_le_iff le_rfl hhom).mp (by omega))
  exact le_antisymm hupper hlower

end Examples

end PaperLib.MvPolynomial
