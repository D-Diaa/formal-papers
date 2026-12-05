/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Painted Dynkin Diagrams, Fundamental Weights, and Admissible Principal Minors

Reusable Lie-theoretic and matrix-theoretic foundations for generalized flag manifolds $G/K$:

1. **Painted simple root systems & Akyildiz Poincaré polynomial**: positive/negative root
   coordinates, simple root vectors, root heights, white/black node partitions, the Akyildiz
   linear factor $L_h(t) = 1 + t^h - t^{h+1}$, and the second Betti number identity
   $b_2(G/K) = |\Pi_M|$.
2. **Maximal closed nonsymmetric root subsets**: invariant complex structure subsets
   $Q \subseteq R_M$ and the canonical positive/negative black root realizations $Q = \pm R_M^+$.
3. **Fundamental weight systems & transgression Kähler cone**: coroot pairings, fundamental
   weights orthogonal to white roots, linear independence without finiteness, the open Kähler
   cone under transgression equivalences, and $b_2(G/K) = 1$ homothety uniqueness.
4. **Admissible leading principal minors & Hermitian Gram factorization**: leading principal
   submatrices and minors $\Delta_k(A)$, upper-right block characterization of admissibility,
   block multiplicativity, and
   $\Delta_k((g m)^* (g m)) = \Delta_k(m^*) \Delta_k(g^* g) \Delta_k(m)$.

## Main definitions

* `PaperLib.LieAlgebra.IsPositiveRootCoeff`, `PaperLib.LieAlgebra.IsNegativeRootCoeff`,
  `PaperLib.LieAlgebra.simpleRootCoeff`, `PaperLib.LieAlgebra.rootHeight`,
  `PaperLib.LieAlgebra.natRootHeight`, `PaperLib.LieAlgebra.whiteNodes`,
  `PaperLib.LieAlgebra.IsWhiteRoot`, `PaperLib.LieAlgebra.IsBlackRoot`,
  `PaperLib.LieAlgebra.posBlackRoots`.
* `PaperLib.LieAlgebra.akyildizLinearFactor`.
* `PaperLib.LieAlgebra.IsMaximalClosedNonsymmetric`, `PaperLib.LieAlgebra.blackRootSet`,
  `PaperLib.LieAlgebra.posRootSet`, `PaperLib.LieAlgebra.posBlackRootSet`.
* `PaperLib.LieAlgebra.corootCoeff`, `PaperLib.LieAlgebra.IsFundamentalWeightSystem`,
  `PaperLib.LieAlgebra.weightCombination`, `PaperLib.LieAlgebra.IsInvariantKahlerCoeff`,
  `PaperLib.LieAlgebra.IsInvariantKahlerForm`.
* `PaperLib.Matrix.leadingPrincipalSubmatrix`, `PaperLib.Matrix.leadingPrincipalMinor`,
  `PaperLib.Matrix.IsAdmissiblePrincipalMinor`.

## Main results

* `PaperLib.LieAlgebra.isPositiveRootCoeff_and_natRootHeight_eq_one_iff`,
  `PaperLib.LieAlgebra.X_sq_dvd_one_sub_X_pow_mul_akyildizLinearFactor_sub`,
  `PaperLib.LieAlgebra.coeff_one_prod_akyildizLinearFactor_eq_card_blackNodes`,
  `PaperLib.LieAlgebra.eval_zero_derivative_prod_akyildizLinearFactor_eq_card_blackNodes`.
* `PaperLib.LieAlgebra.isMaximalClosedNonsymmetric_posBlackRootSet`.
* `PaperLib.LieAlgebra.corootCoeff_weightCombination`,
  `PaperLib.LieAlgebra.inner_weightCombination_whiteRoot_eq_zero`,
  `PaperLib.LieAlgebra.weightCombination_injective`,
  `PaperLib.LieAlgebra.linearIndependent_of_isFundamentalWeightSystem`,
  `PaperLib.LieAlgebra.existsUnique_pos_smul_of_isInvariantKahlerForm_of_unique`.
* `PaperLib.Matrix.isAdmissiblePrincipalMinor_iff_upperRight_eq_zero`,
  `PaperLib.Matrix.leadingPrincipalMinor_mul_of_upperRight_eq_zero`,
  `PaperLib.Matrix.leadingPrincipalMinor_mul_of_lowerLeft_eq_zero`,
  `PaperLib.Matrix.leadingPrincipalMinor_mul_of_isAdmissiblePrincipalMinor`,
  `PaperLib.Matrix.leadingPrincipalMinor_conjTranspose_mul_self_mul`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
  DOI: `10.1007/978-1-4612-6398-2`.
* A. L. Besse, *Einstein Manifolds*, Springer, 1987.
  DOI: `10.1007/978-3-540-74311-8`.
* A. Borel, *Kählerian Coset Spaces of Semisimple Lie Groups*, Proc. Natl. Acad. Sci. USA (1954).
  DOI: `10.1073/pnas.40.12.1147`.
* A. Borel and F. Hirzebruch, *Characteristic Classes and Homogeneous Spaces, I*,
  Amer. J. Math. (1958). DOI: `10.2307/2372795`.
* B. Kostant, *Lie Algebra Cohomology and the Generalized Borel-Weil Theorem*,
  Ann. of Math. (1961). DOI: `10.2307/1970237`.
* J. A. Wolf, *The action of a real semisimple group on a complex flag manifold. I: Orbit
  structure and holomorphic arc components*, Bull. Amer. Math. Soc. (1969).
  DOI: `10.1090/s0002-9904-1969-12359-1`.
-/

public section

open scoped Pointwise Matrix

namespace PaperLib.LieAlgebra

/-! ### 1. Painted simple root systems and the Akyildiz Poincaré polynomial -/

section RootCoords

variable {I : Type*}

/-- A root coefficient vector $\alpha : I \to \mathbb{Z}$ is positive if all coordinates are
nonnegative and at least one coordinate is strictly positive. -/
def IsPositiveRootCoeff (α : I → ℤ) : Prop := (∀ i, 0 ≤ α i) ∧ ∃ i, 0 < α i

/-- A root coefficient vector $\alpha : I \to \mathbb{Z}$ is negative if all coordinates are
nonpositive and at least one coordinate is strictly negative. -/
def IsNegativeRootCoeff (α : I → ℤ) : Prop := (∀ i, α i ≤ 0) ∧ ∃ i, α i < 0

lemma isPositiveRootCoeff_def (α : I → ℤ) :
    IsPositiveRootCoeff α = ((∀ i, 0 ≤ α i) ∧ ∃ i, 0 < α i) := by rfl

@[grind =] lemma isPositiveRootCoeff_iff (α : I → ℤ) :
    IsPositiveRootCoeff α ↔ (∀ i, 0 ≤ α i) ∧ ∃ i, 0 < α i := Iff.rfl

lemma isNegativeRootCoeff_def (α : I → ℤ) :
    IsNegativeRootCoeff α = ((∀ i, α i ≤ 0) ∧ ∃ i, α i < 0) := by rfl

@[grind =] lemma isNegativeRootCoeff_iff (α : I → ℤ) :
    IsNegativeRootCoeff α ↔ (∀ i, α i ≤ 0) ∧ ∃ i, α i < 0 := Iff.rfl

lemma not_isPositiveRootCoeff_zero : ¬ IsPositiveRootCoeff (0 : I → ℤ) :=
  fun ⟨_, _, hi⟩ ↦ lt_irrefl 0 hi

lemma not_isNegativeRootCoeff_zero : ¬ IsNegativeRootCoeff (0 : I → ℤ) :=
  fun ⟨_, _, hi⟩ ↦ lt_irrefl 0 hi

lemma isPositiveRootCoeff_neg_iff (α : I → ℤ) :
    IsPositiveRootCoeff (-α) ↔ IsNegativeRootCoeff α := by
  simp only [isPositiveRootCoeff_iff, isNegativeRootCoeff_iff, Pi.neg_apply,
    Left.nonneg_neg_iff, Left.neg_pos_iff]

lemma isNegativeRootCoeff_neg_iff (α : I → ℤ) :
    IsNegativeRootCoeff (-α) ↔ IsPositiveRootCoeff α := by
  simp only [isNegativeRootCoeff_iff, isPositiveRootCoeff_iff, Pi.neg_apply,
    Left.neg_nonpos_iff, Left.neg_neg_iff]

lemma IsPositiveRootCoeff.not_isNegativeRootCoeff {α : I → ℤ}
    (h : IsPositiveRootCoeff α) : ¬ IsNegativeRootCoeff α := by
  rintro ⟨hle, _, _⟩
  obtain ⟨_, i, hi⟩ := h
  exact not_lt_of_ge (hle i) hi

lemma IsPositiveRootCoeff.add {α β : I → ℤ}
    (hα : IsPositiveRootCoeff α) (hβ : IsPositiveRootCoeff β) : IsPositiveRootCoeff (α + β) :=
  ⟨fun i ↦ add_nonneg (hα.1 i) (hβ.1 i),
    let ⟨i, hi⟩ := hα.2; ⟨i, add_pos_of_pos_of_nonneg hi (hβ.1 i)⟩⟩

lemma IsNegativeRootCoeff.add {α β : I → ℤ}
    (hα : IsNegativeRootCoeff α) (hβ : IsNegativeRootCoeff β) : IsNegativeRootCoeff (α + β) :=
  ⟨fun i ↦ add_nonpos (hα.1 i) (hβ.1 i),
    let ⟨i, hi⟩ := hα.2; ⟨i, add_neg_of_neg_of_nonpos hi (hβ.1 i)⟩⟩

/-- A root coefficient vector $\alpha : I \to \mathbb{Z}$ is white relative to black nodes $B$
if every black coordinate vanishes. -/
def IsWhiteRoot (B : Finset I) (α : I → ℤ) : Prop := ∀ i ∈ B, α i = 0

/-- A root coefficient vector $\alpha : I \to \mathbb{Z}$ is black relative to black nodes $B$
if at least one black coordinate is nonzero. -/
def IsBlackRoot (B : Finset I) (α : I → ℤ) : Prop := ∃ i ∈ B, α i ≠ 0

@[grind =] lemma isWhiteRoot_iff (B : Finset I) (α : I → ℤ) :
    IsWhiteRoot B α ↔ ∀ i ∈ B, α i = 0 := Iff.rfl

@[grind =] lemma isBlackRoot_iff (B : Finset I) (α : I → ℤ) :
    IsBlackRoot B α ↔ ∃ i ∈ B, α i ≠ 0 := Iff.rfl

lemma isBlackRoot_iff_not_isWhiteRoot (B : Finset I) (α : I → ℤ) :
    IsBlackRoot B α ↔ ¬ IsWhiteRoot B α := by simp [IsBlackRoot, IsWhiteRoot]

lemma isBlackRoot_neg_iff (B : Finset I) (α : I → ℤ) :
    IsBlackRoot B (-α) ↔ IsBlackRoot B α := by simp [IsBlackRoot]

/-- The finite set $R_M^+$ of positive black roots in $R$ painted by black nodes $B$. -/
noncomputable def posBlackRoots (R : Finset (I → ℤ)) (B : Finset I) : Finset (I → ℤ) := by
  classical exact R.filter fun α ↦ IsPositiveRootCoeff α ∧ IsBlackRoot B α

@[simp, grind =] lemma mem_posBlackRoots (R : Finset (I → ℤ)) (B : Finset I) (α : I → ℤ) :
    α ∈ posBlackRoots R B ↔ α ∈ R ∧ IsPositiveRootCoeff α ∧ IsBlackRoot B α := by
  classical simp [posBlackRoots]

end RootCoords

section SimpleRootsAndHeight

variable {I : Type*} [DecidableEq I]

/-- The simple-root coordinate vector $e_i : I \to \mathbb{Z}$ with $1$ at $i$ and $0$ elsewhere. -/
def simpleRootCoeff (i : I) : I → ℤ := Pi.single i 1

lemma simpleRootCoeff_def (i : I) : simpleRootCoeff i = Pi.single i 1 := by rfl

@[simp, grind =] lemma simpleRootCoeff_apply (i j : I) :
    simpleRootCoeff i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

lemma simpleRootCoeff_injective : Function.Injective (simpleRootCoeff (I := I)) := by
  intro i j h; by_contra hne; have h1 := congrFun h i; simp [simpleRootCoeff_apply, hne] at h1

lemma isPositiveRootCoeff_simpleRootCoeff (i : I) : IsPositiveRootCoeff (simpleRootCoeff i) :=
  ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj], i, by simp⟩

lemma isBlackRoot_simpleRootCoeff_iff (B : Finset I) (i : I) :
    IsBlackRoot B (simpleRootCoeff i) ↔ i ∈ B := by
  refine ⟨fun ⟨j, hjB, hjne⟩ ↦ ?_, fun hiB ↦ ⟨i, hiB, by simp⟩⟩
  by_cases hji : j = i
  · exact hji ▸ hjB
  · exact absurd (by simp [hji]) hjne

end SimpleRootsAndHeight

section RootHeight

variable {I : Type*} [Fintype I]

/-- The signed height $h(\alpha) = \sum_{i \in I} \alpha_i \in \mathbb{Z}$ of $\alpha$. -/
def rootHeight (α : I → ℤ) : ℤ := ∑ i, α i

lemma rootHeight_def (α : I → ℤ) : rootHeight α = ∑ i, α i := by rfl

@[simp, grind =] lemma rootHeight_zero : rootHeight (0 : I → ℤ) = 0 := by simp [rootHeight]

lemma rootHeight_add (α β : I → ℤ) : rootHeight (α + β) = rootHeight α + rootHeight β := by
  simp [rootHeight, Finset.sum_add_distrib]

lemma rootHeight_neg (α : I → ℤ) : rootHeight (-α) = -rootHeight α := by
  simp [rootHeight, Finset.sum_neg_distrib]

/-- The natural-number height $\sum_{i \in I} |\alpha_i| \in \mathbb{N}$ of $\alpha$, agreeing
with `rootHeight α` on positive roots. -/
def natRootHeight (α : I → ℤ) : ℕ := ∑ i, (α i).natAbs

lemma natRootHeight_def (α : I → ℤ) : natRootHeight α = ∑ i, (α i).natAbs := by rfl

@[simp, grind =] lemma natRootHeight_zero : natRootHeight (0 : I → ℤ) = 0 := by
  simp [natRootHeight]

@[simp] lemma natRootHeight_neg (α : I → ℤ) : natRootHeight (-α) = natRootHeight α := by
  simp [natRootHeight]

lemma IsPositiveRootCoeff.coe_natRootHeight {α : I → ℤ} (hα : IsPositiveRootCoeff α) :
    (natRootHeight α : ℤ) = rootHeight α := by
  simp only [natRootHeight, rootHeight, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Int.natAbs_of_nonneg (hα.1 i)

lemma IsPositiveRootCoeff.natRootHeight_pos {α : I → ℤ} (hα : IsPositiveRootCoeff α) :
    0 < natRootHeight α := by
  obtain ⟨i, hi⟩ := hα.2
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr (ne_of_gt hi)) (Finset.single_le_sum
    (f := fun j ↦ (α j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

variable [DecidableEq I]

@[simp] lemma rootHeight_simpleRootCoeff (i : I) : rootHeight (simpleRootCoeff i) = 1 := by
  simp [rootHeight, simpleRootCoeff]

@[simp] lemma natRootHeight_simpleRootCoeff (i : I) : natRootHeight (simpleRootCoeff i) = 1 := by
  have hfun : ∀ x : I, (simpleRootCoeff i x).natAbs = if x = i then 1 else 0 := fun x ↦ by
    by_cases h : x = i <;> simp [h]
  rw [natRootHeight_def]; simp_rw [hfun]; simp

/-- A root coefficient vector is positive of height $1$ if and only if it is a simple root
coordinate vector $e_i$. -/
theorem isPositiveRootCoeff_and_natRootHeight_eq_one_iff (α : I → ℤ) :
    (IsPositiveRootCoeff α ∧ natRootHeight α = 1) ↔ ∃ i : I, α = simpleRootCoeff i := by
  constructor
  · rintro ⟨hpos, hht⟩
    obtain ⟨i, hi⟩ := hpos.2
    refine ⟨i, funext fun j ↦ ?_⟩
    have hsplit : (α i).natAbs + ∑ k ∈ Finset.univ.erase i, (α k).natAbs = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ (α k).natAbs) (Finset.mem_univ i)]; exact hht
    have hi_ge : 1 ≤ (α i).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr (ne_of_gt hi))
    have hi_eq : (α i).natAbs = 1 := by omega
    have hrest : ∑ k ∈ Finset.univ.erase i, (α k).natAbs = 0 := by omega
    by_cases hji : j = i
    · subst hji; simp only [simpleRootCoeff_apply, ↓reduceIte]
      have hcast : ((α j).natAbs : ℤ) = α j := Int.natAbs_of_nonneg (hpos.1 j); omega
    · simp only [simpleRootCoeff_apply, hji, ↓reduceIte]
      exact Int.natAbs_eq_zero.mp
        ((Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  · rintro ⟨i, rfl⟩
    exact ⟨isPositiveRootCoeff_simpleRootCoeff i, natRootHeight_simpleRootCoeff i⟩

/-- The white nodes $\Pi_K = \Pi \setminus \Pi_M$ complementary to black nodes $B = \Pi_M$. -/
def whiteNodes (B : Finset I) : Finset I := Finset.univ \ B

lemma whiteNodes_def (B : Finset I) : whiteNodes B = Finset.univ \ B := by rfl

@[simp, grind =] lemma mem_whiteNodes (B : Finset I) (i : I) : i ∈ whiteNodes B ↔ i ∉ B := by
  simp [whiteNodes]

lemma disjoint_whiteNodes_blackNodes (B : Finset I) : Disjoint (whiteNodes B) B :=
  Finset.sdiff_disjoint

lemma whiteNodes_union_blackNodes (B : Finset I) : whiteNodes B ∪ B = Finset.univ := by
  ext i; simp [whiteNodes]

end RootHeight

section Akyildiz

/-- The polynomial approximation $L_h(t) = 1 + t^h - t^{h+1} \in \mathbb{R}[t]$ to the Akyildiz
Poincaré factor $(1 - t^{h+1}) / (1 - t^h)$ modulo $t^2$. -/
noncomputable def akyildizLinearFactor (h : ℕ) : Polynomial ℝ :=
  1 + Polynomial.X ^ h - Polynomial.X ^ (h + 1)

lemma akyildizLinearFactor_def (h : ℕ) :
    akyildizLinearFactor h = 1 + Polynomial.X ^ h - Polynomial.X ^ (h + 1) := by rfl

lemma coeff_zero_akyildizLinearFactor {h : ℕ} (hh : 1 ≤ h) :
    (akyildizLinearFactor h).coeff 0 = 1 := by
  have h0 : 0 ≠ h := by omega
  simp [akyildizLinearFactor, Polynomial.coeff_X_pow, h0]

lemma coeff_one_akyildizLinearFactor {h : ℕ} (hh : 1 ≤ h) :
    (akyildizLinearFactor h).coeff 1 = if h = 1 then 1 else 0 := by
  by_cases hh1 : h = 1
  · subst hh1; simp [akyildizLinearFactor, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  · have hne : (1 : ℕ) ≠ h := by omega
    have h0 : h ≠ 0 := by omega
    simp [akyildizLinearFactor, Polynomial.coeff_one, Polynomial.coeff_X_pow, hh1, hne, h0]

/-- For every $h \ge 1$, the Akyildiz linear factor satisfies
$(1 - t^h) L_h(t) \equiv 1 - t^{h+1} \pmod{t^2}$ in $\mathbb{R}[t]$. -/
theorem X_sq_dvd_one_sub_X_pow_mul_akyildizLinearFactor_sub {h : ℕ} (hh : 1 ≤ h) :
    Polynomial.X ^ 2 ∣
      (1 - Polynomial.X ^ h) * akyildizLinearFactor h - (1 - Polynomial.X ^ (h + 1)) := by
  refine ⟨Polynomial.X ^ (2 * h - 2) * (Polynomial.X - 1), ?_⟩
  have h2 : 2 + (2 * h - 2) = 2 * h := by omega
  have hpow : (Polynomial.X : Polynomial ℝ) ^ 2 * Polynomial.X ^ (2 * h - 2) =
      (Polynomial.X ^ h) ^ 2 := by rw [← pow_add, h2, ← pow_mul, mul_comm]
  calc
    (1 - Polynomial.X ^ h) * akyildizLinearFactor h - (1 - Polynomial.X ^ (h + 1))
        = (Polynomial.X ^ h) ^ 2 * (Polynomial.X - 1) := by
          rw [akyildizLinearFactor_def, pow_succ]; ring
    _ = Polynomial.X ^ 2 * (Polynomial.X ^ (2 * h - 2) * (Polynomial.X - 1)) := by
          rw [← hpow, mul_assoc]

private lemma coeff_zero_and_one_prod {α : Type*} (s : Finset α) (f : α → Polynomial ℝ)
    (h0 : ∀ a ∈ s, (f a).coeff 0 = 1) :
    (∏ a ∈ s, f a).coeff 0 = 1 ∧ (∏ a ∈ s, f a).coeff 1 = ∑ a ∈ s, (f a).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    have ha0 : (f a).coeff 0 = 1 := h0 a (Finset.mem_insert_self a s)
    obtain ⟨hs0, hs1⟩ := ih fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨by rw [Polynomial.mul_coeff_zero, ha0, hs0, mul_one], ?_⟩
    rw [Polynomial.coeff_mul, hanti, Finset.sum_pair (by decide), ha0, hs0, hs1]; ring

/-- The degree-$1$ coefficient of the Akyildiz linear-factor product over $R_M^+$ equals the
number $|B|$ of black nodes, whenever every black simple root lies in $R$. -/
theorem coeff_one_prod_akyildizLinearFactor_eq_card_blackNodes
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : Finset (I → ℤ)) (B : Finset I) (hB : ∀ i ∈ B, simpleRootCoeff i ∈ R) :
    (∏ α ∈ posBlackRoots R B, akyildizLinearFactor (natRootHeight α)).coeff 1 = (B.card : ℝ) := by
  have hprod := coeff_zero_and_one_prod (posBlackRoots R B)
    (fun α ↦ akyildizLinearFactor (natRootHeight α)) fun α hα ↦
      coeff_zero_akyildizLinearFactor ((mem_posBlackRoots R B α).mp hα).2.1.natRootHeight_pos
  rw [hprod.2]
  have hsum : ∑ α ∈ posBlackRoots R B, (akyildizLinearFactor (natRootHeight α)).coeff 1 =
      ∑ α ∈ posBlackRoots R B, if natRootHeight α = 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun α hα ↦
      coeff_one_akyildizLinearFactor ((mem_posBlackRoots R B α).mp hα).2.1.natRootHeight_pos
  rw [hsum, Finset.sum_boole]
  have hfilter : (posBlackRoots R B).filter (fun α ↦ natRootHeight α = 1) =
      B.image simpleRootCoeff := by
    ext α; simp only [Finset.mem_filter, mem_posBlackRoots, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hpos, hblk⟩, hht⟩
      obtain ⟨i, rfl⟩ := (isPositiveRootCoeff_and_natRootHeight_eq_one_iff α).mp ⟨hpos, hht⟩
      exact ⟨i, (isBlackRoot_simpleRootCoeff_iff B i).mp hblk, rfl⟩
    · rintro ⟨i, hiB, rfl⟩
      exact ⟨⟨hB i hiB, isPositiveRootCoeff_simpleRootCoeff i,
        (isBlackRoot_simpleRootCoeff_iff B i).mpr hiB⟩, natRootHeight_simpleRootCoeff i⟩
  rw [hfilter, Finset.card_image_of_injective B simpleRootCoeff_injective]

/-- Evaluating the formal derivative of the Akyildiz linear-factor product at $0$ recovers the
number $|B|$ of black nodes ($b_2(G/K) = |\Pi_M|$). -/
theorem eval_zero_derivative_prod_akyildizLinearFactor_eq_card_blackNodes
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : Finset (I → ℤ)) (B : Finset I) (hB : ∀ i ∈ B, simpleRootCoeff i ∈ R) :
    (Polynomial.derivative
      (∏ α ∈ posBlackRoots R B, akyildizLinearFactor (natRootHeight α))).eval 0 = (B.card : ℝ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp [coeff_one_prod_akyildizLinearFactor_eq_card_blackNodes R B hB]

end Akyildiz

/-! ### 2. Maximal closed nonsymmetric root subsets -/

section MaximalClosedNonsymmetric

variable {V : Type*} [AddCommGroup V]

/-- A subset $Q \subseteq R_M$ inside a root set $R$ in an additive group $V$ is maximal closed
nonsymmetric if $Q \cup (-Q) = R_M$, $Q$ and $-Q$ are disjoint, and $Q$ is closed under root sums
in $R$. -/
def IsMaximalClosedNonsymmetric (R_M R Q : Set V) : Prop :=
  (Q ∪ -Q = R_M) ∧ Disjoint Q (-Q) ∧ ∀ α ∈ Q, ∀ β ∈ Q, α + β ∈ R → α + β ∈ Q

lemma isMaximalClosedNonsymmetric_def (R_M R Q : Set V) :
    IsMaximalClosedNonsymmetric R_M R Q =
      ((Q ∪ -Q = R_M) ∧ Disjoint Q (-Q) ∧ ∀ α ∈ Q, ∀ β ∈ Q, α + β ∈ R → α + β ∈ Q) := by rfl

@[grind =] lemma isMaximalClosedNonsymmetric_iff (R_M R Q : Set V) :
    IsMaximalClosedNonsymmetric R_M R Q ↔
      (Q ∪ -Q = R_M) ∧ Disjoint Q (-Q) ∧ ∀ α ∈ Q, ∀ β ∈ Q, α + β ∈ R → α + β ∈ Q := Iff.rfl

lemma IsMaximalClosedNonsymmetric.subset {R_M R Q : Set V}
    (hQ : IsMaximalClosedNonsymmetric R_M R Q) : Q ⊆ R_M := hQ.1 ▸ Set.subset_union_left

lemma IsMaximalClosedNonsymmetric.inter_neg_eq_empty {R_M R Q : Set V}
    (hQ : IsMaximalClosedNonsymmetric R_M R Q) : Q ∩ -Q = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp hQ.2.1

lemma IsMaximalClosedNonsymmetric.zero_notMem {R_M R Q : Set V}
    (hQ : IsMaximalClosedNonsymmetric R_M R Q) : (0 : V) ∉ Q :=
  fun h0 ↦ Set.disjoint_left.mp hQ.2.1 h0 (by rwa [Set.mem_neg, neg_zero])

/-- If $R$ is symmetric under negation, the opposite $-Q$ of a maximal closed nonsymmetric subset
$Q$ of $R_M$ is again maximal closed nonsymmetric. -/
theorem IsMaximalClosedNonsymmetric.neg {R_M R Q : Set V}
    (hQ : IsMaximalClosedNonsymmetric R_M R Q) (hR_symm : ∀ α ∈ R, -α ∈ R) :
    IsMaximalClosedNonsymmetric R_M R (-Q) := by
  refine ⟨by rw [neg_neg, Set.union_comm, hQ.1], by rw [neg_neg]; exact hQ.2.1.symm, ?_⟩
  intro α hα β hβ hsum
  rw [Set.mem_neg] at hα hβ ⊢
  have hneg_sum : -α + -β ∈ R := by simpa [neg_add, add_comm] using hR_symm (α + β) hsum
  simpa [neg_add, add_comm] using hQ.2.2 (-α) hα (-β) hβ hneg_sum

end MaximalClosedNonsymmetric

section PosBlackRootSet

variable {I : Type*}

/-- The set $R_M$ of black roots in $R \subseteq (I \to \mathbb{Z})$ relative to black nodes $B$. -/
def blackRootSet (R : Set (I → ℤ)) (B : Finset I) : Set (I → ℤ) := {α ∈ R | IsBlackRoot B α}

/-- The set $R^+$ of positive roots in $R \subseteq (I \to \mathbb{Z})$. -/
def posRootSet (R : Set (I → ℤ)) : Set (I → ℤ) := {α ∈ R | IsPositiveRootCoeff α}

/-- The set $R_M^+ = R_M \cap R^+$ of positive black roots in $R$ relative to black nodes $B$. -/
def posBlackRootSet (R : Set (I → ℤ)) (B : Finset I) : Set (I → ℤ) :=
  blackRootSet R B ∩ posRootSet R

lemma blackRootSet_def (R : Set (I → ℤ)) (B : Finset I) :
    blackRootSet R B = {α ∈ R | IsBlackRoot B α} := by rfl

@[simp, grind =] lemma mem_blackRootSet (R : Set (I → ℤ)) (B : Finset I) (α : I → ℤ) :
    α ∈ blackRootSet R B ↔ α ∈ R ∧ IsBlackRoot B α := Iff.rfl

lemma posRootSet_def (R : Set (I → ℤ)) :
    posRootSet R = {α ∈ R | IsPositiveRootCoeff α} := by rfl

@[simp, grind =] lemma mem_posRootSet (R : Set (I → ℤ)) (α : I → ℤ) :
    α ∈ posRootSet R ↔ α ∈ R ∧ IsPositiveRootCoeff α := Iff.rfl

lemma posBlackRootSet_def (R : Set (I → ℤ)) (B : Finset I) :
    posBlackRootSet R B = blackRootSet R B ∩ posRootSet R := by rfl

@[simp, grind =] lemma mem_posBlackRootSet (R : Set (I → ℤ)) (B : Finset I) (α : I → ℤ) :
    α ∈ posBlackRootSet R B ↔ α ∈ R ∧ IsBlackRoot B α ∧ IsPositiveRootCoeff α := by
  simp [posBlackRootSet, blackRootSet, posRootSet, and_assoc, and_left_comm]

/-- For any negation-symmetric, sign-dichotomous root set $R$ in simple-root coordinates and any
black-node subset $B$, the positive black root set $R_M^+$ is a maximal closed nonsymmetric subset
of $R_M$. -/
theorem isMaximalClosedNonsymmetric_posBlackRootSet (R : Set (I → ℤ)) (B : Finset I)
    (hR_symm : ∀ α ∈ R, -α ∈ R)
    (hR_sign : ∀ α ∈ R, IsPositiveRootCoeff α ∨ IsNegativeRootCoeff α) :
    IsMaximalClosedNonsymmetric (blackRootSet R B) R (posBlackRootSet R B) := by
  refine ⟨?_, ?_, ?_⟩
  · ext α; simp only [Set.mem_union, Set.mem_neg, mem_posBlackRootSet, mem_blackRootSet]
    constructor
    · rintro (⟨hR, hblk, _⟩ | ⟨hR, hblk, _⟩)
      · exact ⟨hR, hblk⟩
      · exact ⟨neg_neg α ▸ hR_symm (-α) hR, (isBlackRoot_neg_iff B α).mp hblk⟩
    · rintro ⟨hR, hblk⟩
      rcases hR_sign α hR with hpos | hneg
      · exact Or.inl ⟨hR, hblk, hpos⟩
      · exact Or.inr ⟨hR_symm α hR, (isBlackRoot_neg_iff B α).mpr hblk,
          (isPositiveRootCoeff_neg_iff α).mpr hneg⟩
  · rw [Set.disjoint_left]; intro α hα hneg
    rw [mem_posBlackRootSet] at hα; rw [Set.mem_neg, mem_posBlackRootSet] at hneg
    exact hα.2.2.not_isNegativeRootCoeff ((isPositiveRootCoeff_neg_iff α).mp hneg.2.2)
  · intro α hα β hβ hsum; rw [mem_posBlackRootSet] at hα hβ ⊢
    refine ⟨hsum, ?_, hα.2.2.add hβ.2.2⟩
    obtain ⟨i, hiB, hi_ne⟩ := hα.2.1
    exact ⟨i, hiB, ne_of_gt (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (hα.2.2.1 i) hi_ne.symm) (hβ.2.2.1 i))⟩

end PosBlackRootSet

/-! ### 3. Fundamental weight systems and the transgression Kähler cone -/

section CorootPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coroot pairing $2 \langle \xi, \alpha \rangle / \|\alpha\|^2$ on a real inner product
space $E$. -/
noncomputable def corootCoeff (α ξ : E) : ℝ := 2 * inner ℝ ξ α / ‖α‖ ^ 2

lemma corootCoeff_def (α ξ : E) : corootCoeff α ξ = 2 * inner ℝ ξ α / ‖α‖ ^ 2 := by rfl

@[simp, grind =] lemma corootCoeff_zero_left (ξ : E) : corootCoeff (0 : E) ξ = 0 := by
  simp [corootCoeff]

@[simp, grind =] lemma corootCoeff_zero_right (α : E) : corootCoeff α (0 : E) = 0 := by
  simp [corootCoeff]

lemma corootCoeff_add_right (α ξ₁ ξ₂ : E) :
    corootCoeff α (ξ₁ + ξ₂) = corootCoeff α ξ₁ + corootCoeff α ξ₂ := by
  simp only [corootCoeff, inner_add_left]; ring

lemma corootCoeff_smul_right (α : E) (c : ℝ) (ξ : E) :
    corootCoeff α (c • ξ) = c * corootCoeff α ξ := by
  simp only [corootCoeff, real_inner_smul_left]; ring

lemma corootCoeff_sum_right {ι : Type*} (α : E) (s : Finset ι) (f : ι → E) :
    corootCoeff α (∑ i ∈ s, f i) = ∑ i ∈ s, corootCoeff α (f i) := by
  simp only [corootCoeff, sum_inner, Finset.mul_sum, Finset.sum_div]

variable {I_M I_K : Type*} [DecidableEq I_M]

/-- A family $\varpi : I_M \to E$ is a fundamental weight system relative to black simple roots
$\alpha : I_M \to E$ and white simple roots $\beta : I_K \to E$ if
$2 \langle \varpi_i, \alpha_j \rangle / \|\alpha_j\|^2 = \delta_{ij}$ and
$\langle \varpi_i, \beta_k \rangle = 0$ for all $i, j \in I_M$ and $k \in I_K$. -/
def IsFundamentalWeightSystem (α : I_M → E) (β : I_K → E) (ϖ : I_M → E) : Prop :=
  (∀ i j, corootCoeff (α j) (ϖ i) = if i = j then 1 else 0) ∧
  (∀ i k, inner ℝ (ϖ i) (β k) = 0)

@[grind =] lemma isFundamentalWeightSystem_iff (α : I_M → E) (β : I_K → E) (ϖ : I_M → E) :
    IsFundamentalWeightSystem α β ϖ ↔
      (∀ i j, corootCoeff (α j) (ϖ i) = if i = j then 1 else 0) ∧
      (∀ i k, inner ℝ (ϖ i) (β k) = 0) := Iff.rfl

lemma IsFundamentalWeightSystem.alpha_ne_zero {α : I_M → E} {β : I_K → E} {ϖ : I_M → E}
    (hϖ : IsFundamentalWeightSystem α β ϖ) (i : I_M) : α i ≠ 0 := by
  intro h0; have h1 := hϖ.1 i i; simp [h0] at h1

lemma IsFundamentalWeightSystem.varpi_ne_zero {α : I_M → E} {β : I_K → E} {ϖ : I_M → E}
    (hϖ : IsFundamentalWeightSystem α β ϖ) (i : I_M) : ϖ i ≠ 0 := by
  intro h0; have h1 := hϖ.1 i i; simp [h0] at h1

/-- Any fundamental weight system $\varpi : I_M \to E$ is linearly independent over $\mathbb{R}$,
without requiring $I_M$ to be finite. -/
theorem linearIndependent_of_isFundamentalWeightSystem {α : I_M → E} {β : I_K → E} {ϖ : I_M → E}
    (hϖ : IsFundamentalWeightSystem α β ϖ) : LinearIndependent ℝ ϖ := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h0 := congrArg (corootCoeff (α j)) hg
  rw [corootCoeff_sum_right, corootCoeff_zero_right] at h0
  simpa [corootCoeff_smul_right, hϖ.1, hj] using h0

end CorootPairing

section WeightCombination

variable {E I_M : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype I_M]

/-- The linear combination $\sum_{i \in I_M} c_i \varpi_i$ of a finite family of weights. -/
def weightCombination (ϖ : I_M → E) (c : I_M → ℝ) : E := ∑ i, c i • ϖ i

lemma weightCombination_def (ϖ : I_M → E) (c : I_M → ℝ) :
    weightCombination ϖ c = ∑ i, c i • ϖ i := by rfl

@[simp, grind =] lemma weightCombination_zero (ϖ : I_M → E) : weightCombination ϖ 0 = 0 := by
  simp [weightCombination]

lemma weightCombination_add (ϖ : I_M → E) (c₁ c₂ : I_M → ℝ) :
    weightCombination ϖ (c₁ + c₂) = weightCombination ϖ c₁ + weightCombination ϖ c₂ := by
  simp [weightCombination, add_smul, Finset.sum_add_distrib]

lemma weightCombination_smul (ϖ : I_M → E) (t : ℝ) (c : I_M → ℝ) :
    weightCombination ϖ (t • c) = t • weightCombination ϖ c := by
  simp [weightCombination, mul_smul, Finset.smul_sum]

end WeightCombination

section WeightCombinationInner

variable {E I_M I_K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I_M] [DecidableEq I_M]

/-- Pairing a fundamental-weight combination $\sum_i c_i \varpi_i$ against the coroot of the
$j$-th black simple root $\alpha_j$ extracts the coordinate $c_j$. -/
theorem corootCoeff_weightCombination {α : I_M → E} {β : I_K → E} {ϖ : I_M → E}
    (hϖ : IsFundamentalWeightSystem α β ϖ) (c : I_M → ℝ) (j : I_M) :
    corootCoeff (α j) (weightCombination ϖ c) = c j := by
  rw [weightCombination_def, corootCoeff_sum_right]
  simp only [corootCoeff_smul_right, hϖ.1, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every linear combination of fundamental weights is orthogonal to every white simple root. -/
theorem inner_weightCombination_whiteRoot_eq_zero {α : I_M → E} {β : I_K → E} {ϖ : I_M → E}
    (hϖ : IsFundamentalWeightSystem α β ϖ) (c : I_M → ℝ) (k : I_K) :
    inner ℝ (weightCombination ϖ c) (β k) = 0 := by
  rw [weightCombination_def, sum_inner]; simp [real_inner_smul_left, hϖ.2]

/-- The fundamental-weight parametrization `weightCombination ϖ` is injective. -/
theorem weightCombination_injective {α : I_M → E} {β : I_K → E} {ϖ : I_M → E}
    (hϖ : IsFundamentalWeightSystem α β ϖ) : Function.Injective (weightCombination ϖ) := by
  intro c₁ c₂ heq; funext j
  have h := congrArg (corootCoeff (α j)) heq
  rwa [corootCoeff_weightCombination hϖ, corootCoeff_weightCombination hϖ] at h

end WeightCombinationInner

section TransgressionKahler

variable {I_M : Type*}

/-- A coefficient vector $c : I_M \to \mathbb{R}$ lies in the open transgression Kähler cone if
every coordinate is strictly positive. -/
def IsInvariantKahlerCoeff (c : I_M → ℝ) : Prop := ∀ i, 0 < c i

@[grind =] lemma isInvariantKahlerCoeff_iff (c : I_M → ℝ) :
    IsInvariantKahlerCoeff c ↔ ∀ i, 0 < c i := Iff.rfl

lemma IsInvariantKahlerCoeff.add {c₁ c₂ : I_M → ℝ}
    (h₁ : IsInvariantKahlerCoeff c₁) (h₂ : IsInvariantKahlerCoeff c₂) :
    IsInvariantKahlerCoeff (c₁ + c₂) := fun i ↦ add_pos (h₁ i) (h₂ i)

lemma IsInvariantKahlerCoeff.smul {t : ℝ} {c : I_M → ℝ}
    (ht : 0 < t) (hc : IsInvariantKahlerCoeff c) : IsInvariantKahlerCoeff (t • c) :=
  fun i ↦ mul_pos ht (hc i)

variable {Ω₂ : Type*} [AddCommMonoid Ω₂] [Module ℝ Ω₂]

/-- Under a transgression linear equivalence $\omega : (I_M \to \mathbb{R}) \simeq_{\mathbb{R}}
\Omega_2$, an invariant $2$-form $\eta \in \Omega_2$ is Kähler if all of its fundamental-weight
coordinates are strictly positive. -/
def IsInvariantKahlerForm (ω : (I_M → ℝ) ≃ₗ[ℝ] Ω₂) (η : Ω₂) : Prop :=
  IsInvariantKahlerCoeff (ω.symm η)

@[grind =] lemma isInvariantKahlerForm_iff (ω : (I_M → ℝ) ≃ₗ[ℝ] Ω₂) (η : Ω₂) :
    IsInvariantKahlerForm ω η ↔ ∀ i, 0 < ω.symm η i := Iff.rfl

lemma isInvariantKahlerForm_apply_iff (ω : (I_M → ℝ) ≃ₗ[ℝ] Ω₂) (c : I_M → ℝ) :
    IsInvariantKahlerForm ω (ω c) ↔ IsInvariantKahlerCoeff c := by simp [IsInvariantKahlerForm]

lemma IsInvariantKahlerForm.add {ω : (I_M → ℝ) ≃ₗ[ℝ] Ω₂} {η₁ η₂ : Ω₂}
    (h₁ : IsInvariantKahlerForm ω η₁) (h₂ : IsInvariantKahlerForm ω η₂) :
    IsInvariantKahlerForm ω (η₁ + η₂) := fun i ↦ by
  rw [map_add, Pi.add_apply]; exact add_pos (h₁ i) (h₂ i)

lemma IsInvariantKahlerForm.smul {ω : (I_M → ℝ) ≃ₗ[ℝ] Ω₂} {t : ℝ} {η : Ω₂}
    (ht : 0 < t) (hη : IsInvariantKahlerForm ω η) : IsInvariantKahlerForm ω (t • η) := fun i ↦ by
  rw [map_smul, Pi.smul_apply, smul_eq_mul]; exact mul_pos ht (hη i)

/-- When $b_2(G/K) = 1$ (a unique black node), any two invariant Kähler forms are uniquely
homothetic by a strictly positive scalar. -/
theorem existsUnique_pos_smul_of_isInvariantKahlerForm_of_unique [Unique I_M]
    (ω : (I_M → ℝ) ≃ₗ[ℝ] Ω₂) {η₁ η₂ : Ω₂}
    (h₁ : IsInvariantKahlerForm ω η₁) (h₂ : IsInvariantKahlerForm ω η₂) :
    ∃! t : ℝ, 0 < t ∧ η₂ = t • η₁ := by
  let i₀ : I_M := default
  have hc₁ : 0 < ω.symm η₁ i₀ := h₁ i₀
  have hc₂ : 0 < ω.symm η₂ i₀ := h₂ i₀
  refine ⟨ω.symm η₂ i₀ / ω.symm η₁ i₀, ⟨div_pos hc₂ hc₁, ?_⟩, ?_⟩
  · apply ω.symm.injective; funext i
    rw [Subsingleton.elim i i₀, map_smul, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ (ne_of_gt hc₁)]
  · rintro t ⟨_, ht⟩
    have hval := congrFun (congrArg ω.symm ht) i₀
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hval
    exact (eq_div_iff (ne_of_gt hc₁)).mpr hval.symm

end TransgressionKahler

end PaperLib.LieAlgebra

/-! ### 4. Admissible leading principal minors and Hermitian Gram factorization -/

namespace PaperLib.Matrix

section LeadingPrincipalSubmatrix

variable {n k : ℕ} {α : Type*}

/-- The leading $k \times k$ principal submatrix of an $n \times n$ matrix $A$ for $k \le n$. -/
def leadingPrincipalSubmatrix (h : k ≤ n) (A : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin k) (Fin k) α :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

lemma leadingPrincipalSubmatrix_def (h : k ≤ n) (A : Matrix (Fin n) (Fin n) α) :
    leadingPrincipalSubmatrix h A = A.submatrix (Fin.castLE h) (Fin.castLE h) := by rfl

@[simp, grind =] lemma leadingPrincipalSubmatrix_apply (h : k ≤ n)
    (A : Matrix (Fin n) (Fin n) α) (i j : Fin k) :
    leadingPrincipalSubmatrix h A i j = A (Fin.castLE h i) (Fin.castLE h j) := by rfl

@[simp] lemma leadingPrincipalSubmatrix_one [Zero α] [One α] (h : k ≤ n) :
    leadingPrincipalSubmatrix h (1 : Matrix (Fin n) (Fin n) α) = 1 := by
  ext i j; simp [leadingPrincipalSubmatrix_apply, Matrix.one_apply, Fin.ext_iff]

@[simp] lemma leadingPrincipalSubmatrix_transpose (h : k ≤ n) (A : Matrix (Fin n) (Fin n) α) :
    leadingPrincipalSubmatrix h Aᵀ = (leadingPrincipalSubmatrix h A)ᵀ := by rfl

@[simp] lemma leadingPrincipalSubmatrix_conjTranspose [Star α] (h : k ≤ n)
    (A : Matrix (Fin n) (Fin n) α) :
    leadingPrincipalSubmatrix h Aᴴ = (leadingPrincipalSubmatrix h A)ᴴ := by rfl

end LeadingPrincipalSubmatrix

section AdmissiblePrincipalMinor

variable {n : ℕ} {R : Type*} [Semiring R]

/-- The $k$-th leading principal minor is admissible for a matrix set $K \subseteq M_n(R)$ if
every $A \in K$ preserves $\{v \in R^n \mid v_j = 0 \text{ for } j \ge k\}$ under right
multiplication $v \mapsto v A$. -/
def IsAdmissiblePrincipalMinor (k : ℕ) (K : Set (Matrix (Fin n) (Fin n) R)) : Prop :=
  ∀ A ∈ K, ∀ v : Fin n → R,
    (∀ j : Fin n, k ≤ j.val → v j = 0) → ∀ j : Fin n, k ≤ j.val → (v ᵥ* A) j = 0

@[grind =] lemma isAdmissiblePrincipalMinor_iff (k : ℕ)
    (K : Set (Matrix (Fin n) (Fin n) R)) :
    IsAdmissiblePrincipalMinor k K ↔
      ∀ A ∈ K, ∀ v : Fin n → R,
        (∀ j : Fin n, k ≤ j.val → v j = 0) → ∀ j : Fin n, k ≤ j.val → (v ᵥ* A) j = 0 := Iff.rfl

/-- Admissibility of the $k$-th principal minor for $K$ is equivalent to vanishing of the
upper-right block ($A_{ij} = 0$ for $i < k \le j$) for every $A \in K$. -/
theorem isAdmissiblePrincipalMinor_iff_upperRight_eq_zero (k : ℕ)
    (K : Set (Matrix (Fin n) (Fin n) R)) :
    IsAdmissiblePrincipalMinor k K ↔
      ∀ A ∈ K, ∀ i j : Fin n, i.val < k → k ≤ j.val → A i j = 0 := by
  classical
  constructor
  · intro hadm A hA i j hi hj
    have hv : ∀ r : Fin n, k ≤ r.val → (Pi.single i (1 : R) : Fin n → R) r = 0 := fun r hr ↦ by
      have hne : r ≠ i := fun h ↦ by omega
      simp [hne]
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hadm A hA (Pi.single i 1) hv j hj
  · intro hblk A hA v hv j hj
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.val < k
    · rw [hblk A hA r j hr hj, mul_zero]
    · rw [hv r (Nat.le_of_not_lt hr), zero_mul]

private lemma sum_castLE_eq_sum_of_eq_zero {k : ℕ} (h : k ≤ n) (f : Fin n → R)
    (hf : ∀ r : Fin n, k ≤ r.val → f r = 0) :
    ∑ r : Fin k, f (Fin.castLE h r) = ∑ r : Fin n, f r := by
  rw [← Finset.sum_image (f := f) (g := Fin.castLE h)
    (fun _ _ _ _ h' ↦ Fin.castLE_injective h h')]
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hf r ?_
  by_contra hlt; push Not at hlt
  exact hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- If the upper-right $k \times (n - k)$ block of $A$ vanishes, then the leading $k \times k$
submatrix of $A B$ is the product of the leading $k \times k$ submatrices. -/
theorem leadingPrincipalSubmatrix_mul_of_upperRight_eq_zero {k : ℕ} (h : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, i.val < k → k ≤ j.val → A i j = 0) :
    leadingPrincipalSubmatrix h (A * B) =
      leadingPrincipalSubmatrix h A * leadingPrincipalSubmatrix h B := by
  ext i j; simp only [leadingPrincipalSubmatrix_apply, Matrix.mul_apply]
  exact (sum_castLE_eq_sum_of_eq_zero h (fun r ↦ A (Fin.castLE h i) r * B r (Fin.castLE h j))
    fun r hr ↦ by rw [hA (Fin.castLE h i) r i.isLt hr, zero_mul]).symm

/-- If the lower-left $(n - k) \times k$ block of $B$ vanishes, then the leading $k \times k$
submatrix of $A B$ is the product of the leading $k \times k$ submatrices. -/
theorem leadingPrincipalSubmatrix_mul_of_lowerLeft_eq_zero {k : ℕ} (h : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) R}
    (hB : ∀ i j : Fin n, k ≤ i.val → j.val < k → B i j = 0) :
    leadingPrincipalSubmatrix h (A * B) =
      leadingPrincipalSubmatrix h A * leadingPrincipalSubmatrix h B := by
  ext i j; simp only [leadingPrincipalSubmatrix_apply, Matrix.mul_apply]
  exact (sum_castLE_eq_sum_of_eq_zero h (fun r ↦ A (Fin.castLE h i) r * B r (Fin.castLE h j))
    fun r hr ↦ by rw [hB r (Fin.castLE h j) hr j.isLt, mul_zero]).symm

end AdmissiblePrincipalMinor

section LeadingPrincipalMinor

variable {n k : ℕ} {R : Type*} [CommRing R]

/-- The leading $k$-th principal minor $\Delta_k(A) = \det(A_k)$ for $k \le n$. -/
def leadingPrincipalMinor (h : k ≤ n) (A : Matrix (Fin n) (Fin n) R) : R :=
  (leadingPrincipalSubmatrix h A).det

lemma leadingPrincipalMinor_def (h : k ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    leadingPrincipalMinor h A = (leadingPrincipalSubmatrix h A).det := by rfl

@[simp] lemma leadingPrincipalMinor_one (h : k ≤ n) :
    leadingPrincipalMinor h (1 : Matrix (Fin n) (Fin n) R) = 1 := by simp [leadingPrincipalMinor]

@[simp] lemma leadingPrincipalMinor_transpose (h : k ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    leadingPrincipalMinor h Aᵀ = leadingPrincipalMinor h A := by simp [leadingPrincipalMinor]

@[simp] lemma leadingPrincipalMinor_conjTranspose [StarRing R] (h : k ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    leadingPrincipalMinor h Aᴴ = star (leadingPrincipalMinor h A) := by
  simp [leadingPrincipalMinor, Matrix.det_conjTranspose]

/-- Block multiplicativity of leading principal minors when the left factor has vanishing
upper-right block. -/
theorem leadingPrincipalMinor_mul_of_upperRight_eq_zero (h : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, i.val < k → k ≤ j.val → A i j = 0) :
    leadingPrincipalMinor h (A * B) =
      leadingPrincipalMinor h A * leadingPrincipalMinor h B := by
  simp only [leadingPrincipalMinor, leadingPrincipalSubmatrix_mul_of_upperRight_eq_zero h hA,
    Matrix.det_mul]

/-- Block multiplicativity of leading principal minors when the right factor has vanishing
lower-left block. -/
theorem leadingPrincipalMinor_mul_of_lowerLeft_eq_zero (h : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) R}
    (hB : ∀ i j : Fin n, k ≤ i.val → j.val < k → B i j = 0) :
    leadingPrincipalMinor h (A * B) =
      leadingPrincipalMinor h A * leadingPrincipalMinor h B := by
  simp only [leadingPrincipalMinor, leadingPrincipalSubmatrix_mul_of_lowerLeft_eq_zero h hB,
    Matrix.det_mul]

/-- If $k$ is $K$-admissible and $A \in K$, then $\Delta_k(A B) = \Delta_k(A) \Delta_k(B)$. -/
theorem leadingPrincipalMinor_mul_of_isAdmissiblePrincipalMinor (h : k ≤ n)
    {K : Set (Matrix (Fin n) (Fin n) R)} (hadm : IsAdmissiblePrincipalMinor k K)
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ K) (B : Matrix (Fin n) (Fin n) R) :
    leadingPrincipalMinor h (A * B) =
      leadingPrincipalMinor h A * leadingPrincipalMinor h B :=
  leadingPrincipalMinor_mul_of_upperRight_eq_zero h
    ((isAdmissiblePrincipalMinor_iff_upperRight_eq_zero k K).mp hadm A hA)

/-- Hermitian Gram factorization for admissible principal minors: if $k$ is $K$-admissible and
$m^* \in K$, then $\Delta_k((g m)^* (g m)) = \Delta_k(m^*) \Delta_k(g^* g) \Delta_k(m)$. -/
theorem leadingPrincipalMinor_conjTranspose_mul_self_mul [StarRing R] (h : k ≤ n)
    {K : Set (Matrix (Fin n) (Fin n) R)} (hadm : IsAdmissiblePrincipalMinor k K)
    (g : Matrix (Fin n) (Fin n) R) {m : Matrix (Fin n) (Fin n) R} (hm : mᴴ ∈ K) :
    leadingPrincipalMinor h ((g * m)ᴴ * (g * m)) =
      leadingPrincipalMinor h mᴴ * leadingPrincipalMinor h (gᴴ * g) *
        leadingPrincipalMinor h m := by
  have hm_lower : ∀ i j : Fin n, k ≤ i.val → j.val < k → m i j = 0 := fun i j hi hj ↦ by
    simpa [Matrix.conjTranspose_apply] using
      (isAdmissiblePrincipalMinor_iff_upperRight_eq_zero k K).mp hadm mᴴ hm j i hj hi
  calc
    leadingPrincipalMinor h ((g * m)ᴴ * (g * m))
        = leadingPrincipalMinor h ((mᴴ * (gᴴ * g)) * m) := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ,
            ← Matrix.mul_assoc mᴴ]
    _ = leadingPrincipalMinor h (mᴴ * (gᴴ * g)) * leadingPrincipalMinor h m :=
          leadingPrincipalMinor_mul_of_lowerLeft_eq_zero h hm_lower
    _ = leadingPrincipalMinor h mᴴ * leadingPrincipalMinor h (gᴴ * g) *
          leadingPrincipalMinor h m := by
          rw [leadingPrincipalMinor_mul_of_isAdmissiblePrincipalMinor h hadm hm]

end LeadingPrincipalMinor

end PaperLib.Matrix

/-! ### 5. Non-vacuity and non-tautology witnesses -/

section Witnesses

namespace PaperLib.LieAlgebra

/-- Positive witness for `IsPositiveRootCoeff` on `Fin 2 → ℤ`. -/
private theorem exists_isPositiveRootCoeff : ∃ α : Fin 2 → ℤ, IsPositiveRootCoeff α :=
  ⟨simpleRootCoeff 0, isPositiveRootCoeff_simpleRootCoeff 0⟩

/-- Negative witness for `IsPositiveRootCoeff` on `Fin 2 → ℤ`. -/
private theorem exists_not_isPositiveRootCoeff : ∃ α : Fin 2 → ℤ, ¬ IsPositiveRootCoeff α :=
  ⟨0, not_isPositiveRootCoeff_zero⟩

/-- Positive witness for `IsNegativeRootCoeff` on `Fin 2 → ℤ`. -/
private theorem exists_isNegativeRootCoeff : ∃ α : Fin 2 → ℤ, IsNegativeRootCoeff α :=
  ⟨-simpleRootCoeff 0, (isNegativeRootCoeff_neg_iff _).mpr (isPositiveRootCoeff_simpleRootCoeff 0)⟩

/-- Negative witness for `IsNegativeRootCoeff` on `Fin 2 → ℤ`. -/
private theorem exists_not_isNegativeRootCoeff : ∃ α : Fin 2 → ℤ, ¬ IsNegativeRootCoeff α :=
  ⟨0, not_isNegativeRootCoeff_zero⟩

/-- Positive witness for `IsWhiteRoot` on `Fin 2 → ℤ` with black node `{0}`. -/
private theorem exists_isWhiteRoot :
    ∃ α : Fin 2 → ℤ, α ≠ 0 ∧ IsWhiteRoot ({0} : Finset (Fin 2)) α :=
  ⟨simpleRootCoeff 1, fun h ↦ by simpa using congrFun h 1, fun i hi ↦ by
    simp only [Finset.mem_singleton] at hi; subst hi; simp⟩

/-- Negative witness for `IsWhiteRoot` on `Fin 2 → ℤ` with black node `{0}`. -/
private theorem exists_not_isWhiteRoot : ∃ α : Fin 2 → ℤ, ¬ IsWhiteRoot ({0} : Finset (Fin 2)) α :=
  ⟨simpleRootCoeff 0, fun h ↦ by simpa using h 0 (Finset.mem_singleton_self 0)⟩

/-- Positive witness for `IsBlackRoot` on `Fin 2 → ℤ` with black node `{0}`. -/
private theorem exists_isBlackRoot : ∃ α : Fin 2 → ℤ, IsBlackRoot ({0} : Finset (Fin 2)) α :=
  ⟨simpleRootCoeff 0, (isBlackRoot_simpleRootCoeff_iff {0} 0).mpr (Finset.mem_singleton_self 0)⟩

/-- Negative witness for `IsBlackRoot` on `Fin 2 → ℤ` with black node `{0}`. -/
private theorem exists_not_isBlackRoot : ∃ α : Fin 2 → ℤ, ¬ IsBlackRoot ({0} : Finset (Fin 2)) α :=
  ⟨simpleRootCoeff 1, by simp [isBlackRoot_simpleRootCoeff_iff]⟩

/-- Positive witness for `IsMaximalClosedNonsymmetric` on `Fin 2 → ℤ`. -/
private theorem exists_isMaximalClosedNonsymmetric :
    ∃ (R_M R Q : Set (Fin 2 → ℤ)), Q.Nonempty ∧ IsMaximalClosedNonsymmetric R_M R Q := by
  let R : Set (Fin 2 → ℤ) := {simpleRootCoeff 0, -simpleRootCoeff 0}
  refine ⟨blackRootSet R {0}, R, posBlackRootSet R {0},
    ⟨simpleRootCoeff 0, (mem_posBlackRootSet R {0} _).mpr ⟨Set.mem_insert _ _,
      (isBlackRoot_simpleRootCoeff_iff {0} 0).mpr (Finset.mem_singleton_self 0),
      isPositiveRootCoeff_simpleRootCoeff 0⟩⟩,
    isMaximalClosedNonsymmetric_posBlackRootSet R {0} ?_ ?_⟩
  · rintro α (rfl | rfl)
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [neg_neg]; exact Set.mem_insert _ _
  · rintro α (rfl | rfl)
    · exact Or.inl (isPositiveRootCoeff_simpleRootCoeff 0)
    · exact Or.inr ((isNegativeRootCoeff_neg_iff _).mpr (isPositiveRootCoeff_simpleRootCoeff 0))

/-- Negative witness for `IsMaximalClosedNonsymmetric` on `Fin 2 → ℤ`. -/
private theorem exists_not_isMaximalClosedNonsymmetric :
    ∃ (R_M R Q : Set (Fin 2 → ℤ)), ¬ IsMaximalClosedNonsymmetric R_M R Q := by
  let R : Set (Fin 2 → ℤ) := {simpleRootCoeff 0, -simpleRootCoeff 0}
  exact ⟨R, R, R, fun hQ ↦ Set.disjoint_left.mp hQ.2.1 (Set.mem_insert _ _)
    (by rw [Set.mem_neg]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Positive witness for `IsFundamentalWeightSystem` on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_isFundamentalWeightSystem :
    ∃ (α β ϖ : Fin 1 → EuclideanSpace ℝ (Fin 2)), IsFundamentalWeightSystem α β ϖ :=
  ⟨fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 1 1,
    fun _ ↦ EuclideanSpace.single 0 (1 / 2),
    fun i j ↦ by
      rw [Subsingleton.elim i j, corootCoeff_def, EuclideanSpace.inner_single_right]; simp,
    fun _ _ ↦ by rw [EuclideanSpace.inner_single_right]; simp⟩

/-- Negative witness for `IsFundamentalWeightSystem` on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_not_isFundamentalWeightSystem :
    ∃ (α β ϖ : Fin 1 → EuclideanSpace ℝ (Fin 2)), ¬ IsFundamentalWeightSystem α β ϖ :=
  ⟨fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ EuclideanSpace.single 1 1, 0,
    fun h ↦ by have h0 := h.1 0 0; simp at h0⟩

/-- Positive witness for `IsInvariantKahlerCoeff` and `IsInvariantKahlerForm` on `Fin 2 → ℝ`. -/
private theorem exists_isInvariantKahlerForm :
    ∃ η : Fin 2 → ℝ, IsInvariantKahlerForm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) η :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- Negative witness for `IsInvariantKahlerCoeff` and `IsInvariantKahlerForm` on `Fin 2 → ℝ`. -/
private theorem exists_not_isInvariantKahlerForm :
    ∃ η : Fin 2 → ℝ, ¬ IsInvariantKahlerForm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) η :=
  ⟨0, fun h ↦ lt_irrefl (0 : ℝ) (h 0)⟩

end PaperLib.LieAlgebra

namespace PaperLib.Matrix

/-- Positive witness for `IsAdmissiblePrincipalMinor` on $2 \times 2$ integer matrices. -/
private theorem exists_isAdmissiblePrincipalMinor :
    ∃ K : Set (Matrix (Fin 2) (Fin 2) ℤ), K.Nonempty ∧ IsAdmissiblePrincipalMinor 1 K := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i.val < 1 ∧ 1 ≤ j.val then 0 else 1
  refine ⟨{A}, Set.singleton_nonempty A,
    (isAdmissiblePrincipalMinor_iff_upperRight_eq_zero _ _).mpr ?_⟩
  rintro B rfl i j hi hj
  simp only [A, Matrix.of_apply, hi, hj, and_self, ↓reduceIte]

/-- Negative witness for `IsAdmissiblePrincipalMinor` on $2 \times 2$ integer matrices. -/
private theorem exists_not_isAdmissiblePrincipalMinor :
    ∃ K : Set (Matrix (Fin 2) (Fin 2) ℤ), ¬ IsAdmissiblePrincipalMinor 1 K := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ ↦ (1 : ℤ)
  refine ⟨{A}, fun h ↦ ?_⟩
  have h01 := (isAdmissiblePrincipalMinor_iff_upperRight_eq_zero _ _).mp h A rfl 0 1
    (by decide) (by decide)
  simp [A] at h01

end PaperLib.Matrix

end Witnesses
