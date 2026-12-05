module

public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# Zero and Multiplicity Estimates on Products of Additive and Multiplicative Groups

This module formalizes invariant differential operators, character lattices, and multiplicity
estimates on commutative algebraic groups of the form `G_a × G_m^n`:

1. **Invariant differential operators**: The additive derivation `∂/∂X₀` on `G_a`, the Euler
   derivations `Xᵢ ∂/∂Xᵢ` on `G_m^n`, directional derivations along a tangent vector `w` (in
   particular along the tangent space of a linear form `Λ = ∑ bᵢ zᵢ`), their pairwise
   commutativity, translation invariance under the group action, and multidegree preservation.
2. **Character lattices and algebraic subgroups**: Multiplicative characters `χ_m(α) = ∏ αᵢ^{mᵢ}`,
   algebraic subgroups cut out by character lattices, and avoidance of proper algebraic subgroups
   up to a multidegree bound `D`.
3. **Algebraic multiplicity and subgroup zero estimates**: Purely algebraic annihilation bounds
   over any field of characteristic zero, bounding both the order of vanishing at a single point
   along a non-degenerate tangent vector (`single_point_multiplicity_estimate`) and the number of
   zeros along a cyclic subgroup avoiding proper algebraic subgroups (`subgroup_zero_estimate`).
4. **Joint subgroup-multiplicity estimate**: Via Rolle's theorem on real exponential polynomials,
   a joint bound `S * T < (D₀ + 1) * ∏ (Dᵢ + 1)` on `S` subgroup points with multiplicity `T`
   (`subgroup_multiplicity_estimate_real`).
5. **Liouville lower bounds**: Combining the zero and multiplicity estimates with the Weil height
   and Liouville inequality from `WeilHeightSiegel`.
-/

@[expose] public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate

open MvPolynomial Polynomial
open scoped BigOperators

/-! ## Section 1: Coordinate Ring of `G_a × G_m^n` and Group Translations -/

/-- The coordinate ring `R[X₀, X₁, ..., Xₙ]` of the commutative algebraic group `G_a × G_m^n`,
indexed by `Option (Fin n)` where `none` is the additive coordinate on `G_a` and `some i` is the
`i`-th multiplicative coordinate on `G_m^n`. -/
abbrev GroupPoly (n : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (Option (Fin n)) R

/-- Evaluation of a polynomial on `G_a × G_m^n` at a point `(p₀, α₁, ..., αₙ)`. -/
def evalPoint {n : ℕ} {R : Type*} [CommSemiring R]
    (p₀ : R) (α : Fin n → R) (P : GroupPoly n R) : R :=
  MvPolynomial.eval (fun x => match x with | none => p₀ | some i => α i) P

/-- Translation automorphism on `R[X₀, X₁, ..., Xₙ]` induced by `(t, α) ∈ G_a × G_m^n`:
`X₀ ↦ X₀ + t` and `Xᵢ ↦ αᵢ Xᵢ`. -/
noncomputable def groupTranslate {n : ℕ} {R : Type*} [CommSemiring R]
    (t : R) (α : Fin n → R) : GroupPoly n R →ₐ[R] GroupPoly n R :=
  MvPolynomial.aeval (fun x => match x with
    | none => MvPolynomial.X none + MvPolynomial.C t
    | some i => MvPolynomial.C (α i) * MvPolynomial.X (some i))

@[simp]
lemma evalPoint_C {n : ℕ} {R : Type*} [CommSemiring R]
    (p₀ : R) (α : Fin n → R) (c : R) :
    evalPoint p₀ α (MvPolynomial.C c) = c := by
  simp [evalPoint]

@[simp]
lemma evalPoint_X_none {n : ℕ} {R : Type*} [CommSemiring R]
    (p₀ : R) (α : Fin n → R) :
    evalPoint p₀ α (MvPolynomial.X none) = p₀ := by
  simp [evalPoint]

@[simp]
lemma evalPoint_X_some {n : ℕ} {R : Type*} [CommSemiring R]
    (p₀ : R) (α : Fin n → R) (i : Fin n) :
    evalPoint p₀ α (MvPolynomial.X (some i)) = α i := by
  simp [evalPoint]

/-- Evaluating a translated polynomial at `(p₀, β)` equals evaluating the original polynomial at
the group product `(p₀ + t, α · β)`. -/
lemma evalPoint_groupTranslate {n : ℕ} {R : Type*} [CommSemiring R]
    (t p₀ : R) (α β : Fin n → R) (P : GroupPoly n R) :
    evalPoint p₀ β (groupTranslate t α P) =
      evalPoint (p₀ + t) (fun i => α i * β i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalPoint, groupTranslate]
  | add p q hp hq =>
    simp only [evalPoint, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p x hp =>
    simp only [evalPoint, groupTranslate, map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    cases x <;> simp

/-- Composition of group translations corresponds to the group law on `G_a × G_m^n`. -/
lemma groupTranslate_comp {n : ℕ} {R : Type*} [CommSemiring R]
    (t₁ t₂ : R) (α₁ α₂ : Fin n → R) (P : GroupPoly n R) :
    groupTranslate t₁ α₁ (groupTranslate t₂ α₂ P) =
      groupTranslate (t₁ + t₂) (fun i => α₁ i * α₂ i) P := by
  have h : (groupTranslate t₁ α₁).comp (groupTranslate t₂ α₂) =
      groupTranslate (t₁ + t₂) (fun i => α₁ i * α₂ i) := by
    apply MvPolynomial.algHom_ext
    intro x
    cases x with
    | none =>
      simp [groupTranslate]
      ring
    | some i =>
      simp [groupTranslate]
      ring
  exact AlgHom.congr_fun h P

/-- Translation by the identity element `(0, 1, ..., 1)` is the identity map. -/
lemma groupTranslate_zero_one {n : ℕ} {R : Type*} [CommSemiring R]
    (P : GroupPoly n R) :
    groupTranslate (0 : R) (fun _ => (1 : R)) P = P := by
  have h : groupTranslate (0 : R) (fun _ => (1 : R)) = AlgHom.id R (GroupPoly n R) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i) <;> simp [groupTranslate]
  exact AlgHom.congr_fun h P

/-! ## Section 2: Invariant Differential Operators along a Tangent Space -/

/-- The invariant derivation `∂/∂X₀` on the additive factor `G_a`. -/
noncomputable def addDeriv {n : ℕ} {R : Type*} [CommRing R] :
    Derivation R (GroupPoly n R) (GroupPoly n R) :=
  MvPolynomial.pderiv none

/-- The `i`-th Euler (logarithmic) derivation `Xᵢ ∂/∂Xᵢ` on the multiplicative factor `G_m^n`. -/
noncomputable def eulerDeriv {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    Derivation R (GroupPoly n R) (GroupPoly n R) :=
  (MvPolynomial.X (some i) : GroupPoly n R) • MvPolynomial.pderiv (some i)

/-- The invariant directional derivation `w₀ ∂/∂X₀ + ∑ wᵢ Xᵢ ∂/∂Xᵢ` along a tangent vector
`(w₀, w₁, ..., wₙ) ∈ Lie(G_a × G_m^n)`. -/
noncomputable def tangentDeriv {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) :
    Derivation R (GroupPoly n R) (GroupPoly n R) :=
  (MvPolynomial.C w₀ : GroupPoly n R) • addDeriv +
    ∑ i : Fin n, (MvPolynomial.C (w i) : GroupPoly n R) • eulerDeriv i

/-- Basis tangent derivation `bₖ Xⱼ ∂/∂Xⱼ - bⱼ Xₖ ∂/∂Xₖ` lying in the kernel hyperplane of a
linear form `Λ(z) = ∑ bᵢ zᵢ`. -/
noncomputable def linearFormDeriv {n : ℕ} {R : Type*} [CommRing R]
    (b : Fin n → R) (j k : Fin n) :
    Derivation R (GroupPoly n R) (GroupPoly n R) :=
  (MvPolynomial.C (b k) : GroupPoly n R) • eulerDeriv j -
    (MvPolynomial.C (b j) : GroupPoly n R) • eulerDeriv k

/-- Action of the Euler derivation `Xᵢ ∂/∂Xᵢ` on a monomial: it scales by the `i`-th exponent. -/
lemma eulerDeriv_monomial {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (e : Option (Fin n) →₀ ℕ) (c : R) :
    eulerDeriv i (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e ((e (some i) : R) * c) := by
  simp only [eulerDeriv, smul_apply, smul_eq_mul, MvPolynomial.pderiv_monomial]
  by_cases h : e (some i) = 0
  · simp [h]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    refine congrArg₂ (fun s a => MvPolynomial.monomial s a) ?_ (by ring)
    ext x
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hx
    · subst hx
      omega
    · omega

/-- Action of the additive derivation `∂/∂X₀` on a monomial. -/
lemma addDeriv_monomial {n : ℕ} {R : Type*} [CommRing R]
    (e : Option (Fin n) →₀ ℕ) (c : R) :
    addDeriv (MvPolynomial.monomial e c) =
      if e none = 0 then 0
      else MvPolynomial.monomial (e - Finsupp.single none 1) ((e none : R) * c) := by
  rw [addDeriv, MvPolynomial.pderiv_monomial]
  split_ifs with h
  · simp [h]
  · congr 1
    ring

/-- Euler derivations pairwise commute. -/
lemma eulerDeriv_comm {n : ℕ} {R : Type*} [CommRing R]
    (i j : Fin n) (P : GroupPoly n R) :
    eulerDeriv i (eulerDeriv j P) = eulerDeriv j (eulerDeriv i P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    simp only [eulerDeriv_monomial]
    congr 1
    ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

/-- The additive derivation commutes with every Euler derivation. -/
lemma addDeriv_eulerDeriv_comm {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (P : GroupPoly n R) :
    addDeriv (eulerDeriv i P) = eulerDeriv i (addDeriv P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [eulerDeriv_monomial, addDeriv_monomial, addDeriv_monomial]
    split_ifs with h
    · simp
    · rw [eulerDeriv_monomial]
      congr 1
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, tsub_zero]
      ring
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- Any two invariant directional derivations on `G_a × G_m^n` commute. -/
lemma tangentDeriv_comm {n : ℕ} {R : Type*} [CommRing R]
    (w₀ v₀ : R) (w v : Fin n → R) (P : GroupPoly n R) :
    tangentDeriv w₀ w (tangentDeriv v₀ v P) =
      tangentDeriv v₀ v (tangentDeriv w₀ w P) := by
  have hC : ∀ (D : Derivation R (GroupPoly n R) (GroupPoly n R)) (c : R) (Q : GroupPoly n R),
      D (MvPolynomial.C c * Q) = MvPolynomial.C c * D Q := by
    intro D c Q
    rw [D.leibniz, show MvPolynomial.C c = algebraMap R (GroupPoly n R) c from rfl,
      D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  suffices
      MvPolynomial.C w₀ * (MvPolynomial.C v₀ * addDeriv (addDeriv P)) +
        ∑ x, MvPolynomial.C w₀ * (MvPolynomial.C (v x) * eulerDeriv x (addDeriv P)) +
        (∑ x, MvPolynomial.C (w x) * (MvPolynomial.C v₀ * eulerDeriv x (addDeriv P)) +
          ∑ x, ∑ y,
            MvPolynomial.C (w x) * (MvPolynomial.C (v y) * eulerDeriv x (eulerDeriv y P))) =
      MvPolynomial.C v₀ * (MvPolynomial.C w₀ * addDeriv (addDeriv P)) +
        ∑ x, MvPolynomial.C v₀ * (MvPolynomial.C (w x) * eulerDeriv x (addDeriv P)) +
        (∑ x, MvPolynomial.C (v x) * (MvPolynomial.C w₀ * eulerDeriv x (addDeriv P)) +
          ∑ x, ∑ y,
            MvPolynomial.C (v x) * (MvPolynomial.C (w y) * eulerDeriv x (eulerDeriv y P))) by
    simpa [tangentDeriv, hC, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      addDeriv_eulerDeriv_comm] using this
  have h1 : MvPolynomial.C w₀ * (MvPolynomial.C v₀ * addDeriv (addDeriv P)) =
      MvPolynomial.C v₀ * (MvPolynomial.C w₀ * addDeriv (addDeriv P)) := by
    ring
  have h2 : ∑ x, MvPolynomial.C w₀ * (MvPolynomial.C (v x) * eulerDeriv x (addDeriv P)) =
      ∑ x, MvPolynomial.C (v x) * (MvPolynomial.C w₀ * eulerDeriv x (addDeriv P)) :=
    Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ x, MvPolynomial.C (w x) * (MvPolynomial.C v₀ * eulerDeriv x (addDeriv P)) =
      ∑ x, MvPolynomial.C v₀ * (MvPolynomial.C (w x) * eulerDeriv x (addDeriv P)) :=
    Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ x, ∑ y,
      MvPolynomial.C (w x) * (MvPolynomial.C (v y) * eulerDeriv x (eulerDeriv y P)) =
      ∑ x, ∑ y, MvPolynomial.C (v x) * (MvPolynomial.C (w y) * eulerDeriv x (eulerDeriv y P)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eulerDeriv_comm]
    ring
  rw [h1, h2, h3, h4]
  abel

/-- The additive derivation is invariant under group translation. -/
lemma addDeriv_groupTranslate {n : ℕ} {R : Type*} [CommRing R]
    (t : R) (α : Fin n → R) (P : GroupPoly n R) :
    addDeriv (groupTranslate t α P) = groupTranslate t α (addDeriv P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [addDeriv, groupTranslate]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hp]
    cases x with
    | none =>
      simp [addDeriv, groupTranslate]
    | some i =>
      simp [addDeriv, groupTranslate, Derivation.leibniz, smul_eq_mul]

/-- Every Euler derivation is invariant under group translation. -/
lemma eulerDeriv_groupTranslate {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (t : R) (α : Fin n → R) (P : GroupPoly n R) :
    eulerDeriv i (groupTranslate t α P) = groupTranslate t α (eulerDeriv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [eulerDeriv, groupTranslate]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p x hp =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, hp]
    congr 1
    congr 1
    cases x with
    | none =>
      simp [eulerDeriv, groupTranslate, MvPolynomial.pderiv_X]
    | some j =>
      by_cases hij : i = j
      · subst hij
        simp [eulerDeriv, groupTranslate, MvPolynomial.pderiv_X]
        ring
      · simp [eulerDeriv, groupTranslate, MvPolynomial.pderiv_X, Ne.symm hij]

/-- Every directional tangent derivation is invariant under group translation. -/
lemma tangentDeriv_groupTranslate {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (t : R) (α : Fin n → R) (P : GroupPoly n R) :
    tangentDeriv w₀ w (groupTranslate t α P) =
      groupTranslate t α (tangentDeriv w₀ w P) := by
  have hC : ∀ c : R, groupTranslate t α (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
    simp [groupTranslate, MvPolynomial.algebraMap_eq]
  simp [tangentDeriv, map_add, map_sum, map_mul, hC,
    addDeriv_groupTranslate, eulerDeriv_groupTranslate]

/-- Iterated directional tangent derivations commute with group translation. -/
lemma iterate_tangentDeriv_groupTranslate {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (t : R) (α : Fin n → R) (k : ℕ) (P : GroupPoly n R) :
    (tangentDeriv w₀ w)^[k] (groupTranslate t α P) =
      groupTranslate t α ((tangentDeriv w₀ w)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, tangentDeriv_groupTranslate]

/-- The additive derivation does not increase any partial degree. -/
lemma degreeOf_addDeriv_le {n : ℕ} {R : Type*} [CommRing R]
    (x : Option (Fin n)) (P : GroupPoly n R) :
    (addDeriv P).degreeOf x ≤ P.degreeOf x := by
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum] at hm
  have ⟨e, he, hme⟩ :
      ∃ e ∈ P.support,
        (addDeriv (MvPolynomial.monomial e (P.coeff e))).coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (Finset.sum_eq_zero h)
  rw [addDeriv_monomial] at hme
  split_ifs at hme with h0
  · simp at hme
  · rw [MvPolynomial.coeff_monomial] at hme
    split_ifs at hme with hmeq
    · rw [← hmeq, Finsupp.tsub_apply]
      calc e x - (Finsupp.single none 1) x
          ≤ e x := Nat.sub_le _ _
        _ ≤ P.degreeOf x := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s => s x) he
    · exact (hme rfl).elim

/-- An Euler derivation does not increase any partial degree. -/
lemma degreeOf_eulerDeriv_le {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (x : Option (Fin n)) (P : GroupPoly n R) :
    (eulerDeriv i P).degreeOf x ≤ P.degreeOf x := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_mono
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  by_contra hnot
  apply hm
  rw [P.as_sum, map_sum]
  simp only [eulerDeriv_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with h
  · subst h; exact absurd he hnot
  · rfl

/-- A directional tangent derivation does not increase any partial degree. -/
lemma degreeOf_tangentDeriv_le {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (x : Option (Fin n)) (P : GroupPoly n R) :
    (tangentDeriv w₀ w P).degreeOf x ≤ P.degreeOf x := by
  have hsum : ∀ s : Finset (Fin n),
      (∑ i ∈ s, (MvPolynomial.C (w i) : GroupPoly n R) • eulerDeriv i) P =
        ∑ i ∈ s, MvPolynomial.C (w i) * eulerDeriv i P := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  rw [tangentDeriv, add_apply, smul_apply, smul_eq_mul, hsum]
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_addDeriv_le x P)
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_eulerDeriv_le i x P)

/-! ## Section 3: Vanishing Order, Multidegree Boxes, and Coefficient Polynomials -/

/-- A polynomial `P` vanishes to order at least `T` along the tangent vector `(w₀, w)` at
`(p₀, α)` if `(D_w^k P)(p₀, α) = 0` for all `0 ≤ k < T`. -/
def VanishesToOrder {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (p₀ : R) (α : Fin n → R) (T : ℕ) (P : GroupPoly n R) : Prop :=
  ∀ k < T, evalPoint p₀ α ((tangentDeriv w₀ w)^[k] P) = 0

/-- Vanishing to order `T` is preserved by group translation. -/
lemma vanishesToOrder_groupTranslate_iff {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (t p₀ : R) (α β : Fin n → R) (T : ℕ) (P : GroupPoly n R) :
    VanishesToOrder w₀ w p₀ β T (groupTranslate t α P) ↔
      VanishesToOrder w₀ w (p₀ + t) (fun i => α i * β i) T P := by
  simp only [VanishesToOrder, iterate_tangentDeriv_groupTranslate, evalPoint_groupTranslate]

/-- The finite box `∏ i, {0, ..., D i}` of multiplicative multi-indices bounded by `D`. -/
def degreeBox {n : ℕ} (D : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (D i + 1))

/-- The cardinality of the multidegree box is `∏ i, (D i + 1)`. -/
lemma card_degreeBox {n : ℕ} (D : Fin n → ℕ) :
    (degreeBox D).card = ∏ i : Fin n, (D i + 1) := by
  simp [degreeBox, Fintype.card_piFinset]

/-- Construct an exponent multi-index on `Option (Fin n)` from an additive degree `k` and a
multiplicative exponent vector `e : Fin n → ℕ`. -/
noncomputable def mkExp {n : ℕ} (k : ℕ) (e : Fin n → ℕ) : Option (Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => match x with | none => k | some i => e i)

/-- The univariate polynomial coefficient `P_e(X₀) ∈ R[X₀]` of the multiplicative monomial `X^e`
in `P ∈ R[X₀, X₁, ..., Xₙ]`. -/
noncomputable def coeffPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (P : GroupPoly n R) (e : Fin n → ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (P.degreeOf none + 1),
    Polynomial.monomial k (P.coeff (mkExp k e))

/-- The `k`-th coefficient of `coeffPoly P e` is the `(k, e)`-coefficient of `P`. -/
lemma coeff_coeffPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (P : GroupPoly n R) (e : Fin n → ℕ) (k : ℕ) :
    (coeffPoly P e).coeff k = P.coeff (mkExp k e) := by
  simp only [coeffPoly]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial R),
      (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  rw [hsum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    by_contra h
    have hmem : mkExp k e ∈ P.support := MvPolynomial.mem_support_iff.mpr h
    have hle : (mkExp k e) none ≤ P.degreeOf none := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Option (Fin n) →₀ ℕ => s none) hmem
    have hval : (mkExp k e) none = k := by simp [mkExp]
    omega

/-- Each coefficient polynomial `P_e(X₀)` has degree at most `deg_{X₀}(P)`. -/
lemma natDegree_coeffPoly_le {n : ℕ} {R : Type*} [CommSemiring R]
    (P : GroupPoly n R) (e : Fin n → ℕ) :
    (coeffPoly P e).natDegree ≤ P.degreeOf none := by
  rw [coeffPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- A polynomial of multiplicative multidegree `≤ D` vanishes identically iff all its coefficient
polynomials `P_e` for `e ∈ degreeBox D` vanish. -/
lemma coeffPoly_eq_zero_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Fin n → ℕ} {P : GroupPoly n R}
    (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i) :
    P = 0 ↔ ∀ e ∈ degreeBox D, coeffPoly P e = 0 := by
  constructor
  · rintro rfl e _
    ext k
    simp [coeff_coeffPoly]
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [AddMonoidAlgebra.coeff_zero]
    let e : Fin n → ℕ := fun i => m (some i)
    by_cases he : e ∈ degreeBox D
    · have hmk : mkExp (m none) e = m := by
        ext x
        cases x <;> simp [mkExp, e]
      rw [← hmk, ← coeff_coeffPoly, h e he]
      simp
    · simp only [degreeBox, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at he
      rcases he with ⟨i, hi⟩
      change D i + 1 ≤ m (some i) at hi
      by_contra hne
      have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : m (some i) ≤ P.degreeOf (some i) := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Option (Fin n) →₀ ℕ => s (some i)) hmem
      have := hD i
      omega

/-- Decomposition of `evalPoint p₀ α P` into a sum over the multidegree box `degreeBox D`. -/
lemma evalPoint_eq_sum_coeffPoly {n : ℕ} {R : Type*} [CommSemiring R]
    {D : Fin n → ℕ} {P : GroupPoly n R}
    (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i) (p₀ : R) (α : Fin n → R) :
    evalPoint p₀ α P =
      ∑ e ∈ degreeBox D, (coeffPoly P e).eval p₀ * ∏ i : Fin n, (α i) ^ (e i) := by
  have hP : P = ∑ e ∈ degreeBox D, ∑ k ∈ Finset.range (P.degreeOf none + 1),
      MvPolynomial.monomial (mkExp k e) (P.coeff (mkExp k e)) := by
    ext d
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hc : P.coeff d = 0
    · rw [hc]
      symm
      apply Finset.sum_eq_zero
      intro e _
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with heq
      · rw [heq, hc]
      · rfl
    · have hd : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
      have h0 : d none ∈ Finset.range (P.degreeOf none + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff, MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m => m none) hd
      have h1 : (fun i => d (some i)) ∈ degreeBox D := by
        simp only [degreeBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        intro i
        refine le_trans ?_ (hD i)
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m => m (some i)) hd
      rw [Finset.sum_eq_single (fun i => d (some i))]
      · rw [Finset.sum_eq_single (d none)]
        · have hmk : mkExp (d none) (fun i => d (some i)) = d := by
            ext x
            cases x <;> simp [mkExp]
          simp [hmk]
        · intro k _ hk
          rw [ite_eq_right]
          intro heq
          apply hk
          have := congr_arg (fun f => f none) heq
          simpa [mkExp] using this
        · intro h
          exact absurd h0 h
      · intro e _ he
        apply Finset.sum_eq_zero
        intro k _
        rw [ite_eq_right]
        intro heq
        apply he
        ext i
        have := congr_arg (fun f => f (some i)) heq
        simpa [mkExp] using this
      · intro h
        exact absurd h1 h
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial R),
      Polynomial.eval p₀ (∑ k ∈ s, f k) = ∑ k ∈ s, Polynomial.eval p₀ (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Polynomial.eval_add, ih, Finset.sum_cons]
  conv_lhs => rw [hP]
  simp only [evalPoint, map_sum, MvPolynomial.eval_monomial, coeffPoly, heval_sum,
    Polynomial.eval_monomial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp [mkExp, mul_assoc]

/-- The univariate shifted differential operator `L_{w₀, λ}(Q) = w₀ Q' + λ Q` on `R[X]`. -/
noncomputable def shiftDeriv {R : Type*} [CommRing R] (w₀ lam : R) :
    Polynomial R →ₗ[R] Polynomial R where
  toFun Q := Polynomial.C w₀ * Polynomial.derivative Q + Polynomial.C lam * Q
  map_add' Q₁ Q₂ := by simp [mul_add]; ring
  map_smul' r Q := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul,
        Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    ring

/-- The directional derivation `D_w` acts diagonally on the coefficient polynomials `P_e(X₀)`
via `shiftDeriv w₀ (∑ wᵢ eᵢ)`. -/
lemma coeffPoly_tangentDeriv {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (P : GroupPoly n R) (e : Fin n → ℕ) :
    coeffPoly (tangentDeriv w₀ w P) e =
      shiftDeriv w₀ (∑ i : Fin n, w i * (e i : R)) (coeffPoly P e) := by
  ext k
  rw [coeff_coeffPoly]
  simp only [shiftDeriv, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_derivative, coeff_coeffPoly]
  have hsum : (∑ i : Fin n, (MvPolynomial.C (w i) : GroupPoly n R) • eulerDeriv i) P =
      ∑ i : Fin n, MvPolynomial.C (w i) * eulerDeriv i P := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have h_add : ∀ Q : GroupPoly n R,
      (addDeriv Q).coeff (mkExp k e) = Q.coeff (mkExp (k + 1) e) * (k + 1 : R) := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [addDeriv_monomial]
      split_ifs with hd
      · simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exfalso
          have h1 := congrArg (fun f => f none) h
          simp [mkExp] at h1
          omega
        · simp
      · simp only [MvPolynomial.coeff_monomial]
        have hiff : d - Finsupp.single none 1 = mkExp k e ↔ d = mkExp (k + 1) e := by
          constructor
          · intro h
            ext x
            have hx := congrArg (fun f => f x) h
            cases x with
            | none =>
              simp [mkExp] at hx ⊢
              omega
            | some i =>
              simp only [Finsupp.coe_tsub, Pi.sub_apply, ne_eq, reduceCtorEq, not_false_eq_true,
                  Finsupp.single_eq_of_ne, tsub_zero, mkExp,
                  Finsupp.equivFunOnFinite_symm_apply_apply] at hx ⊢
              exact hx
          · intro h
            subst h
            ext x
            cases x with
            | none => simp [mkExp]
            | some i => simp [mkExp]
        simp only [hiff]
        split_ifs with h
        · subst h
          simp [mkExp]
          ring
        · ring
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
      ring
  have h_euler : ∀ (i : Fin n) (Q : GroupPoly n R),
      (eulerDeriv i Q).coeff (mkExp k e) = (e i : R) * Q.coeff (mkExp k e) := by
    intro i Q
    induction Q using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [eulerDeriv_monomial]
      simp only [MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h
        simp [mkExp]
      · ring
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
      ring
  simp only [tangentDeriv, add_apply, smul_apply, smul_eq_mul, hsum,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  rw [h_add P]
  simp only [h_euler]
  rw [Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Iterated action of `D_w` on the coefficient polynomials `P_e(X₀)`. -/
lemma coeffPoly_iterate_tangentDeriv {n : ℕ} {R : Type*} [CommRing R]
    (w₀ : R) (w : Fin n → R) (k : ℕ) (P : GroupPoly n R) (e : Fin n → ℕ) :
    coeffPoly ((tangentDeriv w₀ w)^[k] P) e =
      (shiftDeriv w₀ (∑ i : Fin n, w i * (e i : R)))^[k] (coeffPoly P e) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [coeffPoly_tangentDeriv, ih]

/-- Evaluation formula for `(D_w^k P)(p₀, α)` in terms of `shiftDeriv` on `coeffPoly P e`. -/
lemma evalPoint_iterate_tangentDeriv {n : ℕ} {R : Type*} [CommRing R]
    {D : Fin n → ℕ} {P : GroupPoly n R}
    (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (w₀ : R) (w : Fin n → R) (p₀ : R) (α : Fin n → R) (k : ℕ) :
    evalPoint p₀ α ((tangentDeriv w₀ w)^[k] P) =
      ∑ e ∈ degreeBox D,
        ((shiftDeriv w₀ (∑ i : Fin n, w i * (e i : R)))^[k] (coeffPoly P e)).eval p₀ *
          ∏ i : Fin n, (α i) ^ (e i) := by
  have hdeg : ∀ m (i : Fin n), ((tangentDeriv w₀ w)^[m] P).degreeOf (some i) ≤ D i := by
    intro m
    induction m with
    | zero => exact hD
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact le_trans (degreeOf_tangentDeriv_le w₀ w (some i) _) (ih i)
  rw [evalPoint_eq_sum_coeffPoly (hdeg k)]
  simp only [coeffPoly_iterate_tangentDeriv]

/-! ## Section 4: Character Lattices and Proper Algebraic Subgroups of `G_m^n` -/

/-- Evaluation of the multiplicative character `χ_m(α) = ∏ αᵢ^{mᵢ}` on `(Kˣ)^n`. -/
def charEval {n : ℕ} {K : Type*} [Field K] (α : Fin n → K) (m : Fin n → ℤ) : K :=
  ∏ i : Fin n, (α i) ^ (m i)

/-- The algebraic subgroup of `G_m^n(K)` cut out by a lattice `Λ ≤ ℤⁿ` of characters. -/
def algSubgroupOfLattice {n : ℕ} {K : Type*} [Field K]
    (Λ : AddSubgroup (Fin n → ℤ)) : Set (Fin n → K) :=
  {α | (∀ i, α i ≠ 0) ∧ ∀ m ∈ Λ, charEval α m = 1}

/-- A point `α ∈ (Kˣ)^n` avoids proper algebraic subgroups of `G_m^n` up to multidegree `D` if
no nontrivial character `m` with `|mᵢ| ≤ Dᵢ` satisfies `∏ αᵢ^{mᵢ} = 1`. -/
def AvoidsProperSubgroups {n : ℕ} {K : Type*} [Field K]
    (D : Fin n → ℕ) (α : Fin n → K) : Prop :=
  ∀ m : Fin n → ℤ, (∀ i, |m i| ≤ (D i : ℤ)) → charEval α m = 1 → m = 0

/-- A multiplicative tangent vector `w ∈ Kⁿ` avoids proper rational hyperplanes up to multidegree
`D` if no nontrivial `m ∈ ℤⁿ` with `|mᵢ| ≤ Dᵢ` satisfies `∑ mᵢ wᵢ = 0`. -/
def TangentAvoidsHyperplanes {n : ℕ} {K : Type*} [Field K]
    (D : Fin n → ℕ) (w : Fin n → K) : Prop :=
  ∀ m : Fin n → ℤ, (∀ i, |m i| ≤ (D i : ℤ)) → (∑ i : Fin n, (m i : K) * w i) = 0 → m = 0

/-- Avoiding proper algebraic subgroups up to `D` implies that the monomial evaluation map
`e ↦ ∏ αᵢ^{eᵢ}` is injective on `degreeBox D`. -/
lemma monomial_eval_injOn_of_avoidsProperSubgroups {n : ℕ} {K : Type*} [Field K]
    {D : Fin n → ℕ} {α : Fin n → K} (hα : ∀ i, α i ≠ 0)
    (hAvoid : AvoidsProperSubgroups D α) :
    Set.InjOn (fun e : Fin n → ℕ => ∏ i : Fin n, (α i) ^ (e i)) (degreeBox D) := by
  intro e₁ he₁ e₂ he₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, degreeBox, Fintype.mem_piFinset, Finset.mem_range] at he₁ he₂
  let m : Fin n → ℤ := fun i => (e₁ i : ℤ) - (e₂ i : ℤ)
  have hm_le : ∀ i, |m i| ≤ (D i : ℤ) := by
    intro i
    have h1 := he₁ i
    have h2 := he₂ i
    simp only [m, abs_le]
    omega
  have hm_char : charEval α m = 1 := by
    simp only [charEval, m]
    have hprod : ∏ i : Fin n, α i ^ ((e₁ i : ℤ) - (e₂ i : ℤ)) =
        (∏ i : Fin n, α i ^ e₁ i) / (∏ i : Fin n, α i ^ e₂ i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hα i), zpow_natCast, zpow_natCast]
    rw [hprod, heq, div_self]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero (e₂ i) (hα i)
  have hm0 : m = 0 := hAvoid m hm_le hm_char
  funext i
  have hi : m i = 0 := congr_fun hm0 i
  simp only [m] at hi
  omega

/-- Avoiding proper tangent hyperplanes up to `D` implies that the frequency map
`e ↦ ∑ wᵢ eᵢ` is injective on `degreeBox D`. -/
lemma linearForm_injOn_of_tangentAvoidsHyperplanes {n : ℕ} {K : Type*} [Field K]
    {D : Fin n → ℕ} {w : Fin n → K} (hAvoid : TangentAvoidsHyperplanes D w) :
    Set.InjOn (fun e : Fin n → ℕ => ∑ i : Fin n, w i * (e i : K)) (degreeBox D) := by
  intro e₁ he₁ e₂ he₂ heq
  simp only [Finset.mem_coe, degreeBox, Fintype.mem_piFinset, Finset.mem_range] at he₁ he₂
  let m : Fin n → ℤ := fun i => (e₁ i : ℤ) - (e₂ i : ℤ)
  have hm_le : ∀ i, |m i| ≤ (D i : ℤ) := by
    intro i
    have h1 := he₁ i
    have h2 := he₂ i
    simp only [m, abs_le]
    omega
  have hm_sum : ∑ i : Fin n, (m i : K) * w i = 0 := by
    have hsub : (∑ i : Fin n, w i * (e₁ i : K)) - ∑ i : Fin n, w i * (e₂ i : K) = 0 :=
      sub_eq_zero.mpr heq
    rw [← hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [m, Int.cast_sub, Int.cast_natCast]
    ring
  have hm0 : m = 0 := hAvoid m hm_le hm_sum
  funext i
  have hi : m i = 0 := congr_fun hm0 i
  dsimp [m] at hi
  omega

/-- For positive real coordinates `αᵢ > 0`, avoiding proper algebraic subgroups up to `D`
implies that the logarithm vector `(log α₁, ..., log αₙ)` avoids proper tangent hyperplanes up to
`D`. -/
lemma tangentAvoidsHyperplanes_log_of_avoidsProperSubgroups {n : ℕ}
    {D : Fin n → ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (hAvoid : AvoidsProperSubgroups D α) :
    TangentAvoidsHyperplanes D (fun i => Real.log (α i)) := by
  intro m hm hsum
  apply hAvoid m hm
  have hexp := congrArg Real.exp hsum
  rw [Real.exp_zero, Real.exp_sum] at hexp
  rw [charEval, ← hexp]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < α i := hα i
  dsimp only
  rw [← Real.log_zpow, Real.exp_log (by positivity)]

/-! ## Section 5: Purely Algebraic Linear Recurrence Engine and Multiplicity Estimate -/

/-- Action of a univariate polynomial `f(X) = ∑ cⱼ Xʲ` on a sequence `u : ℕ → K` by the forward
shift operator `(f(E) u)(k) = ∑ cⱼ u(k + j)`. -/
def polyShiftAct {K : Type*} [CommSemiring K]
    (f : Polynomial K) (u : ℕ → K) (k : ℕ) : K :=
  ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * u (k + j)

/-- `polyShiftAct` is linear in the sequence `u`. -/
lemma polyShiftAct_sum {ι K : Type*} [CommSemiring K]
    (f : Polynomial K) (s : Finset ι) (u : ι → ℕ → K) (k : ℕ) :
    polyShiftAct f (fun m => ∑ i ∈ s, u i m) k =
      ∑ i ∈ s, polyShiftAct f (u i) k := by
  simp only [polyShiftAct, Finset.mul_sum]
  exact Finset.sum_comm

/-- Multiplicativity of `polyShiftAct`: `(f * g)(E) u = f(E)(g(E) u)`. -/
lemma polyShiftAct_mul {K : Type*} [CommSemiring K]
    (f g : Polynomial K) (u : ℕ → K) (k : ℕ) :
    polyShiftAct (f * g) u k = polyShiftAct f (polyShiftAct g u) k := by
  have h_range : ∀ (p : K[X]) (v : ℕ → K) (m N : ℕ), p.natDegree < N →
      polyShiftAct p v m = ∑ j ∈ Finset.range N, p.coeff j * v (m + j) := by
    intro p v m N hN
    unfold polyShiftAct
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) ?_
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hj), zero_mul]
  have h_add : ∀ (p q : K[X]) (v : ℕ → K) (m : ℕ),
      polyShiftAct (p + q) v m = polyShiftAct p v m + polyShiftAct q v m := by
    intro p q v m
    let N := max p.natDegree q.natDegree + 1
    rw [h_range (p + q) v m N (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)),
        h_range p v m N (Nat.lt_succ_of_le (le_max_left _ _)),
        h_range q v m N (Nat.lt_succ_of_le (le_max_right _ _)),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_add, add_mul]
  have h_monomial : ∀ (n : ℕ) (a : K) (v : ℕ → K) (m : ℕ),
      polyShiftAct (Polynomial.monomial n a) v m = a * v (m + n) := by
    intro n a v m
    rw [h_range (Polynomial.monomial n a) v m (n + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_monomial_le a))]
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [Polynomial.coeff_monomial, Ne.symm hbn]
    · simp
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, h_add, h_add, hp, hq]
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, h_add, hp, hq]
      simp only [h_monomial, h_add, mul_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, h_monomial, h_monomial, h_monomial, mul_assoc,
        add_assoc]

/-- If a monic polynomial `f` annihilates a sequence `u` and `u` vanishes on `0, ..., deg(f) - 1`,
then `u` vanishes identically. -/
lemma seq_eq_zero_of_monic_polyShiftAct_eq_zero {K : Type*} [CommRing K]
    {f : Polynomial K} (hf : f.Monic) {u : ℕ → K}
    (hann : ∀ k, polyShiftAct f u k = 0)
    (hinit : ∀ k < f.natDegree, u k = 0) :
    ∀ k, u k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < f.natDegree
    · exact hinit k hk
    · have h := hann (k - f.natDegree)
      simp only [polyShiftAct, Finset.sum_range_succ] at h
      have hsum : ∑ j ∈ Finset.range f.natDegree, f.coeff j * u (k - f.natDegree + j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih (k - f.natDegree + j) (by omega), mul_zero]
      rw [hsum, zero_add, Nat.sub_add_cancel (by omega), hf.coeff_natDegree, one_mul] at h
      exact h

/-- Nilpotence of `(X - λ)^{D₀ + 1}` acting via `polyShiftAct` on the sequence
`k ↦ ((shiftDeriv w₀ λ)^[k] Q)(p₀)` when `deg Q ≤ D₀`. -/
lemma polyShiftAct_shiftDeriv_pow_eq_zero {K : Type*} [Field K]
    (w₀ lam p₀ : K) {D₀ : ℕ} {Q : Polynomial K} (hQ : Q.natDegree ≤ D₀) (k : ℕ) :
    polyShiftAct ((Polynomial.X - Polynomial.C lam) ^ (D₀ + 1))
      (fun m => ((shiftDeriv w₀ lam)^[m] Q).eval p₀) k = 0 := by
  have hzero : ∀ m, (shiftDeriv w₀ lam)^[m] 0 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hstep : ∀ m (R : Polynomial K),
      (shiftDeriv w₀ lam)^[m] (Polynomial.C w₀ * R.derivative) =
        (shiftDeriv w₀ lam)^[m + 1] R - Polynomial.C lam * (shiftDeriv w₀ lam)^[m] R := by
    intro m R
    induction m with
    | zero =>
      simp [shiftDeriv]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, ← Polynomial.smul_eq_C_mul,
        map_smul, Polynomial.smul_eq_C_mul]
      simp only [← Function.iterate_succ_apply']
  have hshift : ∀ (R : Polynomial K) m,
      polyShiftAct (Polynomial.X - Polynomial.C lam)
        (fun j => ((shiftDeriv w₀ lam)^[j] R).eval p₀) m =
      ((shiftDeriv w₀ lam)^[m] (Polynomial.C w₀ * R.derivative)).eval p₀ := by
    intro R m
    rw [hstep m R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    simp [polyShiftAct, Finset.sum_range_succ]
    ring
  induction D₀ generalizing Q k with
  | zero =>
    rw [pow_one, hshift]
    have hQ0 : Q.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ),
        Polynomial.derivative_C]
    rw [hQ0, mul_zero, hzero, Polynomial.eval_zero]
  | succ D₀ ih =>
    rw [pow_succ, polyShiftAct_mul]
    have hfun : polyShiftAct (Polynomial.X - Polynomial.C lam)
        (fun m => ((shiftDeriv w₀ lam)^[m] Q).eval p₀) =
        fun m => ((shiftDeriv w₀ lam)^[m] (Polynomial.C w₀ * Q.derivative)).eval p₀ :=
      funext (hshift Q)
    rw [hfun]
    apply ih
    calc (Polynomial.C w₀ * Q.derivative).natDegree
        ≤ (Polynomial.C w₀).natDegree + Q.derivative.natDegree := Polynomial.natDegree_mul_le
      _ = Q.derivative.natDegree := by simp
      _ ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le Q
      _ ≤ D₀ := by omega

/-- Nilpotence of `(X - γ)^{D₀ + 1}` acting via `polyShiftAct` on the geometric-polynomial
sequence `s ↦ Q(s · t₀) · γ^s` when `deg Q ≤ D₀`. -/
lemma polyShiftAct_geomPoly_pow_eq_zero {K : Type*} [Field K]
    (t₀ γ : K) {D₀ : ℕ} {Q : Polynomial K} (hQ : Q.natDegree ≤ D₀) (k : ℕ) :
    polyShiftAct ((Polynomial.X - Polynomial.C γ) ^ (D₀ + 1))
      (fun s => Q.eval ((s : K) * t₀) * γ ^ s) k = 0 := by
  have hstep : ∀ (u : ℕ → K) (s : ℕ),
      polyShiftAct (Polynomial.X - Polynomial.C γ) u s = u (s + 1) - γ * u s := by
    intro u s
    simp [polyShiftAct, Finset.sum_range_succ]
    ring
  induction D₀ generalizing Q k with
  | zero =>
    have hQ0 : Q = Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
    rw [zero_add, pow_one, hstep, hQ0]
    simp only [Polynomial.eval_C]
    ring
  | succ D₀ ih =>
    rw [pow_succ, polyShiftAct_mul]
    let Q' : Polynomial K := Polynomial.C γ * (Q.comp (Polynomial.X + Polynomial.C t₀) - Q)
    have hfun :
        polyShiftAct (Polynomial.X - Polynomial.C γ)
          (fun (s : ℕ) => Q.eval ((s : K) * t₀) * γ ^ s) =
          fun (s : ℕ) => Q'.eval ((s : K) * t₀) * γ ^ s := by
      funext s
      rw [hstep]
      simp only [Q', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      push_cast
      rw [add_mul, one_mul]
      ring
    rw [hfun]
    apply ih
    refine le_trans (Polynomial.natDegree_C_mul_le γ _) ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    by_cases hlt : Q.natDegree < m
    · have h1 : (Q.comp (Polynomial.X + Polynomial.C t₀)).coeff m = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        exact hlt
      have h2 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [h1, h2, sub_self]
    · have heq : Q.natDegree = m := by omega
      have hcomp_deg : (Q.comp (Polynomial.X + Polynomial.C t₀)).natDegree = m := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, heq]
      have h1 : (Q.comp (Polynomial.X + Polynomial.C t₀)).coeff m =
          (Q.comp (Polynomial.X + Polynomial.C t₀)).leadingCoeff := by
        rw [← hcomp_deg, Polynomial.coeff_natDegree]
      have h2 : Q.coeff m = Q.leadingCoeff := by
        rw [← heq, Polynomial.coeff_natDegree]
      rw [h1, h2, Polynomial.leadingCoeff_comp (by simp)]
      rw [(Polynomial.monic_X_add_C t₀).leadingCoeff, one_pow, mul_one, sub_self]

/-- Non-annihilation of a single `shiftDeriv` sequence by a polynomial `f` with `f(λ) ≠ 0`:
in characteristic zero, if `w₀ ≠ 0`, `f(λ) ≠ 0`, and `f(E)` annihilates `m ↦ (L^m Q)(p₀)`, then
`Q = 0`. -/
lemma coeffPoly_eq_zero_of_polyShiftAct_shiftDeriv {K : Type*} [Field K] [CharZero K]
    {w₀ lam p₀ : K} (hw₀ : w₀ ≠ 0) {f : Polynomial K} (hf : f.eval lam ≠ 0)
    {Q : Polynomial K}
    (h : ∀ k, polyShiftAct f (fun m => ((shiftDeriv w₀ lam)^[m] Q).eval p₀) k = 0) :
    Q = 0 := by
  have hadd : ∀ (p q : K[X]) (u : ℕ → K) (k : ℕ),
      polyShiftAct (p + q) u k = polyShiftAct p u k + polyShiftAct q u k := by
    intro p q u k
    let N := max p.natDegree q.natDegree
    have hsum : ∀ (r : K[X]), r.natDegree ≤ N →
        polyShiftAct r u k = ∑ j ∈ Finset.range (N + 1), r.coeff j * u (k + j) := by
      intro r hr
      unfold polyShiftAct
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hr 1)) ?_
      intro j _ hj
      have hlt : r.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
    rw [hsum (p + q) (Polynomial.natDegree_add_le p q),
        hsum p (le_max_left _ _), hsum q (le_max_right _ _),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_add, add_mul]
  let g : K[X] := Polynomial.X - Polynomial.C lam
  have hcop : IsCoprime f g := by
    have hdvd : g ∣ f - Polynomial.C (f.eval lam) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp [Polynomial.IsRoot]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨Polynomial.C (f.eval lam)⁻¹, -(Polynomial.C (f.eval lam)⁻¹ * q), ?_⟩
    have hC : Polynomial.C (f.eval lam) = f - g * q := by
      rw [← hq]; ring
    calc Polynomial.C (f.eval lam)⁻¹ * f + -(Polynomial.C (f.eval lam)⁻¹ * q) * g
        = Polynomial.C (f.eval lam)⁻¹ * (f - g * q) := by ring
      _ = Polynomial.C (f.eval lam)⁻¹ * Polynomial.C (f.eval lam) := by rw [← hC]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hf, map_one]
  obtain ⟨a, b, hab⟩ := hcop.pow_right (n := Q.natDegree + 1)
  let u : ℕ → K := fun m => ((shiftDeriv w₀ lam)^[m] Q).eval p₀
  have hu : ∀ k, u k = 0 := fun k => by
    have h1 : u k = polyShiftAct 1 u k := by simp [polyShiftAct]
    rw [h1, ← hab, hadd, polyShiftAct_mul, polyShiftAct_mul]
    have hfu : polyShiftAct f u = fun _ => 0 := funext h
    have hgu : polyShiftAct (g ^ (Q.natDegree + 1)) u = fun _ => 0 :=
      funext (polyShiftAct_shiftDeriv_pow_eq_zero w₀ lam p₀ le_rfl)
    rw [hfu, hgu]
    simp [polyShiftAct]
  have hiter_sub : ∀ k (P₁ P₂ : K[X]),
      (shiftDeriv w₀ lam)^[k] (P₁ - P₂) =
        (shiftDeriv w₀ lam)^[k] P₁ - (shiftDeriv w₀ lam)^[k] P₂ := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro P₁ P₂
      simp only [Function.iterate_succ_apply', ih, map_sub]
  have hiter_C_mul : ∀ k (c : K) (P : K[X]),
      (shiftDeriv w₀ lam)^[k] (Polynomial.C c * P) =
        Polynomial.C c * (shiftDeriv w₀ lam)^[k] P := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro c P
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [← Polynomial.smul_eq_C_mul, map_smul]
  have hmain : ∀ (n : ℕ) (P : K[X]), P.natDegree ≤ n →
      (∀ k, ((shiftDeriv w₀ lam)^[k] P).eval p₀ = 0) → P = 0 := by
    intro n
    induction n with
    | zero =>
      intro P hdeg hP
      have hC : P = Polynomial.C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have h0 : P.eval p₀ = 0 := hP 0
      rw [hC, Polynomial.eval_C] at h0
      rw [hC, h0, map_zero]
    | succ n ih =>
      intro P hdeg hP
      have hP'_zero : Polynomial.derivative P = 0 := by
        apply ih
        · have := Polynomial.natDegree_derivative_le P
          omega
        · intro k
          have hrel : Polynomial.C w₀ * Polynomial.derivative P =
              shiftDeriv w₀ lam P - Polynomial.C lam * P := by
            simp only [shiftDeriv, LinearMap.coe_mk, AddHom.coe_mk, add_sub_cancel_right]
          have hstep : Polynomial.C w₀ * (shiftDeriv w₀ lam)^[k] (Polynomial.derivative P) =
              (shiftDeriv w₀ lam)^[k + 1] P - Polynomial.C lam * (shiftDeriv w₀ lam)^[k] P := by
            rw [← hiter_C_mul, hrel, hiter_sub, hiter_C_mul, Function.iterate_succ_apply]
          have heval := congrArg (Polynomial.eval p₀) hstep
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            hP (k + 1), hP k, mul_zero, sub_self] at heval
          exact (mul_eq_zero.mp heval).resolve_left hw₀
      have hdeg0 : P.natDegree = 0 := by
        by_contra hne
        have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hne
        have hcoeff : (Polynomial.derivative P).coeff (P.natDegree - 1) = 0 := by
          rw [hP'_zero, Polynomial.coeff_zero]
        rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at hcoeff
        have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hne; exact hne rfl)
        have hnat : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hne
        exact mul_ne_zero hlc hnat hcoeff
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have h0 : P.eval p₀ = 0 := hP 0
      rw [hC, Polynomial.eval_C] at h0
      rw [hC, h0, map_zero]
  exact hmain Q.natDegree Q le_rfl hu

/-- Non-annihilation of a single geometric-polynomial sequence by a polynomial `f` with
`f(γ) ≠ 0`: in characteristic zero, if `t₀ ≠ 0`, `γ ≠ 0`, `f(γ) ≠ 0`, and `f(E)` annihilates
`s ↦ Q(s · t₀) · γ^s`, then `Q = 0`. -/
lemma coeffPoly_eq_zero_of_polyShiftAct_geomPoly {K : Type*} [Field K] [CharZero K]
    {t₀ γ : K} (ht₀ : t₀ ≠ 0) (hγ : γ ≠ 0) {f : Polynomial K} (hf : f.eval γ ≠ 0)
    {Q : Polynomial K}
    (h : ∀ k, polyShiftAct f (fun s => Q.eval ((s : K) * t₀) * γ ^ s) k = 0) :
    Q = 0 := by
  have eval_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial K) (x : K),
      (∑ j ∈ s, g j).eval x = ∑ j ∈ s, (g j).eval x := fun s g x =>
    map_sum (Polynomial.evalRingHom x) g s
  have coeff_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial K) (n : ℕ),
      (∑ j ∈ s, g j).coeff n = ∑ j ∈ s, (g j).coeff n := fun s g n =>
    map_sum (Polynomial.lcoeff K n) g s
  let R : Polynomial K :=
    ∑ j ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff j * γ ^ j) * Q.comp (Polynomial.X + Polynomial.C ((j : K) * t₀))
  have hR_eval : ∀ k : ℕ, R.eval ((k : K) * t₀) = 0 := by
    intro k
    have hmul : γ ^ k * R.eval ((k : K) * t₀) = 0 := by
      have hk := h k
      simp only [polyShiftAct] at hk
      rw [← hk]
      simp only [R, eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_add, add_mul, pow_add]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hγ)
  have hR_zero : R = 0 := by
    classical
    by_contra hRne
    have hinj : Function.Injective (fun k : ℕ => (k : K) * t₀) := fun a b hab =>
      Nat.cast_injective (mul_right_cancel₀ ht₀ hab)
    have hsub : (Finset.range (R.natDegree + 1)).image (fun k : ℕ => (k : K) * t₀) ⊆
        R.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne]
      exact hR_eval k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    have hle : R.roots.toFinset.card ≤ R.natDegree :=
      (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
    omega
  have hcoeff : R.coeff Q.natDegree = f.eval γ * Q.leadingCoeff := by
    simp only [R, coeff_sum, Polynomial.coeff_C_mul]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdeg : (Q.comp (Polynomial.X + Polynomial.C ((j : K) * t₀))).natDegree = Q.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    have hlead :
        (Q.comp (Polynomial.X + Polynomial.C ((j : K) * t₀))).coeff Q.natDegree
            = Q.leadingCoeff := by
      rw [← hdeg, Polynomial.coeff_natDegree,
        Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
        Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
    rw [hlead]
  rw [hR_zero, Polynomial.coeff_zero] at hcoeff
  have hQlead : Q.leadingCoeff = 0 :=
    (mul_eq_zero.mp hcoeff.symm).resolve_left hf
  exact Polynomial.leadingCoeff_eq_zero.mp hQlead

/-- **Single-Point Multiplicity Estimate on `G_a × G_m^n`**:
Over any field `K` of characteristic zero, if `P ∈ K[X₀, X₁, ..., Xₙ]` is a nonzero polynomial
with `deg_{X₀} P ≤ D₀` and `deg_{Xᵢ} P ≤ Dᵢ`, `w₀ ≠ 0`, `w` avoids proper tangent hyperplanes up
to `D`, and `α ∈ (Kˣ)^n`, then `P` cannot vanish to order `(D₀ + 1) * ∏ (Dᵢ + 1)` along
`D_w = w₀ ∂/∂X₀ + ∑ wᵢ Xᵢ ∂/∂Xᵢ` at `(p₀, α)`. -/
theorem single_point_multiplicity_estimate {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (D₀ : ℕ) (D : Fin n → ℕ) (P : GroupPoly n K) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (w₀ : K) (hw₀ : w₀ ≠ 0) (w : Fin n → K) (hw : TangentAvoidsHyperplanes D w)
    (p₀ : K) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) :
    ¬ VanishesToOrder w₀ w p₀ α ((D₀ + 1) * ∏ i : Fin n, (D i + 1)) P := by
  intro hVan
  let lam : (Fin n → ℕ) → K := fun e => ∑ i : Fin n, w i * (e i : K)
  let c : (Fin n → ℕ) → K := fun e => ∏ i : Fin n, (α i) ^ (e i)
  let u : ℕ → K := fun k => evalPoint p₀ α ((tangentDeriv w₀ w)^[k] P)
  let v : (Fin n → ℕ) → ℕ → K := fun e k =>
    ((shiftDeriv w₀ (lam e))^[k] (coeffPoly P e)).eval p₀
  have hu_eq : ∀ k, u k = ∑ e ∈ degreeBox D, v e k * c e := fun k =>
    evalPoint_iterate_tangentDeriv hD w₀ w p₀ α k
  have hscale : ∀ (g : Polynomial K) (seq : ℕ → K) (a : K) (k : ℕ),
      polyShiftAct g (fun m => seq m * a) k = polyShiftAct g seq k * a := by
    intro g seq a k
    simp only [polyShiftAct, Finset.sum_mul, mul_assoc]
  let f : (Fin n → ℕ) → Polynomial K := fun e =>
    (Polynomial.X - Polynomial.C (lam e)) ^ (D₀ + 1)
  have hf_monic : ∀ e, (f e).Monic := fun e =>
    (Polynomial.monic_X_sub_C (lam e)).pow (D₀ + 1)
  have hf_ann : ∀ e k, polyShiftAct (f e) (v e) k = 0 := fun e k =>
    polyShiftAct_shiftDeriv_pow_eq_zero w₀ (lam e) p₀
      ((natDegree_coeffPoly_le P e).trans hD₀) k
  let R : Polynomial K := ∏ e ∈ degreeBox D, f e
  have hR_monic : R.Monic :=
    Polynomial.monic_prod_of_monic (degreeBox D) f (fun e _ => hf_monic e)
  have hR_deg : R.natDegree = (D₀ + 1) * ∏ i : Fin n, (D i + 1) := by
    rw [Polynomial.natDegree_prod (degreeBox D) f (fun e _ => (hf_monic e).ne_zero)]
    have hdeg_f : ∀ e, (f e).natDegree = D₀ + 1 := fun e => by simp [f]
    simp [hdeg_f, degreeBox, mul_comm]
  have hR_ann : ∀ k, polyShiftAct R u k = 0 := by
    intro k
    have hu_fun : u = fun m => ∑ e ∈ degreeBox D, v e m * c e := funext hu_eq
    rw [hu_fun, polyShiftAct_sum]
    apply Finset.sum_eq_zero
    intro e he
    rw [hscale]
    have hR_split : R = (∏ e' ∈ (degreeBox D).erase e, f e') * f e := by
      rw [mul_comm, Finset.mul_prod_erase (degreeBox D) f he]
    rw [hR_split, polyShiftAct_mul]
    have hzero : polyShiftAct (f e) (v e) = fun _ => 0 := funext (hf_ann e)
    rw [hzero]
    simp [polyShiftAct]
  have hu_zero : ∀ k, u k = 0 :=
    seq_eq_zero_of_monic_polyShiftAct_eq_zero hR_monic hR_ann (by
      intro k hk
      rw [hR_deg] at hk
      exact hVan k hk)
  apply hP
  rw [coeffPoly_eq_zero_iff hD]
  intro e₀ he₀
  let R₀ : Polynomial K := ∏ e ∈ (degreeBox D).erase e₀, f e
  have hR₀_u : ∀ k, polyShiftAct R₀ u k = 0 := by
    intro k
    simp [polyShiftAct, hu_zero]
  have hR₀_ann : ∀ k, polyShiftAct R₀ (v e₀) k = 0 := by
    intro k
    have h0 := hR₀_u k
    have hu_fun : u = fun m => ∑ e ∈ degreeBox D, v e m * c e := funext hu_eq
    rw [hu_fun, polyShiftAct_sum] at h0
    have hsum : ∑ e ∈ degreeBox D, polyShiftAct R₀ (fun m => v e m * c e) k =
        polyShiftAct R₀ (fun m => v e₀ m * c e₀) k := by
      apply Finset.sum_eq_single e₀
      · intro e he hne
        rw [hscale]
        have he_mem : e ∈ (degreeBox D).erase e₀ := Finset.mem_erase.mpr ⟨hne, he⟩
        have hR₀_split : R₀ = (∏ e' ∈ ((degreeBox D).erase e₀).erase e, f e') * f e := by
          rw [mul_comm, Finset.mul_prod_erase ((degreeBox D).erase e₀) f he_mem]
        rw [hR₀_split, polyShiftAct_mul]
        have hzero : polyShiftAct (f e) (v e) = fun _ => 0 := funext (hf_ann e)
        rw [hzero]
        simp [polyShiftAct]
      · intro hnot
        exact absurd he₀ hnot
    rw [hsum, hscale] at h0
    have hc_ne : c e₀ ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact pow_ne_zero _ (hα i)
    exact (mul_eq_zero.mp h0).resolve_right hc_ne
  have hR₀_eval : R₀.eval (lam e₀) ≠ 0 := by
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    have he_mem : e ∈ degreeBox D := (Finset.mem_erase.mp he).2
    have hlam_ne : lam e₀ ≠ lam e := fun heq =>
      hne ((linearForm_injOn_of_tangentAvoidsHyperplanes hw he_mem he₀ heq.symm))
    simp only [f, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hlam_ne)
  exact coeffPoly_eq_zero_of_polyShiftAct_shiftDeriv hw₀ hR₀_eval hR₀_ann

end PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate
