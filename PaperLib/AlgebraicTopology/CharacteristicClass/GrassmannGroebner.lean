module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Oriented Grassmannian Gröbner Bases and Monic Polynomial Extensions

Develops the Gröbner-basis theory for the oriented Grassmannian Borel ideals in ranks `3` and `4`
over `ZMod 2` (`MvPolynomial (Fin 2) (ZMod 2)`, `MvPolynomial (Fin 3) (ZMod 2)`, and quadratic /
monic polynomial extensions in `MvPolynomial (Fin (n + 1)) (ZMod 2)`), built on
`PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney`,
`TauCeti.RingTheory.MvPolynomial.Groebner`, and `PaperLib.RingTheory.Groebner`:

1. **Permuted lexicographic monomial orders** (`grassmannLex2`, `grassmannLex3`, `grassmannLex4`):
   `w₃ ≺ w₂`, `w₃ ≺ w₂ ≺ w₄`, and `w₃ ≺ w₂ ≺ w₄ ≺ a`, realized cleanly via
   `MonomialOrder.comapEquiv`, with `@[simp]` coordinate comparisons and `rename Fin.castSucc`
   compatibility.
2. **Colović–Prvulović standard-monomial exponent set** (`grassmannExpSet`, `grassmannExpFinset`):
   `T_t = {(b, c) | ∀ i < t, b < 2^(t-1) - 2^i ∨ c < 2^i - 1}` with explicit finiteness, membership
   characterization, and concrete cardinality `(grassmannExpFinset 3).card = 7`.
3. **Unconditional Colović–Prvulović rank-3 Gröbner basis** (`grassmannGroebnerSet2`):
   for `t ≥ 2`, `{g_{2^t - 3 + 2^i} | 0 ≤ i < t}` has leading monomials
   `w₂^(2^(t-1) - 2^i) w₃^(2^i - 1)`, forms a `grassmannLex2`-Gröbner basis of
   `orientedBorelIdealOfCodim (2^t - 3) 2` via telescoping S-polynomial standard representations,
   and yields an explicit `Module.Basis` indexed by `grassmannExpFinset t` with dimension
   `(grassmannExpFinset t).card`.
4. **General monic polynomial extension Gröbner basis theorem** (`isGroebnerBasis_insert_monic`,
   `isGroebnerBasis_insert_monic_quadratic`):
   adjoining any polynomial `f` with leading monomial `X (Fin.last n) ^ d` (`d ≥ 1`) under an
   elimination order putting `Fin.last n` above `Fin.castSucc '' univ` to a Gröbner basis `G₀` of
   `I₀` yields a Gröbner basis `insert f (rename Fin.castSucc '' G₀)` of
   `Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f}`, with standard monomials
   `Fin d × standardMonomials I₀` and quotient dimension `d * finrank (quotient I₀)`.
5. **Rank-4 oriented Borel Gröbner basis and dimension** (`grassmannGroebnerSet3`):
   for `t ≥ 2`, `{g_{2^t - 3 + 2^i} | 0 ≤ i < t} ∪ {g_{2^t}}` is a `grassmannLex3`-Gröbner basis of
   `orientedBorelIdealOfCodim (2^t - 4) 3`, giving an explicit `Module.Basis` of
   `MvPolynomial (Fin 3) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2^t - 4) 3` indexed by
   `Fin (2 ^ (t - 2)) × grassmannExpFinset t`, dimension `2^(t - 2) * (grassmannExpFinset t).card`,
   and the concrete rank-4 witness `finrank = 14` at `t = 3`.

## Main declarations

- `AlgebraicTopology.grassmannLex2`, `AlgebraicTopology.grassmannLex3`,
  `AlgebraicTopology.grassmannLex4`, `AlgebraicTopology.grassmannLex3_rename_castSucc_le_iff`,
  `AlgebraicTopology.grassmannLex4_rename_castSucc_le_iff`.
- `AlgebraicTopology.grassmannExpSet`, `AlgebraicTopology.grassmannExpFinset`,
  `AlgebraicTopology.mem_grassmannExpFinset_iff`, `AlgebraicTopology.card_grassmannExpFinset_three`.
- `AlgebraicTopology.grassmannGroebnerSet2`, `AlgebraicTopology.span_grassmannGroebnerSet2_eq`,
  `AlgebraicTopology.grassmannLex2_degree_gen2`,
  `AlgebraicTopology.isGroebnerBasis_grassmannGroebnerSet2`,
  `AlgebraicTopology.standardMonomials2Equiv`, `AlgebraicTopology.orientedBorelQuotient2Basis`,
  `AlgebraicTopology.finrank_orientedBorelQuotient2_eq`.
- `AlgebraicTopology.isGroebnerBasis_insert_monic`,
  `AlgebraicTopology.isGroebnerBasis_insert_monic_quadratic`,
  `AlgebraicTopology.standardMonomialsInsertMonicEquiv`,
  `AlgebraicTopology.basisQuotientInsertMonic`,
  `AlgebraicTopology.finrank_quotient_insert_monic`,
  `AlgebraicTopology.finrank_quotient_insert_monic_quadratic`.
- `AlgebraicTopology.grassmannGroebnerSet3`, `AlgebraicTopology.span_grassmannGroebnerSet3_eq`,
  `AlgebraicTopology.grassmannLex3_degree_gen3`,
  `AlgebraicTopology.grassmannLex3_degree_g_two_pow`,
  `AlgebraicTopology.isGroebnerBasis_grassmannGroebnerSet3`,
  `AlgebraicTopology.standardMonomials3Equiv`, `AlgebraicTopology.orientedBorelQuotient3Basis`,
  `AlgebraicTopology.finrank_orientedBorelQuotient3_eq`,
  `AlgebraicTopology.finrank_orientedBorelQuotient3_three`.
-/

@[expose] public section

namespace AlgebraicTopology

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### Permuted lexicographic monomial orders -/

/-- Variable permutation on `Fin 3` sending `2 ↦ 0` (`w₄` highest), `0 ↦ 1` (`w₂` middle),
and `1 ↦ 2` (`w₃` lowest). -/
def grassmannPerm3 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Variable permutation on `Fin 4` sending `3 ↦ 0` (`a` highest), `2 ↦ 1` (`w₄`),
`0 ↦ 2` (`w₂`), and `1 ↦ 3` (`w₃` lowest). -/
def grassmannPerm4 : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Lexicographic monomial order on `(ZMod 2)[w₂, w₃]` (`Fin 2`) with `w₃ ≺ w₂` (`X 1 ≺ X 0`). -/
noncomputable def grassmannLex2 : MonomialOrder (Fin 2) := MonomialOrder.lex

theorem grassmannLex2_def : grassmannLex2 = (MonomialOrder.lex : MonomialOrder (Fin 2)) := rfl

/-- Permuted lexicographic monomial order on `(ZMod 2)[w₂, w₃, w₄]` (`Fin 3`) with
`w₃ ≺ w₂ ≺ w₄` (`X 1 ≺ X 0 ≺ X 2`). -/
noncomputable def grassmannLex3 : MonomialOrder (Fin 3) :=
  MonomialOrder.comapEquiv MonomialOrder.lex grassmannPerm3

theorem grassmannLex3_def :
    grassmannLex3 = MonomialOrder.comapEquiv MonomialOrder.lex grassmannPerm3 := rfl

/-- Permuted lexicographic monomial order on `(ZMod 2)[w₂, w₃, w₄, a]` (`Fin 4`) with
`w₃ ≺ w₂ ≺ w₄ ≺ a` (`X 1 ≺ X 0 ≺ X 2 ≺ X 3`). -/
noncomputable def grassmannLex4 : MonomialOrder (Fin 4) :=
  MonomialOrder.comapEquiv MonomialOrder.lex grassmannPerm4

theorem grassmannLex4_def :
    grassmannLex4 = MonomialOrder.comapEquiv MonomialOrder.lex grassmannPerm4 := rfl

private lemma mapDomain_equiv_apply {α β : Type*} (e : α ≃ β) (a : α →₀ ℕ) (i : β) :
    a.mapDomain e i = a (e.symm i) := by
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]

@[simp, grind =]
theorem grassmannLex2_lt_iff {a b : Fin 2 →₀ ℕ} :
    a ≺[grassmannLex2] b ↔ a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1 := by
  rw [grassmannLex2_def, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨i, hi, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl hlt
    · exact Or.inr ⟨hi 0 (by decide), hlt⟩
  · rcases h with h0 | ⟨h0, h1⟩
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h0⟩
    · refine ⟨1, fun j hj ↦ ?_, h1⟩
      fin_cases j
      · exact h0
      · exact absurd hj (lt_irrefl _)

@[simp, grind =]
theorem grassmannLex2_le_iff {a b : Fin 2 →₀ ℕ} :
    a ≼[grassmannLex2] b ↔ a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 ≤ b 1 := by
  rw [le_iff_lt_or_eq, grassmannLex2_lt_iff, grassmannLex2.toSyn.injective.eq_iff, Finsupp.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ((h0 | ⟨h0, h1⟩) | heq)
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h1.le⟩
    · exact Or.inr ⟨heq 0, (heq 1).le⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact Or.inl (Or.inl h0)
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inr fun i ↦ by fin_cases i <;> assumption
      · exact Or.inl (Or.inr ⟨h0, h1⟩)

@[simp, grind =]
theorem grassmannLex3_lt_iff {a b : Fin 3 →₀ ℕ} :
    a ≺[grassmannLex3] b ↔
      a 2 < b 2 ∨ a 2 = b 2 ∧ (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1) := by
  rw [grassmannLex3_def, MonomialOrder.comapEquiv_lt_iff, MonomialOrder.lex_lt_iff,
    Finsupp.Lex.lt_iff]
  simp only [ofLex_toLex, mapDomain_equiv_apply]
  refine ⟨fun ⟨i, hi, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl hlt
    · exact Or.inr ⟨hi 0 (by decide), Or.inl hlt⟩
    · exact Or.inr ⟨hi 0 (by decide), Or.inr ⟨hi 1 (by decide), hlt⟩⟩
  · rcases h with h2 | ⟨h2, h0 | ⟨h0, h1⟩⟩
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h2⟩
    · refine ⟨1, fun j hj ↦ ?_, h0⟩
      fin_cases j
      · exact h2
      · exact absurd hj (lt_irrefl _)
      · exact absurd hj (by decide)
    · refine ⟨2, fun j hj ↦ ?_, h1⟩
      fin_cases j
      · exact h2
      · exact h0
      · exact absurd hj (lt_irrefl _)

@[simp, grind =]
theorem grassmannLex3_le_iff {a b : Fin 3 →₀ ℕ} :
    a ≼[grassmannLex3] b ↔
      a 2 < b 2 ∨ a 2 = b 2 ∧ (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 ≤ b 1) := by
  rw [le_iff_lt_or_eq, grassmannLex3_lt_iff, grassmannLex3.toSyn.injective.eq_iff, Finsupp.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ((h2 | ⟨h2, h0 | ⟨h0, h1⟩⟩) | heq)
    · exact Or.inl h2
    · exact Or.inr ⟨h2, Or.inl h0⟩
    · exact Or.inr ⟨h2, Or.inr ⟨h0, h1.le⟩⟩
    · exact Or.inr ⟨heq 2, Or.inr ⟨heq 0, (heq 1).le⟩⟩
  · rintro (h2 | ⟨h2, h0 | ⟨h0, h1⟩⟩)
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr ⟨h2, Or.inl h0⟩)
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inr fun i ↦ by fin_cases i <;> assumption
      · exact Or.inl (Or.inr ⟨h2, Or.inr ⟨h0, h1⟩⟩)

@[simp, grind =]
theorem grassmannLex4_lt_iff {a b : Fin 4 →₀ ℕ} :
    a ≺[grassmannLex4] b ↔
      a 3 < b 3 ∨ a 3 = b 3 ∧ (a 2 < b 2 ∨ a 2 = b 2 ∧ (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1)) := by
  rw [grassmannLex4_def, MonomialOrder.comapEquiv_lt_iff, MonomialOrder.lex_lt_iff,
    Finsupp.Lex.lt_iff]
  simp only [ofLex_toLex, mapDomain_equiv_apply]
  refine ⟨fun ⟨i, hi, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl hlt
    · exact Or.inr ⟨hi 0 (by decide), Or.inl hlt⟩
    · exact Or.inr ⟨hi 0 (by decide), Or.inr ⟨hi 1 (by decide), Or.inl hlt⟩⟩
    · exact Or.inr ⟨hi 0 (by decide), Or.inr ⟨hi 1 (by decide), Or.inr ⟨hi 2 (by decide), hlt⟩⟩⟩
  · rcases h with h3 | ⟨h3, h2 | ⟨h2, h0 | ⟨h0, h1⟩⟩⟩
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h3⟩
    · refine ⟨1, fun j hj ↦ ?_, h2⟩
      fin_cases j
      · exact h3
      · exact absurd hj (lt_irrefl _)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · refine ⟨2, fun j hj ↦ ?_, h0⟩
      fin_cases j
      · exact h3
      · exact h2
      · exact absurd hj (lt_irrefl _)
      · exact absurd hj (by decide)
    · refine ⟨3, fun j hj ↦ ?_, h1⟩
      fin_cases j
      · exact h3
      · exact h2
      · exact h0
      · exact absurd hj (lt_irrefl _)

@[simp, grind =]
theorem grassmannLex4_le_iff {a b : Fin 4 →₀ ℕ} :
    a ≼[grassmannLex4] b ↔
      a 3 < b 3 ∨ a 3 = b 3 ∧ (a 2 < b 2 ∨ a 2 = b 2 ∧ (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 ≤ b 1)) := by
  rw [le_iff_lt_or_eq, grassmannLex4_lt_iff, grassmannLex4.toSyn.injective.eq_iff, Finsupp.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ((h3 | ⟨h3, h2 | ⟨h2, h0 | ⟨h0, h1⟩⟩⟩) | heq)
    · exact Or.inl h3
    · exact Or.inr ⟨h3, Or.inl h2⟩
    · exact Or.inr ⟨h3, Or.inr ⟨h2, Or.inl h0⟩⟩
    · exact Or.inr ⟨h3, Or.inr ⟨h2, Or.inr ⟨h0, h1.le⟩⟩⟩
    · exact Or.inr ⟨heq 3, Or.inr ⟨heq 2, Or.inr ⟨heq 0, (heq 1).le⟩⟩⟩
  · rintro (h3 | ⟨h3, h2 | ⟨h2, h0 | ⟨h0, h1⟩⟩⟩)
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr ⟨h3, Or.inl h2⟩)
    · exact Or.inl (Or.inr ⟨h3, Or.inr ⟨h2, Or.inl h0⟩⟩)
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inr fun i ↦ by fin_cases i <;> assumption
      · exact Or.inl (Or.inr ⟨h3, Or.inr ⟨h2, Or.inr ⟨h0, h1⟩⟩⟩)

private lemma mapDomain_castSucc_apply_last {n : ℕ} (a : Fin n →₀ ℕ) :
    (a.mapDomain Fin.castSucc) (Fin.last n) = 0 :=
  Finsupp.mapDomain_of_notMem_range a (Fin.last n) fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j hj

private lemma mapDomain_castSucc_apply_castSucc {n : ℕ} (a : Fin n →₀ ℕ) (i : Fin n) :
    (a.mapDomain Fin.castSucc) i.castSucc = a i :=
  Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n) a i

/-- `Fin.castSucc : Fin 2 → Fin 3` carries `grassmannLex2` to `grassmannLex3`. -/
theorem grassmannLex3_rename_castSucc_le_iff {a b : Fin 2 →₀ ℕ} :
    a ≼[grassmannLex2] b ↔ a.mapDomain Fin.castSucc ≼[grassmannLex3] b.mapDomain Fin.castSucc := by
  have h0 (x : Fin 2 →₀ ℕ) : (x.mapDomain Fin.castSucc) (0 : Fin 3) = x 0 :=
    mapDomain_castSucc_apply_castSucc x 0
  have h1 (x : Fin 2 →₀ ℕ) : (x.mapDomain Fin.castSucc) (1 : Fin 3) = x 1 :=
    mapDomain_castSucc_apply_castSucc x 1
  have h2 (x : Fin 2 →₀ ℕ) : (x.mapDomain Fin.castSucc) (2 : Fin 3) = 0 :=
    mapDomain_castSucc_apply_last x
  simp [h0, h1, h2]

/-- `Fin.castSucc : Fin 3 → Fin 4` carries `grassmannLex3` to `grassmannLex4`. -/
theorem grassmannLex4_rename_castSucc_le_iff {a b : Fin 3 →₀ ℕ} :
    a ≼[grassmannLex3] b ↔ a.mapDomain Fin.castSucc ≼[grassmannLex4] b.mapDomain Fin.castSucc := by
  have h0 (x : Fin 3 →₀ ℕ) : (x.mapDomain Fin.castSucc) (0 : Fin 4) = x 0 :=
    mapDomain_castSucc_apply_castSucc x 0
  have h1 (x : Fin 3 →₀ ℕ) : (x.mapDomain Fin.castSucc) (1 : Fin 4) = x 1 :=
    mapDomain_castSucc_apply_castSucc x 1
  have h2 (x : Fin 3 →₀ ℕ) : (x.mapDomain Fin.castSucc) (2 : Fin 4) = x 2 :=
    mapDomain_castSucc_apply_castSucc x 2
  have h3 (x : Fin 3 →₀ ℕ) : (x.mapDomain Fin.castSucc) (3 : Fin 4) = 0 :=
    mapDomain_castSucc_apply_last x
  simp [h0, h1, h2, h3]

/-- `grassmannLex3` puts `w₄` (`Fin.last 2`) strictly above `w₂, w₃` (`Fin.castSucc`). -/
theorem grassmannLex3_lt_of_apply_last_lt {a b : Fin 3 →₀ ℕ} (h : a (Fin.last 2) < b (Fin.last 2)) :
    a ≺[grassmannLex3] b := grassmannLex3_lt_iff.2 (Or.inl h)

/-- `grassmannLex4` puts `a` (`Fin.last 3`) strictly above `w₂, w₃, w₄` (`Fin.castSucc`). -/
theorem grassmannLex4_lt_of_apply_last_lt {a b : Fin 4 →₀ ℕ} (h : a (Fin.last 3) < b (Fin.last 3)) :
    a ≺[grassmannLex4] b := grassmannLex4_lt_iff.2 (Or.inl h)

/-! ### Colović–Prvulović standard-monomial exponent set -/

/-- The Colović–Prvulović exponent set `T_t ⊆ ℕ × ℕ`: pairs `(b, c)` not dominated by any
`(2^(t-1) - 2^i, 2^i - 1)` for `0 ≤ i < t`. -/
def grassmannExpSet (t : ℕ) : Set (ℕ × ℕ) :=
  {p | ∀ i < t, p.1 < 2 ^ (t - 1) - 2 ^ i ∨ p.2 < 2 ^ i - 1}

theorem grassmannExpSet_def (t : ℕ) :
    grassmannExpSet t = {p | ∀ i < t, p.1 < 2 ^ (t - 1) - 2 ^ i ∨ p.2 < 2 ^ i - 1} := rfl

@[simp, grind =]
theorem mem_grassmannExpSet_iff {t : ℕ} {p : ℕ × ℕ} :
    p ∈ grassmannExpSet t ↔ ∀ i < t, p.1 < 2 ^ (t - 1) - 2 ^ i ∨ p.2 < 2 ^ i - 1 := Iff.rfl

/-- Concrete `Finset` realization of `grassmannExpSet t` (for `t ≥ 1`, every `(b, c) ∈ T_t`
satisfies `b < 2^(t-1) - 1` from `i = 0` and `c < 2^(t-1) - 1` from `i = t - 1`). -/
def grassmannExpFinset (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ (t - 1) - 1) ×ˢ Finset.range (2 ^ (t - 1) - 1)).filter
    fun p ↦ ∀ i ∈ Finset.range t, p.1 < 2 ^ (t - 1) - 2 ^ i ∨ p.2 < 2 ^ i - 1

theorem grassmannExpFinset_def (t : ℕ) :
    grassmannExpFinset t =
      (Finset.range (2 ^ (t - 1) - 1) ×ˢ Finset.range (2 ^ (t - 1) - 1)).filter
        fun p ↦ ∀ i ∈ Finset.range t, p.1 < 2 ^ (t - 1) - 2 ^ i ∨ p.2 < 2 ^ i - 1 := rfl

/-- For `t ≥ 1`, membership in `grassmannExpFinset t` is equivalent to membership in
`grassmannExpSet t`. -/
@[simp, grind =]
theorem mem_grassmannExpFinset_iff {t : ℕ} (ht : 1 ≤ t) {p : ℕ × ℕ} :
    p ∈ grassmannExpFinset t ↔ p ∈ grassmannExpSet t := by
  simp only [grassmannExpFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    mem_grassmannExpSet_iff, and_iff_right_iff_imp]
  intro h
  refine ⟨?_, ?_⟩
  · rcases h 0 (by omega) with h0 | h0
    · simpa using h0
    · omega
  · rcases h (t - 1) (by omega) with ht1 | ht1
    · omega
    · exact ht1

/-- For `t ≥ 1`, the coercion of `grassmannExpFinset t` to a set equals `grassmannExpSet t`. -/
theorem coe_grassmannExpFinset {t : ℕ} (ht : 1 ≤ t) :
    (grassmannExpFinset t : Set (ℕ × ℕ)) = grassmannExpSet t := by
  ext p; exact mem_grassmannExpFinset_iff ht

/-- Concrete witness: `|T₃| = 7`. -/
theorem card_grassmannExpFinset_three : (grassmannExpFinset 3).card = 7 := by decide

/-! ### General remainder transport along variable renaming and monic extension Gröbner bases -/

private lemma toWithBotSyn_withBotDegree_rename_le {σ τ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {m' : MonomialOrder τ} {e : τ → σ}
    (hm : ∀ a b : τ →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e)
    {p q f : MvPolynomial τ R}
    (h : m'.toWithBotSyn (m'.withBotDegree p) + m'.toWithBotSyn (m'.withBotDegree q) ≤
      m'.toWithBotSyn (m'.withBotDegree f)) :
    m.toWithBotSyn (m.withBotDegree (rename e p)) + m.toWithBotSyn (m.withBotDegree (rename e q)) ≤
      m.toWithBotSyn (m.withBotDegree (rename e f)) := by
  have he := injective_of_forall_toSyn_le_iff hm
  rcases eq_or_ne p 0 with rfl | hp; · simp
  rcases eq_or_ne q 0 with rfl | hq; · simp
  rcases eq_or_ne f 0 with rfl | hf
  · simp [(m'.withBotDegree_eq_coe_degree_iff _).2 hp,
      (m'.withBotDegree_eq_coe_degree_iff _).2 hq] at h
  have hp' : rename e p ≠ 0 := (rename_injective e he).ne_iff.2 hp
  have hq' : rename e q ≠ 0 := (rename_injective e he).ne_iff.2 hq
  have hf' : rename e f ≠ 0 := (rename_injective e he).ne_iff.2 hf
  rw [toWithBotSyn_withBotDegree_add_le_iff hp' hq' hf', degree_rename hm, degree_rename hm,
    degree_rename hm, ← map_add, ← Finsupp.mapDomain_add]
  rw [toWithBotSyn_withBotDegree_add_le_iff hp hq hf, ← map_add] at h
  exact (hm _ _).1 h

private lemma isRemainder_zero_rename {σ τ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {m' : MonomialOrder τ} {e : τ → σ}
    (hm : ∀ a b : τ →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e)
    {f : MvPolynomial τ R} {B : Set (MvPolynomial τ R)} (h : m'.IsRemainder f B 0) :
    m.IsRemainder (rename e f) (rename e '' B) 0 := by
  classical
  have he := injective_of_forall_toSyn_le_iff hm
  obtain ⟨c, hfc, hdeg⟩ := h.exists_linearCombination
  let inc : B → rename e '' B := fun b ↦ ⟨rename e b, Set.mem_image_of_mem _ b.2⟩
  have hinc : Function.Injective inc := fun b₁ b₂ h12 ↦
    Subtype.ext (rename_injective e he (congrArg Subtype.val h12))
  let c' : B →₀ MvPolynomial σ R := c.mapRange (rename e) (map_zero _)
  refine isRemainder_iff.2 ⟨⟨c'.mapDomain inc, ?_, fun b ↦ ?_⟩, by simp⟩
  · rw [add_zero] at hfc ⊢
    rw [Finsupp.linearCombination_mapDomain, hfc, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    simp [inc]
  · rcases b with ⟨_, b, hb, rfl⟩
    have hcb : c'.mapDomain inc ⟨rename e b, Set.mem_image_of_mem _ hb⟩ = rename e (c ⟨b, hb⟩) :=
      Finsupp.mapDomain_apply_of_injective hinc c' ⟨b, hb⟩
    rw [hcb]
    exact toWithBotSyn_withBotDegree_rename_le hm (hdeg ⟨b, hb⟩)

private lemma sPolynomial_rename {σ τ R : Type*} [CommRing R]
    {m : MonomialOrder σ} {m' : MonomialOrder τ} {e : τ → σ}
    (hm : ∀ a b : τ →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e)
    (f g : MvPolynomial τ R) :
    m.sPolynomial (rename e f) (rename e g) = rename e (m'.sPolynomial f g) := by
  have he := injective_of_forall_toSyn_le_iff hm
  have hsub (a b : τ →₀ ℕ) : a.mapDomain e - b.mapDomain e = (a - b).mapDomain e := by
    ext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj; simp [Finsupp.mapDomain_apply_of_injective he]
    · simp [Finsupp.mapDomain_of_notMem_range _ _ hj]
  simp only [sPolynomial, degree_rename hm, leadingCoeff_rename hm, hsub, map_sub, map_mul,
    rename_monomial]

/-- **General monic polynomial extension Gröbner basis theorem.** Let `m₀` be a monomial order on
`Fin n` and `m` a monomial order on `Fin (n + 1)` extending `m₀` along `Fin.castSucc`. If `G₀` is
a Gröbner basis of `I₀ ⊆ (ZMod 2)[x₀, …, x_{n-1}]` and `f ∈ (ZMod 2)[x₀, …, x_n]` has leading
monomial `X (Fin.last n) ^ d` (`d ≥ 1`) under `m`, then `insert f (rename Fin.castSucc '' G₀)` is
an `m`-Gröbner basis of `Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f}`. -/
theorem isGroebnerBasis_insert_monic {n d : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀)
    {f : MvPolynomial (Fin (n + 1)) (ZMod 2)}
    (hf_deg : m.degree f = Finsupp.single (Fin.last n) d) :
    m.IsGroebnerBasis (insert f (rename Fin.castSucc '' G₀))
      (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f}) := by
  have hspan : Ideal.span (insert f (rename Fin.castSucc '' G₀)) =
      Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f} := by
    rw [Ideal.span_insert, hG₀.ideal_eq_span, Ideal.map_span, sup_comm]
  rw [← hspan]
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint
    (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0) ?_
  have hdisj_last (g : MvPolynomial (Fin n) (ZMod 2)) :
      Disjoint (m.degree f).support (m.degree (rename Fin.castSucc g)).support := by
    rw [hf_deg, degree_rename hm]
    refine Finset.disjoint_left.2 fun i hi hgi ↦ ?_
    have hi_eq : i = Fin.last n := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
    subst hi_eq
    exact (Finsupp.mem_support_iff.1 hgi) (mapDomain_castSucc_apply_last _)
  rintro _ (rfl | ⟨g₁, hg₁, rfl⟩) _ (rfl | ⟨g₂, hg₂, rfl⟩) hne hnd
  · exact absurd rfl hne
  · exact absurd (hdisj_last g₂) hnd
  · exact absurd (hdisj_last g₁).symm hnd
  · rw [sPolynomial_rename hm]
    exact (isRemainder_zero_rename hm (hG₀.isRemainder_sPolynomial_zero hg₁ hg₂)).zero_mono
      (Set.subset_insert _ _)

/-- Leading-monomial computation for a monic degree-`d` polynomial in the last variable
`X (Fin.last n)` over an elimination order putting `Fin.last n` above `Fin.castSucc`. -/
theorem degree_X_last_pow_add_of_lt {n d : ℕ} {m : MonomialOrder (Fin (n + 1))}
    (helim : ∀ a b : Fin (n + 1) →₀ ℕ, a (Fin.last n) < b (Fin.last n) → a ≺[m] b)
    {r : MvPolynomial (Fin (n + 1)) (ZMod 2)}
    (hr : ∀ e ∈ r.support, e (Fin.last n) < d) :
    m.degree (X (Fin.last n) ^ d + r) = Finsupp.single (Fin.last n) d := by
  have hd_mem : Finsupp.single (Fin.last n) d ∈ (X (Fin.last n) ^ d + r).support := by
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, X_pow_eq_monomial,
      coeff_monomial, ite_eq_left rfl]
    have hnot : Finsupp.single (Fin.last n) d ∉ r.support := fun hmem ↦
      (lt_irrefl d) (by simpa using hr _ hmem)
    rw [notMem_support_iff.1 hnot, add_zero]; exact one_ne_zero
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun e he ↦ ?_) (m.le_degree hd_mem))
  rcases Finset.mem_union.1 (support_add he) with he1 | he2
  · rw [X_pow_eq_monomial] at he1
    rw [Finset.mem_singleton.1 (support_monomial_subset he1)]
  · exact (helim e _ (by simpa using hr e he2)).le

/-- Leading-monomial computation for a quadratic relation `a^2 + P * a + Q` with
`a = X (Fin.last n)` and `P, Q ∈ (ZMod 2)[x₀, …, x_{n-1}]`. -/
theorem degree_quadratic_last {n : ℕ} {m : MonomialOrder (Fin (n + 1))}
    (helim : ∀ a b : Fin (n + 1) →₀ ℕ, a (Fin.last n) < b (Fin.last n) → a ≺[m] b)
    (P Q : MvPolynomial (Fin n) (ZMod 2)) :
    m.degree (X (Fin.last n) ^ 2 + rename Fin.castSucc P * X (Fin.last n) +
      rename Fin.castSucc Q) = Finsupp.single (Fin.last n) 2 := by
  rw [add_assoc]
  refine degree_X_last_pow_add_of_lt helim fun e he ↦ ?_
  have hcast_zero (p : MvPolynomial (Fin n) (ZMod 2)) {c : Fin (n + 1) →₀ ℕ}
      (hc : c ∈ (rename Fin.castSucc p).support) : c (Fin.last n) = 0 := by
    rw [support_rename_of_injective (Fin.castSucc_injective n), Finset.mem_image] at hc
    obtain ⟨a, _, rfl⟩ := hc
    exact mapDomain_castSucc_apply_last a
  rcases Finset.mem_union.1 (support_add he) with heP | heQ
  · rw [mul_comm, mem_support_iff, coeff_X_mul'] at heP
    split_ifs at heP with hmem
    · have h0 := hcast_zero P (mem_support_iff.2 heP)
      have h1 : 1 ≤ e (Fin.last n) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hmem)
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0; omega
    · exact absurd rfl heP
  · rw [hcast_zero Q heQ]; decide

/-- **Quadratic extension Gröbner basis theorem.** Adjoining `X (Fin.last n)^2 + P * X (Fin.last n)
+ Q` (`P, Q` in the base variables) to a Gröbner basis `G₀` of `I₀` yields a Gröbner basis of
`Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {X (Fin.last n)^2 + P * X (Fin.last n) + Q}`. -/
theorem isGroebnerBasis_insert_monic_quadratic {n : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    (helim : ∀ a b : Fin (n + 1) →₀ ℕ, a (Fin.last n) < b (Fin.last n) → a ≺[m] b)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀) (P Q : MvPolynomial (Fin n) (ZMod 2)) :
    let q := X (Fin.last n) ^ 2 + rename Fin.castSucc P * X (Fin.last n) + rename Fin.castSucc Q
    m.IsGroebnerBasis (insert q (rename Fin.castSucc '' G₀))
      (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {q}) :=
  isGroebnerBasis_insert_monic hm hG₀ (degree_quadratic_last helim P Q)

/-- Characterization of the standard monomials of a monic extension
`Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f}` with `m.degree f = single (Fin.last n) d`. -/
theorem mem_standardMonomials_insert_monic_iff {n d : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀)
    {f : MvPolynomial (Fin (n + 1)) (ZMod 2)} (hf0 : f ≠ 0)
    (hf_deg : m.degree f = Finsupp.single (Fin.last n) d) {c : Fin (n + 1) →₀ ℕ} :
    c ∈ m.standardMonomials (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f}) ↔
      c (Fin.last n) < d ∧
        c.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn ∈ m₀.standardMonomials I₀ := by
  have hGB := isGroebnerBasis_insert_monic hm hG₀ hf_deg
  rw [hGB.mem_standardMonomials_iff, hG₀.mem_standardMonomials_iff]
  have hle_iff (a : Fin n →₀ ℕ) :
      a.mapDomain Fin.castSucc ≤ c ↔
        a ≤ c.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn :=
    ⟨fun h i ↦ by simpa [mapDomain_castSucc_apply_castSucc] using h i.castSucc,
     fun h j ↦ Fin.lastCases (by rw [mapDomain_castSucc_apply_last]; exact Nat.zero_le _)
       (fun i ↦ by simpa [mapDomain_castSucc_apply_castSucc] using h i) j⟩
  refine ⟨fun hc ↦ ⟨?_, fun g hg hg0 hle ↦ ?_⟩, ?_⟩
  · have := hc f (Set.mem_insert _ _) hf0
    rwa [hf_deg, Finsupp.single_le_iff, not_le] at this
  · exact hc _ (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)
      ((rename_injective _ (Fin.castSucc_injective n)).ne_iff.2 hg0)
      (by rw [degree_rename hm]; exact (hle_iff _).2 hle)
  · rintro ⟨hcd, hc₀⟩ _ (rfl | ⟨g, hg, rfl⟩) hg0
    · rw [hf_deg, Finsupp.single_le_iff, not_le]; exact hcd
    · rw [degree_rename hm, hle_iff]
      exact hc₀ g hg fun h ↦ hg0 (by rw [h, map_zero])

/-- Explicit bijection between the standard monomials of a monic degree-`d` extension and
`Fin d × m₀.standardMonomials I₀`. -/
noncomputable def standardMonomialsInsertMonicEquiv {n d : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀)
    {f : MvPolynomial (Fin (n + 1)) (ZMod 2)} (hf0 : f ≠ 0)
    (hf_deg : m.degree f = Finsupp.single (Fin.last n) d) :
    m.standardMonomials (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f}) ≃
      Fin d × m₀.standardMonomials I₀ where
  toFun c :=
    let hc := (mem_standardMonomials_insert_monic_iff hm hG₀ hf0 hf_deg).1 c.2
    (⟨c.1 (Fin.last n), hc.1⟩,
      ⟨c.1.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn, hc.2⟩)
  invFun p :=
    ⟨p.2.1.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) p.1.1, by
      rw [mem_standardMonomials_insert_monic_iff hm hG₀ hf0 hf_deg]
      refine ⟨by simp [mapDomain_castSucc_apply_last], ?_⟩
      convert p.2.2 using 1
      ext i; simp [mapDomain_castSucc_apply_castSucc,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]⟩
  left_inv c := Subtype.ext <| Finsupp.ext fun j ↦
    Fin.lastCases (by simp [mapDomain_castSucc_apply_last])
      (fun i ↦ by simp [mapDomain_castSucc_apply_castSucc,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]) j
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Fin.ext (by simp [mapDomain_castSucc_apply_last]))
    (Subtype.ext <| Finsupp.ext fun i ↦ by simp [mapDomain_castSucc_apply_castSucc,
      Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)])

/-- Explicit `ZMod 2`-basis of the monic extension quotient indexed by
`Fin d × m₀.standardMonomials I₀`. -/
noncomputable def basisQuotientInsertMonic {n d : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀)
    {f : MvPolynomial (Fin (n + 1)) (ZMod 2)} (hf0 : f ≠ 0)
    (hf_deg : m.degree f = Finsupp.single (Fin.last n) d) :
    Module.Basis (Fin d × m₀.standardMonomials I₀) (ZMod 2)
      (MvPolynomial (Fin (n + 1)) (ZMod 2) ⧸
        (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f})) :=
  ((isGroebnerBasis_insert_monic hm hG₀ hf_deg).basisQuotient
    (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0)).reindex
    (standardMonomialsInsertMonicEquiv hm hG₀ hf0 hf_deg)

@[simp]
theorem basisQuotientInsertMonic_apply {n d : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀)
    {f : MvPolynomial (Fin (n + 1)) (ZMod 2)} (hf0 : f ≠ 0)
    (hf_deg : m.degree f = Finsupp.single (Fin.last n) d)
    (p : Fin d × m₀.standardMonomials I₀) :
    basisQuotientInsertMonic hm hG₀ hf0 hf_deg p =
      Ideal.Quotient.mk (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f})
        (monomial (p.2.1.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) p.1.1) 1) := by
  simp [basisQuotientInsertMonic, standardMonomialsInsertMonicEquiv]

/-- **Dimension formula for a monic degree-`d` polynomial extension.** -/
theorem finrank_quotient_insert_monic {n d : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀)
    {f : MvPolynomial (Fin (n + 1)) (ZMod 2)} (hf0 : f ≠ 0)
    (hf_deg : m.degree f = Finsupp.single (Fin.last n) d) :
    Module.finrank (ZMod 2)
        (MvPolynomial (Fin (n + 1)) (ZMod 2) ⧸
          (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {f})) =
      d * Module.finrank (ZMod 2) (MvPolynomial (Fin n) (ZMod 2) ⧸ I₀) := by
  rw [Module.finrank_eq_nat_card_basis (basisQuotientInsertMonic hm hG₀ hf0 hf_deg),
    Module.finrank_eq_nat_card_basis
      (hG₀.basisQuotient (fun _ _ hg0 ↦ m₀.isUnit_leadingCoeff.2 hg0)),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Dimension doubling for a monic quadratic polynomial extension.** -/
theorem finrank_quotient_insert_monic_quadratic {n : ℕ} {m₀ : MonomialOrder (Fin n)}
    {m : MonomialOrder (Fin (n + 1))}
    (hm : ∀ a b : Fin n →₀ ℕ, a ≼[m₀] b ↔ a.mapDomain Fin.castSucc ≼[m] b.mapDomain Fin.castSucc)
    (helim : ∀ a b : Fin (n + 1) →₀ ℕ, a (Fin.last n) < b (Fin.last n) → a ≺[m] b)
    {G₀ : Set (MvPolynomial (Fin n) (ZMod 2))} {I₀ : Ideal (MvPolynomial (Fin n) (ZMod 2))}
    (hG₀ : m₀.IsGroebnerBasis G₀ I₀) (P Q : MvPolynomial (Fin n) (ZMod 2)) :
    let q := X (Fin.last n) ^ 2 + rename Fin.castSucc P * X (Fin.last n) + rename Fin.castSucc Q
    Module.finrank (ZMod 2)
        (MvPolynomial (Fin (n + 1)) (ZMod 2) ⧸
          (Ideal.map (rename Fin.castSucc) I₀ ⊔ Ideal.span {q})) =
      2 * Module.finrank (ZMod 2) (MvPolynomial (Fin n) (ZMod 2) ⧸ I₀) := by
  intro q
  have hdeg : m.degree q = Finsupp.single (Fin.last n) 2 := degree_quadratic_last helim P Q
  have hne : q ≠ 0 := fun h0 ↦ by
    have := congrArg (fun d : Fin (n + 1) →₀ ℕ ↦ d (Fin.last n)) (h0 ▸ hdeg)
    simp at this
  exact finrank_quotient_insert_monic hm hG₀ hne hdeg

/-! ### Colović–Prvulović rank-3 Gröbner basis (`Fin 2`, variables `w₂, w₃`) -/

/-- The Colović–Prvulović Gröbner generator set `{g_{2^t - 3 + 2^i} | 0 ≤ i < t}` in
`(ZMod 2)[w₂, w₃]`. -/
noncomputable def grassmannGroebnerSet2 (t : ℕ) : Set (MvPolynomial (Fin 2) (ZMod 2)) :=
  (fun i : ℕ ↦ orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i)) '' (Finset.range t : Set ℕ)

theorem grassmannGroebnerSet2_def (t : ℕ) :
    grassmannGroebnerSet2 t =
      (fun i : ℕ ↦ orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i)) '' (Finset.range t : Set ℕ) := rfl

private lemma orientedDualSWPoly_two_pow_two_sub_two_leading (m : ℕ) (hm : 1 ≤ m) :
    grassmannLex2.degree (orientedDualSWPoly 2 (2 ^ m - 2)) =
        Finsupp.single (0 : Fin 2) (2 ^ (m - 1) - 1) ∧
      grassmannLex2.leadingCoeff (orientedDualSWPoly 2 (2 ^ m - 2)) = 1 := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  set d : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (2 ^ (m - 1) - 1)
  have hcoeff : (orientedDualSWPoly 2 (2 ^ m - 2)).coeff d = 1 := by
    have hw : Finsupp.weight (orientedSWWeight 2) d = 2 ^ m - 2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp only [orientedSWWeight_apply, Fin.val_zero, smul_eq_mul]; omega
    rw [coeff_orientedDualSWPoly, ite_eq_left hw, ← Finsupp.multinomial_eq,
      Finsupp.multinomial_eq_of_support_subset Finsupp.support_single_subset,
      Nat.multinomial_singleton, Nat.cast_one]
  have hd_mem : d ∈ (orientedDualSWPoly 2 (2 ^ m - 2)).support :=
    mem_support_iff.2 (by rw [hcoeff]; exact one_ne_zero)
  have hdeg : grassmannLex2.degree (orientedDualSWPoly 2 (2 ^ m - 2)) = d := by
    refine grassmannLex2.toSyn.injective
      (le_antisymm (grassmannLex2.degree_le_iff.2 fun a ha ↦ ?_) (grassmannLex2.le_degree hd_mem))
    have hw := isWeightedHomogeneous_orientedDualSWPoly 2 (2 ^ m - 2) (mem_support_iff.1 ha)
    have hwa : a 0 * 2 + a 1 * 3 = 2 ^ m - 2 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, orientedSWWeight_apply,
        smul_eq_mul] using hw
    rw [grassmannLex2_le_iff]
    by_cases ha1 : a 1 = 0
    · right
      simp only [d, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
    · left; simp only [d, Finsupp.single_eq_same]; omega
  exact ⟨hdeg, by rw [MonomialOrder.leadingCoeff, hdeg, hcoeff]⟩

/-- Leading exponent of `orientedDualSWPoly 2 (2^t - 3 + 2^i)` for `t ≥ 2` and `i < t` under
`grassmannLex2` (`w₃ ≺ w₂`). -/
@[simp]
theorem grassmannLex2_degree_gen2 {t i : ℕ} (ht : 2 ≤ t) (hi : i < t) :
    grassmannLex2.degree (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i)) =
      Finsupp.single (0 : Fin 2) (2 ^ (t - 1) - 2 ^ i) +
        Finsupp.single (1 : Fin 2) (2 ^ i - 1) := by
  have h4 : 4 ≤ 2 ^ t := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht)
  have hti : 1 ≤ t - i := by omega
  have h2ti : 2 ≤ 2 ^ (t - i) :=
    Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hti)
  have hshift : orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i) =
      X (1 : Fin 2) ^ (2 ^ i - 1) * (orientedDualSWPoly 2 (2 ^ (t - i) - 2)) ^ (2 ^ i) := by
    have hge : (-3 : ℤ) ≤ ((2 ^ (t - i) - 2 : ℕ) : ℤ) := by omega
    have hs := orientedDualSWPolyInt_two_frobenius_shift i hge
    rw [orientedDualSWPolyInt_ofNat] at hs
    have hidx : ((2 ^ i : ℕ) : ℤ) * (((2 ^ (t - i) - 2 : ℕ) : ℤ) + 3) - 3 =
        ((2 ^ t - 3 + 2 ^ i : ℕ) : ℤ) := by
      have hmul : 2 ^ i * 2 ^ (t - i) = 2 ^ t := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
      have hmulZ : ((2 ^ i : ℕ) : ℤ) * ((2 ^ (t - i) : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) := by
        exact_mod_cast hmul
      rw [Int.ofNat_sub h2ti, Nat.cast_add, Int.ofNat_sub (by omega : 3 ≤ 2 ^ t)]
      push_cast at hmulZ ⊢
      linarith
    rw [hidx, orientedDualSWPolyInt_ofNat] at hs
    exact hs.symm
  obtain ⟨hdeg_base, hlc_base⟩ := orientedDualSWPoly_two_pow_two_sub_two_leading (t - i) hti
  have hbase_ne : orientedDualSWPoly 2 (2 ^ (t - i) - 2) ≠ 0 := fun h0 ↦ by
    rw [h0, grassmannLex2.leadingCoeff_zero] at hlc_base; exact zero_ne_one hlc_base
  rw [hshift, grassmannLex2.degree_mul (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ hbase_ne),
    grassmannLex2.degree_pow, grassmannLex2.degree_X, grassmannLex2.degree_pow, hdeg_base,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one, smul_eq_mul, add_comm]
  congr 2
  have h1 : 1 ≤ 2 ^ (t - i - 1) := Nat.one_le_two_pow
  rw [Nat.mul_sub, mul_one, ← pow_add, show i + (t - i - 1) = t - 1 by omega]

/-- Leading coefficient of `orientedDualSWPoly 2 (2^t - 3 + 2^i)` for `t ≥ 2` and `i < t` under
`grassmannLex2` is `1`. -/
@[simp]
theorem grassmannLex2_leadingCoeff_gen2 {t i : ℕ} (ht : 2 ≤ t) (hi : i < t) :
    grassmannLex2.leadingCoeff (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i)) = 1 := by
  have hne : orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i) ≠ 0 := by
    intro h0
    have hdeg := grassmannLex2_degree_gen2 ht hi
    rw [h0, grassmannLex2.degree_zero] at hdeg
    have hval := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0 + d 1) hdeg.symm
    have h2 : 2 ^ i ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2' : 2 ≤ 2 ^ (t - 1) :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ t - 1))
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.zero_apply, add_zero, zero_add] at hval
    omega
  have hlc_ne : grassmannLex2.leadingCoeff (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i)) ≠ 0 :=
    grassmannLex2.leadingCoeff_ne_zero_iff.2 hne
  have hunit : IsUnit (grassmannLex2.leadingCoeff (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i))) :=
    isUnit_iff_ne_zero.2 hlc_ne
  exact congrArg Units.val (Subsingleton.elim hunit.unit 1)

private lemma gen2_ne_zero {t i : ℕ} (ht : 2 ≤ t) (hi : i < t) :
    orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i) ≠ 0 :=
  grassmannLex2.leadingCoeff_ne_zero_iff.1 (by rw [grassmannLex2_leadingCoeff_gen2 ht hi]; decide)

/-- For `t ≥ 2`, `grassmannGroebnerSet2 t` generates `orientedBorelIdealOfCodim (2^t - 3) 2`
`= (g_{2^t - 2}, g_{2^t - 1}, g_{2^t}) = (g_{2^t - 2}, g_{2^t - 1})` in `(ZMod 2)[w₂, w₃]`. -/
theorem span_grassmannGroebnerSet2_eq {t : ℕ} (ht : 2 ≤ t) :
    Ideal.span (grassmannGroebnerSet2 t) = orientedBorelIdealOfCodim (2 ^ t - 3) 2 := by
  have h4 : 4 ≤ 2 ^ t := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht)
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨i, _, rfl⟩
    exact orientedDualSWPoly_mem_orientedBorelIdealOfCodim (2 ^ t - 3) 2
      (by have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega)
  · rw [orientedBorelIdealOfCodim_def, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> dsimp only
    · refine Ideal.subset_span ⟨0, by simp; omega, by simp⟩
    · refine Ideal.subset_span ⟨1, by simp; omega, by simp⟩
    · have hrec := orientedDualSWPolyInt_two_recurrence (r := ((2 ^ t : ℕ) : ℤ)) (by omega)
      rw [orientedDualSWPolyInt_ofNat,
        show ((2 ^ t : ℕ) : ℤ) - 2 = ((2 ^ t - 2 : ℕ) : ℤ) by omega,
        show ((2 ^ t : ℕ) : ℤ) - 3 = ((2 ^ t - 3 : ℕ) : ℤ) by omega,
        orientedDualSWPolyInt_ofNat, orientedDualSWPolyInt_ofNat,
        orientedDualSWPoly_two_pow_two_sub_three ht, mul_zero, add_zero] at hrec
      rw [show 2 ^ t - 3 + 1 + 2 = 2 ^ t by omega, hrec]
      refine Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨0, by simp; omega,
          by dsimp only; congr 1; simp only [pow_zero]; omega⟩)

private lemma gen2_rec {t m : ℕ} (ht : 2 ≤ t) :
    X (1 : Fin 2) ^ (2 ^ m) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) +
        X (0 : Fin 2) ^ (2 ^ m) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 1)) =
      orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 2)) := by
  have h4 : 4 ≤ 2 ^ t := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht)
  have h4m : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hr : 3 * ((2 ^ m : ℕ) : ℤ) - 2 ≤ ((2 ^ t - 3 + 2 ^ (m + 2) : ℕ) : ℤ) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hnat : 3 * 2 ^ m ≤ 2 ^ t - 3 + 2 ^ (m + 2) := by omega
    have hZ : (3 : ℤ) * ((2 ^ m : ℕ) : ℤ) ≤ ((2 ^ t - 3 + 2 ^ (m + 2) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hrec := orientedDualSWPolyInt_two_recurrence_pow_two m hr
  rw [orientedDualSWPolyInt_ofNat,
    show ((2 ^ t - 3 + 2 ^ (m + 2) : ℕ) : ℤ) - 2 * ((2 ^ m : ℕ) : ℤ) =
      ((2 ^ t - 3 + 2 ^ (m + 1) : ℕ) : ℤ) by push_cast [h4m, h2m]; ring,
    show ((2 ^ t - 3 + 2 ^ (m + 2) : ℕ) : ℤ) - 3 * ((2 ^ m : ℕ) : ℤ) =
      ((2 ^ t - 3 + 2 ^ m : ℕ) : ℤ) by push_cast [h4m]; ring,
    orientedDualSWPolyInt_ofNat, orientedDualSWPolyInt_ofNat] at hrec
  rw [hrec, add_comm]

private lemma gen2_self {t : ℕ} (ht : 2 ≤ t) :
    orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ t) = 0 := by
  have h4 : 4 ≤ 2 ^ t := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht)
  rw [show 2 ^ t - 3 + 2 ^ t = 2 ^ (t + 1) - 3 by rw [pow_succ]; omega]
  exact orientedDualSWPoly_two_pow_two_sub_three (by omega)

private noncomputable def cpRem (t i j m : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
  X (0 : Fin 2) ^ (2 ^ m - 2 ^ i) * X (1 : Fin 2) ^ (2 ^ j - 2 ^ m) *
      orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) +
    X (0 : Fin 2) ^ (2 ^ j - 2 ^ i) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ j)

private noncomputable def cpTerm (t i j m : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
  X (0 : Fin 2) ^ (2 ^ m - 2 ^ i) * X (1 : Fin 2) ^ (2 ^ j - 2 ^ (m + 1)) *
    orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 2))

private lemma cpRem_self (t i j : ℕ) : cpRem t i j j = 0 := by
  simp [cpRem, CharTwo.add_self_eq_zero]

private lemma cpRem_step {t i j m : ℕ} (ht : 2 ≤ t) (him : i ≤ m) (hmj : m < j) :
    cpRem t i j m = cpTerm t i j m + cpRem t i j (m + 1) := by
  dsimp only [cpRem, cpTerm]
  rw [← gen2_rec ht]
  have hpow_im : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) him
  have hpow_mj : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hmj
  have hexp0 : (2 ^ m - 2 ^ i) + 2 ^ m = 2 ^ (m + 1) - 2 ^ i := by
    rw [← Nat.sub_add_comm hpow_im, pow_succ, mul_two]
  have hexp1 : (2 ^ j - 2 ^ (m + 1)) + 2 ^ m = 2 ^ j - 2 ^ m := by
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    have hpow_mj' : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hmj.le
    zify [hpow_mj, hpow_mj']
    have h2Z : ((2 ^ (m + 1) : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) + ((2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast h2
    push_cast at h2Z ⊢
    linarith
  set A := X (0 : Fin 2) ^ (2 ^ (m + 1) - 2 ^ i) * X (1 : Fin 2) ^ (2 ^ j - 2 ^ (m + 1)) *
    orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 1))
  have hmul :
      X (0 : Fin 2) ^ (2 ^ m - 2 ^ i) * X (1 : Fin 2) ^ (2 ^ j - 2 ^ (m + 1)) *
        (X 1 ^ 2 ^ m * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) +
          X 0 ^ 2 ^ m * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 1))) =
      X 0 ^ (2 ^ m - 2 ^ i) * X 1 ^ (2 ^ j - 2 ^ m) *
        orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) + A := by
    rw [mul_add]
    congr 1
    · calc X (0 : Fin 2) ^ (2 ^ m - 2 ^ i) * X 1 ^ (2 ^ j - 2 ^ (m + 1)) *
            (X 1 ^ 2 ^ m * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m))
          = X 0 ^ (2 ^ m - 2 ^ i) * (X 1 ^ (2 ^ j - 2 ^ (m + 1)) * X 1 ^ 2 ^ m) *
              orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) := by ring
        _ = _ := by rw [← pow_add, hexp1]
    · calc X (0 : Fin 2) ^ (2 ^ m - 2 ^ i) * X 1 ^ (2 ^ j - 2 ^ (m + 1)) *
            (X 0 ^ 2 ^ m * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 1)))
          = (X 0 ^ (2 ^ m - 2 ^ i) * X 0 ^ 2 ^ m) * X 1 ^ (2 ^ j - 2 ^ (m + 1)) *
              orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 1)) := by ring
        _ = A := by rw [← pow_add, hexp0]
  rw [hmul]
  have hAA : A + A = 0 := CharTwo.add_self_eq_zero A
  calc X 0 ^ (2 ^ m - 2 ^ i) * X 1 ^ (2 ^ j - 2 ^ m) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) +
        X 0 ^ (2 ^ j - 2 ^ i) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ j)
      = X 0 ^ (2 ^ m - 2 ^ i) * X 1 ^ (2 ^ j - 2 ^ m) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ m) +
          (A + A) + X 0 ^ (2 ^ j - 2 ^ i) * orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ j) := by
        rw [hAA, add_zero]
    _ = _ := by ring

private lemma cpTerm_degree {t i j m : ℕ} (ht : 2 ≤ t) (hm2 : m + 2 < t) :
    grassmannLex2.degree (cpTerm t i j m) =
      (Finsupp.single (0 : Fin 2) (2 ^ m - 2 ^ i) +
          Finsupp.single (1 : Fin 2) (2 ^ j - 2 ^ (m + 1))) +
        grassmannLex2.degree (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 2))) := by
  dsimp only [cpTerm]
  have h0ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ (2 ^ m - 2 ^ i) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  have h1ne : (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ (2 ^ j - 2 ^ (m + 1)) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ (2 ^ m - 2 ^ i) *
      X (1 : Fin 2) ^ (2 ^ j - 2 ^ (m + 1)) ≠ 0 := mul_ne_zero h0ne h1ne
  rw [grassmannLex2.degree_mul h1 (gen2_ne_zero ht hm2),
    grassmannLex2.degree_mul h0ne h1ne,
    grassmannLex2.degree_pow, grassmannLex2.degree_X, grassmannLex2.degree_pow,
    grassmannLex2.degree_X, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one]

private lemma cpTerm_degree_zero {t i j m : ℕ} (ht : 2 ≤ t) (him : i ≤ m) (hm2 : m + 2 < t) :
    (grassmannLex2.degree (cpTerm t i j m)) 0 = 2 ^ (t - 1) - 2 ^ i - 3 * 2 ^ m := by
  rw [cpTerm_degree ht hm2, grassmannLex2_degree_gen2 ht hm2]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  have hpow_im : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) him
  have hpow_m2 : 2 ^ (m + 2) ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  rw [h4] at hpow_m2 ⊢; omega

private lemma cpRem_eq_zero_of_ge {t i j m : ℕ} (ht : 2 ≤ t) (him : i ≤ m) (hmj : m ≤ j)
    (hj : j < t) (hmt : t ≤ m + 2) : cpRem t i j m = 0 := by
  rcases eq_or_lt_of_le hmj with rfl | hlt_mj
  · exact cpRem_self t i m
  · have hmt_eq : m + 2 = t := by omega
    have hmj1 : m + 1 = j := by omega
    rw [cpRem_step ht him hlt_mj, show cpTerm t i j m = 0 by
      dsimp only [cpTerm]; rw [hmt_eq, gen2_self ht, mul_zero], zero_add, hmj1, cpRem_self]

private lemma cpRem_support_and_isRemainder {t i j : ℕ} (ht : 2 ≤ t) (hj : j < t) :
    ∀ k m : ℕ, j - m = k → i ≤ m → m ≤ j →
      (∀ a ∈ (cpRem t i j m).support, a 0 ≤ 2 ^ (t - 1) - 2 ^ i - 3 * 2 ^ m) ∧
        grassmannLex2.IsRemainder (cpRem t i j m) (grassmannGroebnerSet2 t) 0 := by
  intro k
  induction k with
  | zero =>
    intro m hjm _ hmj
    have hm_eq : m = j := by omega
    subst hm_eq; rw [cpRem_self]
    exact ⟨fun a ha ↦ (Finset.notMem_empty a ha).elim, by simp⟩
  | succ k ih =>
    intro m hjm him hmj
    have hlt_mj : m < j := by omega
    obtain ⟨ih_supp, ih_rem⟩ := ih (m + 1) (by omega) (by omega) (by omega)
    have hsupp_term : ∀ a ∈ (cpTerm t i j m).support, a 0 ≤ 2 ^ (t - 1) - 2 ^ i - 3 * 2 ^ m := by
      intro a ha
      by_cases hm2 : m + 2 < t
      · have hle := grassmannLex2_le_iff.1 (grassmannLex2.le_degree ha)
        rw [cpTerm_degree_zero ht him hm2] at hle
        rcases hle with h | ⟨h, _⟩ <;> omega
      · exfalso
        have h0 : cpTerm t i j m = 0 := by
          dsimp only [cpTerm]; rw [show m + 2 = t by omega, gen2_self ht, mul_zero]
        rw [h0] at ha; exact Finset.notMem_empty a ha
    have hsupp_m : ∀ a ∈ (cpRem t i j m).support, a 0 ≤ 2 ^ (t - 1) - 2 ^ i - 3 * 2 ^ m := by
      intro a ha
      rw [cpRem_step ht him hlt_mj] at ha
      rcases Finset.mem_union.1 (support_add ha) with ha1 | ha2
      · exact hsupp_term a ha1
      · have hle := ih_supp a ha2
        have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    refine ⟨hsupp_m, ?_⟩
    by_cases hm2 : m + 2 < t
    · have hterm_ne : cpTerm t i j m ≠ 0 := by
        dsimp only [cpTerm]
        exact mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)))
          (gen2_ne_zero ht hm2)
      have hdeg_le : grassmannLex2.toWithBotSyn (grassmannLex2.withBotDegree (cpTerm t i j m)) ≤
          grassmannLex2.toWithBotSyn (grassmannLex2.withBotDegree (cpRem t i j m)) := by
        have hstep := cpRem_step ht him hlt_mj
        rcases eq_or_ne (cpRem t i j (m + 1)) 0 with hrem0 | hrem0
        · rw [hstep, hrem0, add_zero]
        · have hm3 : m + 3 < t := by
            by_contra! hge
            exact hrem0 (cpRem_eq_zero_of_ge ht (by omega) (by omega) hj hge)
          have hlt : grassmannLex2.degree (cpRem t i j (m + 1)) ≺[grassmannLex2]
              grassmannLex2.degree (cpTerm t i j m) := by
            rw [grassmannLex2_lt_iff]; left
            have hle_rem := ih_supp _ (grassmannLex2.degree_mem_support hrem0)
            rw [cpTerm_degree_zero ht him hm2]
            have h6 : 3 * 2 ^ (m + 1) = 6 * 2 ^ m := by rw [pow_succ]; ring
            have h8 : 8 * 2 ^ m ≤ 2 ^ (t - 1) := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m + 3 ≤ t - 1)
              have h8' : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
              omega
            have hpow_im : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) him
            have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
          have hrem_ne : cpRem t i j m ≠ 0 := fun h0 ↦ by
            rw [hstep] at h0
            have heq := CharTwo.add_eq_zero.1 h0
            rw [heq] at hlt; exact lt_irrefl _ hlt
          rw [(grassmannLex2.withBotDegree_eq_coe_degree_iff _).2 hterm_ne,
            (grassmannLex2.withBotDegree_eq_coe_degree_iff _).2 hrem_ne,
            toWithBotSyn_apply_coe, toWithBotSyn_apply_coe, WithBot.coe_le_coe, hstep,
            grassmannLex2.degree_add_of_lt hlt]
      have hsub_eq : cpRem t i j m - cpTerm t i j m = cpRem t i j (m + 1) := by
        rw [cpRem_step ht him hlt_mj, add_sub_cancel_left]
      refine IsRemainder.zero_of_sub_mul_of_isUnit
        (g := orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ (m + 2)))
        (q := X (0 : Fin 2) ^ (2 ^ m - 2 ^ i) * X (1 : Fin 2) ^ (2 ^ j - 2 ^ (m + 1)))
        ⟨m + 2, Finset.mem_coe.2 (Finset.mem_range.2 hm2), rfl⟩
        (fun h0 ↦ grassmannLex2.isUnit_leadingCoeff.2 h0)
        ?_ hdeg_le
      simpa only [cpTerm] using hsub_eq.symm ▸ ih_rem
    · rw [cpRem_eq_zero_of_ge ht him hmj hj (by omega)]; simp

private lemma sPolynomial_gen2_eq_cpRem {t i j : ℕ} (ht : 2 ≤ t) (hij : i < j) (hj : j < t) :
    grassmannLex2.sPolynomial (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ i))
      (orientedDualSWPoly 2 (2 ^ t - 3 + 2 ^ j)) = cpRem t i j i := by
  have hi : i < t := hij.trans hj
  rw [grassmannLex2.sPolynomial_def, grassmannLex2_degree_gen2 ht hi,
    grassmannLex2_degree_gen2 ht hj, grassmannLex2_leadingCoeff_gen2 ht hi,
    grassmannLex2_leadingCoeff_gen2 ht hj]
  have hpow_ij : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij.le
  have hpow_jt : 2 ^ j ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  set di : Fin 2 →₀ ℕ :=
    Finsupp.single (0 : Fin 2) (2 ^ (t - 1) - 2 ^ i) + Finsupp.single (1 : Fin 2) (2 ^ i - 1)
  set dj : Fin 2 →₀ ℕ :=
    Finsupp.single (0 : Fin 2) (2 ^ (t - 1) - 2 ^ j) + Finsupp.single (1 : Fin 2) (2 ^ j - 1)
  have h1 : di ⊔ dj - di = Finsupp.single (1 : Fin 2) (2 ^ j - 2 ^ i) := by
    ext k; fin_cases k <;> simp [di, dj] <;> omega
  have h2 : di ⊔ dj - dj = Finsupp.single (0 : Fin 2) (2 ^ j - 2 ^ i) := by
    ext k; fin_cases k <;> simp [di, dj] <;> omega
  rw [h1, h2, ← X_pow_eq_monomial, ← X_pow_eq_monomial, CharTwo.sub_eq_add]
  simp [cpRem]

/-- **Colović–Prvulović rank-3 Gröbner basis theorem.** For `t ≥ 2`, `grassmannGroebnerSet2 t` is
a `grassmannLex2`-Gröbner basis of `orientedBorelIdealOfCodim (2^t - 3) 2`. -/
theorem isGroebnerBasis_grassmannGroebnerSet2 {t : ℕ} (ht : 2 ≤ t) :
    grassmannLex2.IsGroebnerBasis (grassmannGroebnerSet2 t)
      (orientedBorelIdealOfCodim (2 ^ t - 3) 2) := by
  rw [← span_grassmannGroebnerSet2_eq ht]
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
    (fun _ _ hg0 ↦ grassmannLex2.isUnit_leadingCoeff.2 hg0) ?_
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [sPolynomial_gen2_eq_cpRem ht hij hj]
    exact (cpRem_support_and_isRemainder ht hj (j - i) i rfl le_rfl hij.le).2
  · simp
  · rw [isRemainder_sPolynomial_zero_comm, sPolynomial_gen2_eq_cpRem ht hji hi]
    exact (cpRem_support_and_isRemainder ht hi (i - j) j rfl le_rfl hji.le).2

/-- Standard monomials of `orientedBorelIdealOfCodim (2^t - 3) 2` under `grassmannLex2` are
precisely the exponent pairs in `grassmannExpSet t`. -/
theorem mem_standardMonomials_orientedBorelIdeal2_iff {t : ℕ} (ht : 2 ≤ t) {d : Fin 2 →₀ ℕ} :
    d ∈ grassmannLex2.standardMonomials (orientedBorelIdealOfCodim (2 ^ t - 3) 2) ↔
      (d 0, d 1) ∈ grassmannExpSet t := by
  rw [(isGroebnerBasis_grassmannGroebnerSet2 ht).mem_standardMonomials_iff, mem_grassmannExpSet_iff]
  have hle_iff (a b : ℕ) :
      Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b ≤ d ↔ a ≤ d 0 ∧ b ≤ d 1 := by
    rw [Finsupp.le_def]
    exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
      fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> simp [h0, h1]⟩
  constructor
  · intro hd i hi
    have h := hd _ ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), rfl⟩ (gen2_ne_zero ht hi)
    rwa [grassmannLex2_degree_gen2 ht hi, hle_iff, not_and_or, not_le, not_le] at h
  · rintro hd _ ⟨i, hi, rfl⟩ _
    rw [Finset.mem_coe, Finset.mem_range] at hi
    rw [grassmannLex2_degree_gen2 ht hi, hle_iff, not_and_or, not_le, not_le]
    exact hd i hi

/-- Explicit bijection between
`grassmannLex2.standardMonomials (orientedBorelIdealOfCodim (2^t - 3) 2)` and
`grassmannExpFinset t`. -/
noncomputable def standardMonomials2Equiv {t : ℕ} (ht : 2 ≤ t) :
    grassmannLex2.standardMonomials (orientedBorelIdealOfCodim (2 ^ t - 3) 2) ≃
      grassmannExpFinset t where
  toFun d := ⟨(d.1 0, d.1 1), (mem_grassmannExpFinset_iff (by omega)).2
    ((mem_standardMonomials_orientedBorelIdeal2_iff ht).1 d.2)⟩
  invFun p := ⟨Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2, by
    rw [mem_standardMonomials_orientedBorelIdeal2_iff ht]
    simpa using (mem_grassmannExpFinset_iff (by omega)).1 p.2⟩
  left_inv d := by apply Subtype.ext; ext k; fin_cases k <;> simp
  right_inv p := by rcases p with ⟨⟨b, c⟩, hp⟩; apply Subtype.ext; ext <;> simp

/-- Explicit `ZMod 2`-basis of
`MvPolynomial (Fin 2) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2^t - 3) 2` indexed by
`grassmannExpFinset t`. -/
noncomputable def orientedBorelQuotient2Basis {t : ℕ} (ht : 2 ≤ t) :
    Module.Basis (grassmannExpFinset t) (ZMod 2)
      (MvPolynomial (Fin 2) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2 ^ t - 3) 2) :=
  ((isGroebnerBasis_grassmannGroebnerSet2 ht).basisQuotient
    (fun _ _ hg0 ↦ grassmannLex2.isUnit_leadingCoeff.2 hg0)).reindex (standardMonomials2Equiv ht)

@[simp]
theorem orientedBorelQuotient2Basis_apply {t : ℕ} (ht : 2 ≤ t) (p : grassmannExpFinset t) :
    orientedBorelQuotient2Basis ht p =
      Ideal.Quotient.mk (orientedBorelIdealOfCodim (2 ^ t - 3) 2)
        (monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) 1) := by
  simp [orientedBorelQuotient2Basis, standardMonomials2Equiv]

/-- For `t ≥ 2`, the `ZMod 2`-dimension of the rank-3 oriented Borel quotient is
`(grassmannExpFinset t).card`. -/
theorem finrank_orientedBorelQuotient2_eq {t : ℕ} (ht : 2 ≤ t) :
    Module.finrank (ZMod 2)
        (MvPolynomial (Fin 2) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2 ^ t - 3) 2) =
      (grassmannExpFinset t).card := by
  rw [Module.finrank_eq_card_basis (orientedBorelQuotient2Basis ht), Fintype.card_coe]

/-! ### Rank-4 oriented Borel Gröbner basis (`Fin 3`, variables `w₂, w₃, w₄`) -/

/-- The rank-4 Gröbner generator set `{g_{2^t - 3 + 2^i} | 0 ≤ i < t} ∪ {g_{2^t}}` in
`(ZMod 2)[w₂, w₃, w₄]`. -/
noncomputable def grassmannGroebnerSet3 (t : ℕ) : Set (MvPolynomial (Fin 3) (ZMod 2)) :=
  insert (orientedDualSWPoly 3 (2 ^ t))
    ((fun i : ℕ ↦ orientedDualSWPoly 3 (2 ^ t - 3 + 2 ^ i)) '' (Finset.range t : Set ℕ))

theorem grassmannGroebnerSet3_def (t : ℕ) :
    grassmannGroebnerSet3 t =
      insert (orientedDualSWPoly 3 (2 ^ t))
        ((fun i : ℕ ↦ orientedDualSWPoly 3 (2 ^ t - 3 + 2 ^ i)) '' (Finset.range t : Set ℕ)) := rfl

private lemma grassmannGroebnerSet3_eq_insert_rename {t : ℕ} (ht : 2 ≤ t) :
    grassmannGroebnerSet3 t =
      insert (orientedDualSWPoly 3 (2 ^ t))
        (rename Fin.castSucc '' grassmannGroebnerSet2 t) := by
  ext p
  simp only [grassmannGroebnerSet3_def, grassmannGroebnerSet2_def, Set.mem_insert_iff,
    Set.mem_image, Finset.mem_coe, Finset.mem_range]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, (orientedDualSWPoly_three_sub_three_add_eq_rename_two ht hi).symm⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, orientedDualSWPoly_three_sub_three_add_eq_rename_two ht hi⟩

/-- Leading exponent of `orientedDualSWPoly 3 (2^t - 3 + 2^i)` under `grassmannLex3` is
`w₂^(2^(t-1) - 2^i) w₃^(2^i - 1)`. -/
@[simp]
theorem grassmannLex3_degree_gen3 {t i : ℕ} (ht : 2 ≤ t) (hi : i < t) :
    grassmannLex3.degree (orientedDualSWPoly 3 (2 ^ t - 3 + 2 ^ i)) =
      Finsupp.single (0 : Fin 3) (2 ^ (t - 1) - 2 ^ i) +
        Finsupp.single (1 : Fin 3) (2 ^ i - 1) := by
  rw [orientedDualSWPoly_three_sub_three_add_eq_rename_two ht hi,
    degree_rename (fun _ _ ↦ grassmannLex3_rename_castSucc_le_iff),
    grassmannLex2_degree_gen2 ht hi, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]
  rfl

/-- Leading exponent of `orientedDualSWPoly 3 (2^t)` under `grassmannLex3` is `w₄^(2^(t-2))`. -/
@[simp]
theorem grassmannLex3_degree_g_two_pow {t : ℕ} (ht : 2 ≤ t) :
    grassmannLex3.degree (orientedDualSWPoly 3 (2 ^ t)) =
      Finsupp.single (2 : Fin 3) (2 ^ (t - 2)) := by
  have hd_mem : Finsupp.single (2 : Fin 3) (2 ^ (t - 2)) ∈
      (orientedDualSWPoly 3 (2 ^ t)).support := by
    rw [mem_support_iff, coeff_orientedDualSWPoly_three_pow_two ht]; exact one_ne_zero
  refine grassmannLex3.toSyn.injective
    (le_antisymm (grassmannLex3.degree_le_iff.2 fun d hd ↦ ?_) (grassmannLex3.le_degree hd_mem))
  by_cases heq : d = Finsupp.single (2 : Fin 3) (2 ^ (t - 2))
  · subst heq; exact le_rfl
  · refine le_of_lt (grassmannLex3_lt_iff.2 (Or.inl ?_))
    have hle := orientedDualSWPoly_three_pow_two_support_le ht hd
    have hne : d 2 ≠ 2 ^ (t - 2) := fun h ↦
      heq ((orientedDualSWPoly_three_pow_two_support_eq_iff ht hd).1 h)
    simp only [Finsupp.single_eq_same]; omega

private lemma orientedDualSWPoly_three_pow_two_ne_zero {t : ℕ} (ht : 2 ≤ t) :
    orientedDualSWPoly 3 (2 ^ t) ≠ 0 := fun h0 ↦ by
  have h := coeff_orientedDualSWPoly_three_pow_two ht
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h; exact zero_ne_one h

/-- For `t ≥ 2`, `orientedBorelIdealOfCodim (2^t - 4) 3` equals
`Ideal.map (rename Fin.castSucc) (orientedBorelIdealOfCodim (2^t - 3) 2) ⊔ Ideal.span {g_{2^t}}`. -/
theorem orientedBorelIdealOfCodim_three_eq_sup {t : ℕ} (ht : 2 ≤ t) :
    orientedBorelIdealOfCodim (2 ^ t - 4) 3 =
      Ideal.map (rename Fin.castSucc) (orientedBorelIdealOfCodim (2 ^ t - 3) 2) ⊔
        Ideal.span {orientedDualSWPoly 3 (2 ^ t)} := by
  have h4 : 4 ≤ 2 ^ t := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ht)
  rw [orientedBorelIdealOfCodim_three_pow_two_sub_four ht, ← span_grassmannGroebnerSet2_eq ht,
    Ideal.map_span, sup_comm, ← Ideal.span_insert, ← grassmannGroebnerSet3_eq_insert_rename ht]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro p (rfl | rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _
        ⟨0, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)),
          by dsimp only; congr 1; simp only [pow_zero]; omega⟩)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _
        ⟨1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)),
          by dsimp only; congr 1; simp only [pow_one]; omega⟩)
    · exact Ideal.subset_span (Set.mem_insert _ _)
  · rintro _ (rfl | ⟨i, _, rfl⟩)
    · exact Ideal.subset_span (by simp)
    · rw [← orientedBorelIdealOfCodim_three_pow_two_sub_four ht]
      exact orientedDualSWPoly_mem_orientedBorelIdealOfCodim (2 ^ t - 4) 3
        (by have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega)

/-- For `t ≥ 2`, `grassmannGroebnerSet3 t` generates `orientedBorelIdealOfCodim (2^t - 4) 3`. -/
theorem span_grassmannGroebnerSet3_eq {t : ℕ} (ht : 2 ≤ t) :
    Ideal.span (grassmannGroebnerSet3 t) = orientedBorelIdealOfCodim (2 ^ t - 4) 3 := by
  rw [orientedBorelIdealOfCodim_three_eq_sup ht, grassmannGroebnerSet3_eq_insert_rename ht,
    Ideal.span_insert, ← Ideal.map_span, span_grassmannGroebnerSet2_eq ht, sup_comm]

/-- **Rank-4 oriented Borel Gröbner basis theorem.** For `t ≥ 2`, `grassmannGroebnerSet3 t` is a
`grassmannLex3`-Gröbner basis of `orientedBorelIdealOfCodim (2^t - 4) 3`. -/
theorem isGroebnerBasis_grassmannGroebnerSet3 {t : ℕ} (ht : 2 ≤ t) :
    grassmannLex3.IsGroebnerBasis (grassmannGroebnerSet3 t)
      (orientedBorelIdealOfCodim (2 ^ t - 4) 3) := by
  rw [grassmannGroebnerSet3_eq_insert_rename ht, orientedBorelIdealOfCodim_three_eq_sup ht]
  exact isGroebnerBasis_insert_monic (fun _ _ ↦ grassmannLex3_rename_castSucc_le_iff)
    (isGroebnerBasis_grassmannGroebnerSet2 ht) (grassmannLex3_degree_g_two_pow ht)

/-- Standard monomials of `orientedBorelIdealOfCodim (2^t - 4) 3` under `grassmannLex3` are
precisely those `d : Fin 3 →₀ ℕ` with `d 2 < 2^(t - 2)` and `(d 0, d 1) ∈ grassmannExpSet t`. -/
theorem mem_standardMonomials_orientedBorelIdeal3_iff {t : ℕ} (ht : 2 ≤ t) {d : Fin 3 →₀ ℕ} :
    d ∈ grassmannLex3.standardMonomials (orientedBorelIdealOfCodim (2 ^ t - 4) 3) ↔
      d 2 < 2 ^ (t - 2) ∧ (d 0, d 1) ∈ grassmannExpSet t := by
  rw [orientedBorelIdealOfCodim_three_eq_sup ht,
    mem_standardMonomials_insert_monic_iff (fun _ _ ↦ grassmannLex3_rename_castSucc_le_iff)
      (isGroebnerBasis_grassmannGroebnerSet2 ht) (orientedDualSWPoly_three_pow_two_ne_zero ht)
      (grassmannLex3_degree_g_two_pow ht),
    mem_standardMonomials_orientedBorelIdeal2_iff ht]
  rfl

/-- Explicit bijection between the standard monomials of `orientedBorelIdealOfCodim (2^t - 4) 3`
and `Fin (2 ^ (t - 2)) × grassmannExpFinset t`. -/
noncomputable def standardMonomials3Equiv {t : ℕ} (ht : 2 ≤ t) :
    grassmannLex3.standardMonomials (orientedBorelIdealOfCodim (2 ^ t - 4) 3) ≃
      Fin (2 ^ (t - 2)) × grassmannExpFinset t where
  toFun d :=
    let hd := (mem_standardMonomials_orientedBorelIdeal3_iff ht).1 d.2
    (⟨d.1 2, hd.1⟩, ⟨(d.1 0, d.1 1), (mem_grassmannExpFinset_iff (by omega)).2 hd.2⟩)
  invFun p :=
    ⟨Finsupp.single 0 p.2.1.1 + Finsupp.single 1 p.2.1.2 + Finsupp.single 2 p.1.1, by
      rw [mem_standardMonomials_orientedBorelIdeal3_iff ht]
      refine ⟨by simp, ?_⟩
      simpa using (mem_grassmannExpFinset_iff (by omega)).1 p.2.2⟩
  left_inv d := by apply Subtype.ext; ext k; fin_cases k <;> simp
  right_inv p := by
    rcases p with ⟨⟨d2, hd2⟩, ⟨⟨b, c⟩, hbc⟩⟩
    apply Prod.ext
    · apply Fin.ext; simp
    · apply Subtype.ext; ext <;> simp

/-- Explicit `ZMod 2`-basis of
`MvPolynomial (Fin 3) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2^t - 4) 3` consisting of cosets of
`w₂^b w₃^c w₄^d` for `d < 2^(t - 2)` and `(b, c) ∈ grassmannExpFinset t`. -/
noncomputable def orientedBorelQuotient3Basis {t : ℕ} (ht : 2 ≤ t) :
    Module.Basis (Fin (2 ^ (t - 2)) × grassmannExpFinset t) (ZMod 2)
      (MvPolynomial (Fin 3) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2 ^ t - 4) 3) :=
  ((isGroebnerBasis_grassmannGroebnerSet3 ht).basisQuotient
    (fun _ _ hg0 ↦ grassmannLex3.isUnit_leadingCoeff.2 hg0)).reindex (standardMonomials3Equiv ht)

@[simp]
theorem orientedBorelQuotient3Basis_apply {t : ℕ} (ht : 2 ≤ t)
    (p : Fin (2 ^ (t - 2)) × grassmannExpFinset t) :
    orientedBorelQuotient3Basis ht p =
      Ideal.Quotient.mk (orientedBorelIdealOfCodim (2 ^ t - 4) 3)
        (monomial
          (Finsupp.single 0 p.2.1.1 + Finsupp.single 1 p.2.1.2 + Finsupp.single 2 p.1.1) 1) := by
  simp [orientedBorelQuotient3Basis, standardMonomials3Equiv]

/-- For `t ≥ 2`, the `ZMod 2`-dimension of the rank-4 oriented Borel quotient is
`2^(t - 2) * (grassmannExpFinset t).card`. -/
theorem finrank_orientedBorelQuotient3_eq {t : ℕ} (ht : 2 ≤ t) :
    Module.finrank (ZMod 2)
        (MvPolynomial (Fin 3) (ZMod 2) ⧸ orientedBorelIdealOfCodim (2 ^ t - 4) 3) =
      2 ^ (t - 2) * (grassmannExpFinset t).card := by
  rw [orientedBorelIdealOfCodim_three_eq_sup ht,
    finrank_quotient_insert_monic (fun _ _ ↦ grassmannLex3_rename_castSucc_le_iff)
      (isGroebnerBasis_grassmannGroebnerSet2 ht) (orientedDualSWPoly_three_pow_two_ne_zero ht)
      (grassmannLex3_degree_g_two_pow ht),
    finrank_orientedBorelQuotient2_eq ht]

/-- Concrete witness at `t = 3`: the rank-4 oriented Borel quotient
`(ZMod 2)[w₂, w₃, w₄] ⧸ (g₆, g₇, g₈)` has `ZMod 2`-dimension `14`. -/
theorem finrank_orientedBorelQuotient3_three :
    Module.finrank (ZMod 2)
      (MvPolynomial (Fin 3) (ZMod 2) ⧸ orientedBorelIdealOfCodim 4 3) = 14 := by
  have h := finrank_orientedBorelQuotient3_eq (t := 3) (by decide)
  simpa [card_grassmannExpFinset_three] using h

end AlgebraicTopology
