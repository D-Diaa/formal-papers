/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equidimensionality, Flat Reducedness, Generic Smoothness, and Unitary Patching in Rank Three

Algebraic and linear-algebraic foundations of local ordinary lifting rings and global unitary
patching dimension balance in rank three:

1. **Flag resolution and tangent dimension**: split places `w ∣ ℓ` (`ℓ ≥ 5`, `d_w = e_w f_w`),
   regular weights `λ_3 < λ_2 < λ_1`, `gl_3(R) ≃ b_3(R) × n_3^-(R)`, Bruhat chart `L ↦ I_3 + L`,
   and exact `finrank` `9 + 3 d_w` of `M_3(K) × (n_3^-(K))^{d_w}`.
2. **Flat reduced ordinary quotient**: `I_{π^∞}(R)`, saturated ideal `I_{π, nil}(R)`, injectivity
   of `π` on `R ⧸ I_{π, nil}(R)`, `IsReduced`, and `((R ⧸ I_{ℓ, nil}(R)) →+* K) ≃ (R →+* K)`.
3. **Generic smoothness and base change**: Borel flag uniqueness at regular weights, bijective flag
   differential, square-zero lifting for `MvPowerSeries`, and base-change scaling `10 + 3 e_w f_w`.
4. **Global CM `U(3)` patching balance**: split-place sum `9 s + 3 g^+`, skew/symmetric eigenspaces
   of dimensions `3` and `6`, and odd-multiplier Greenberg-Wiles cancellation `3 g^+ - 3 g^+ = 0`.
5. **Ground evaluations and sharpness**: primes `ℓ = 5, 7, 11` and five sharpness obstructions.

## References

* D. Geraghty (2019), *Modularity lifting theorems for ordinary Galois representations*,
  Math. Ann. **373**, 1341-1427, Section 3.3 (3.3.3 and 3.3.4).
* J. Thorne (2012), *On the automorphy of l-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11**, 855-920, Section 3.3 and Theorem 7.1.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.OrdinaryWeightG3

/-! ### Section 1: Flag-Variety Resolution and Multi-Embedding Tangent Dimension -/

/-- Local split-place invariants above an odd prime `ℓ = 2 * primeShift + 5 ≥ 5`. -/
structure OrdSplitPlace where
  /-- Nonnegative shift determining the odd prime `ℓ = 2 * primeShift + 5`. -/
  primeShift : ℕ
  /-- Nonnegative shift determining the ramification index `e_w = ramShift + 1`. -/
  ramShift : ℕ
  /-- Nonnegative shift determining the inertial degree `f_w = inertShift + 1`. -/
  inertShift : ℕ

/-- Extensionality for `OrdSplitPlace` across its three shift coordinates. -/
@[scoped ext] theorem OrdSplitPlace.ext {p₁ p₂ : OrdSplitPlace} (hp : p₁.primeShift = p₂.primeShift)
    (hr : p₁.ramShift = p₂.ramShift) (hi : p₁.inertShift = p₂.inertShift) : p₁ = p₂ := by
  rcases p₁ with ⟨_, _, _⟩
  rcases p₂ with ⟨_, _, _⟩
  subst hp hr hi
  rfl

/-- Odd residue characteristic parameter `ℓ = 2 * p.primeShift + 5 ≥ 5` at `p`. -/
def ordResPrime (p : OrdSplitPlace) : ℕ := 2 * p.primeShift + 5

/-- Local ramification index `e_w = p.ramShift + 1 ≥ 1` at `p`. -/
def ordRamIdx (p : OrdSplitPlace) : ℕ := p.ramShift + 1

/-- Local inertial degree `f_w = p.inertShift + 1 ≥ 1` at `p`. -/
def ordInertDeg (p : OrdSplitPlace) : ℕ := p.inertShift + 1

/-- Local field degree `d_w = [F_w : ℚ_ℓ] = e_w * f_w ≥ 1` at `p`. -/
def ordLocalDeg (p : OrdSplitPlace) : ℕ := ordRamIdx p * ordInertDeg p

/-- Framed generic-fiber ordinary tangent dimension `9 + 3 * d_w` in rank three at `p`. -/
def ordGenericTangentDim3 (p : OrdSplitPlace) : ℕ := 9 + 3 * ordLocalDeg p

/-- Local framed ordinary lifting ring Krull dimension `1 + 9 + 3 * d_w = 10 + 3 * d_w`. -/
def ordKrullDim3 (p : OrdSplitPlace) : ℕ := 1 + ordGenericTangentDim3 p

/-- Positivity and oddness invariants of a local split place `p : OrdSplitPlace`. -/
theorem ordSplitPlace_pos_and_odd (p : OrdSplitPlace) :
    5 ≤ ordResPrime p ∧ Odd (ordResPrime p) ∧ 1 ≤ ordRamIdx p ∧ 1 ≤ ordInertDeg p := by
  dsimp only [ordResPrime, ordRamIdx, ordInertDeg]
  exact ⟨by omega, ⟨p.primeShift + 2, by omega⟩, by omega, by omega⟩

/-- Positivity of `ordLocalDeg` and explicit `10 + 3 * (e_w * f_w)` form of `ordKrullDim3`. -/
theorem ordLocalDeg_and_krullDim3_eq (p : OrdSplitPlace) :
    1 ≤ ordLocalDeg p ∧ 12 ≤ ordGenericTangentDim3 p ∧
      ordKrullDim3 p = 10 + 3 * (ordRamIdx p * ordInertDeg p) := by
  have hd : 1 ≤ ordLocalDeg p :=
    Nat.mul_le_mul (ordSplitPlace_pos_and_odd p).2.2.1 (ordSplitPlace_pos_and_odd p).2.2.2
  dsimp only [ordKrullDim3, ordGenericTangentDim3, ordLocalDeg] at hd ⊢
  exact ⟨hd, by omega, by omega⟩

/-- Strictly ordered regular Hodge-Tate cocharacter weight triple `λ_3 < λ_2 < λ_1` in `ℤ`. -/
structure OrdRegularWeight3 where
  /-- Lowest cocharacter weight `λ_3 ∈ ℤ`. -/
  lowestWt : ℤ
  /-- Nonnegative shift for the lower gap `λ_2 - λ_3 = lowerGapShift + 1 ≥ 1`. -/
  lowerGapShift : ℕ
  /-- Nonnegative shift for the upper gap `λ_1 - λ_2 = upperGapShift + 1 ≥ 1`. -/
  upperGapShift : ℕ

/-- Extensionality for `OrdRegularWeight3`. -/
@[scoped ext] theorem OrdRegularWeight3.ext {w₁ w₂ : OrdRegularWeight3}
    (hl : w₁.lowestWt = w₂.lowestWt) (hg₁ : w₁.lowerGapShift = w₂.lowerGapShift)
    (hg₂ : w₁.upperGapShift = w₂.upperGapShift) : w₁ = w₂ := by
  rcases w₁ with ⟨_, _, _⟩
  rcases w₂ with ⟨_, _, _⟩
  subst hl hg₁ hg₂
  rfl

/-- Lowest cocharacter component `λ_3` of `w : OrdRegularWeight3`. -/
def ordWeight3 (w : OrdRegularWeight3) : ℤ := w.lowestWt

/-- Middle cocharacter component `λ_2 = λ_3 + (lowerGapShift + 1)` of `w : OrdRegularWeight3`. -/
def ordWeight2 (w : OrdRegularWeight3) : ℤ := w.lowestWt + (w.lowerGapShift + 1 : ℤ)

/-- Highest cocharacter component `λ_1 = λ_2 + (upperGapShift + 1)` of `w : OrdRegularWeight3`. -/
def ordWeight1 (w : OrdRegularWeight3) : ℤ := ordWeight2 w + (w.upperGapShift + 1 : ℤ)

/-- Strict dominance `λ_3 < λ_2 < λ_1` of any `w : OrdRegularWeight3`. -/
theorem ordRegularWeight3_strict_lt (w : OrdRegularWeight3) :
    ordWeight3 w < ordWeight2 w ∧ ordWeight2 w < ordWeight1 w ∧ ordWeight3 w < ordWeight1 w := by
  dsimp only [ordWeight1, ordWeight2, ordWeight3]
  omega

/-- Unique parameterization of strictly ordered integer triples `a₃ < a₂ < a₁`. -/
theorem existsUnique_ordRegularWeight3_of_lt {a₁ a₂ a₃ : ℤ} (h32 : a₃ < a₂) (h21 : a₂ < a₁) :
    ∃! w : OrdRegularWeight3, ordWeight1 w = a₁ ∧ ordWeight2 w = a₂ ∧ ordWeight3 w = a₃ := by
  obtain ⟨g₁, hg₁⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a₂ - a₃ - 1)
  obtain ⟨g₂, hg₂⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a₁ - a₂ - 1)
  refine ⟨⟨a₃, g₁, g₂⟩, ?_, ?_⟩
  · dsimp only [ordWeight1, ordWeight2, ordWeight3]
    exact ⟨by linarith, by linarith, rfl⟩
  · rintro ⟨l, s₁, s₂⟩ ⟨h₁, h₂, h₃⟩
    dsimp only [ordWeight1, ordWeight2, ordWeight3] at h₁ h₂ h₃
    exact OrdRegularWeight3.ext h₃
      (Nat.cast_inj.mp (by linarith : (s₁ : ℤ) = (g₁ : ℤ)))
      (Nat.cast_inj.mp (by linarith : (s₂ : ℤ) = (g₂ : ℤ)))

/-- Parity of `n * (n + 1)` for every natural number `n : ℕ`. -/
theorem even_mul_succ_rank (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Parity of `n * (n - 1)` for every positive rank `1 ≤ n`. -/
theorem even_mul_pred_rank_of_one_le {n : ℕ} (hn : 1 ≤ n) : Even (n * (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : (1 + m) - 1 = m := by omega
  rw [hsub, Nat.mul_comm]
  simpa [Nat.add_comm] using even_mul_succ_rank m

/-- General rank-`n` parity-guarded flag and Borel dimension identity across `d` embeddings. -/
theorem ordFramedFlagRankFormula {n d : ℕ} (hn : 1 ≤ n) :
    Even (n * (n - 1)) ∧ (n * (n - 1) / 2) + (n * (n - 1) / 2) = n * (n - 1) ∧
      n + (n * (n - 1) / 2) + (n * (n - 1) / 2) = n ^ 2 ∧
      n ^ 2 + (n * (n - 1) / 2) * d = (n ^ 2 * 2 + n * (n - 1) * d) / 2 := by
  obtain ⟨k, hk⟩ := even_mul_pred_rank_of_one_le hn
  have hdiv : n * (n - 1) / 2 = k := by omega
  refine ⟨⟨k, hk⟩, by omega, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsub : (1 + m) - 1 = m := by omega
    rw [hdiv]
    rw [hsub] at hk
    nlinarith
  · rw [hdiv, hk]
    have hnum : n ^ 2 * 2 + (k + k) * d = 2 * (n ^ 2 + k * d) := by ring
    rw [hnum, Nat.mul_div_right _ (by norm_num)]

/-- Specialization of the rank-`n` framed flag formula at `n = 3`. -/
theorem ordGenericTangentDim3_eq_rank3_formula (p : OrdSplitPlace) :
    ordGenericTangentDim3 p = 3 ^ 2 + (3 * (3 - 1) / 2) * ordLocalDeg p := by
  dsimp only [ordGenericTangentDim3]
  norm_num

/-- Upper-triangular Borel Lie submodule `b_3(R) ⊆ M_3(R)`. -/
def ordBorelSubmodule3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {B | ∀ i j : Fin 3, j < i → B i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]

/-- Simp membership test for `ordBorelSubmodule3`. -/
@[scoped simp] theorem mem_ordBorelSubmodule3_iff {R : Type*} [CommRing R]
    (B : Matrix (Fin 3) (Fin 3) R) :
    B ∈ ordBorelSubmodule3 R ↔ ∀ i j : Fin 3, j < i → B i j = 0 := Iff.rfl

/-- `ordBorelSubmodule3 R` contains `1` and is closed under matrix multiplication. -/
theorem one_and_mul_mem_ordBorelSubmodule3 (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 3) (Fin 3) R) ∈ ordBorelSubmodule3 R ∧
      (∀ A B : Matrix (Fin 3) (Fin 3) R,
        A ∈ ordBorelSubmodule3 R → B ∈ ordBorelSubmodule3 R → A * B ∈ ordBorelSubmodule3 R) := by
  refine ⟨fun i j hij ↦ Matrix.one_apply_ne (ne_of_gt hij), fun A B hA hB i j hij ↦ ?_⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : k < i
  · rw [hA i k hik, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij (le_of_not_gt hik)), mul_zero]

/-- Opposite strictly lower-triangular unipotent Lie submodule `n_3^-(R) ⊆ M_3(R)`. -/
def ordOppUnipSubmodule3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {L | ∀ i j : Fin 3, i ≤ j → L i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {L₁ L₂} h₁ h₂ i j hij := by simp [h₁ i j hij, h₂ i j hij]
  smul_mem' c {L} hL i j hij := by simp [hL i j hij]

/-- Simp membership test for `ordOppUnipSubmodule3`. -/
@[scoped simp] theorem mem_ordOppUnipSubmodule3_iff {R : Type*} [CommRing R]
    (L : Matrix (Fin 3) (Fin 3) R) :
    L ∈ ordOppUnipSubmodule3 R ↔ ∀ i j : Fin 3, i ≤ j → L i j = 0 := Iff.rfl

/-- Every matrix in `ordOppUnipSubmodule3 R` is `3`-step nilpotent (`L^3 = 0`). -/
theorem pow_three_eq_zero_ordOppUnip3 {R : Type*} [CommRing R]
    (L : ordOppUnipSubmodule3 R) : L.1 ^ 3 = 0 := by
  have hsq : ∀ i j : Fin 3, i.1 ≤ j.1 + 1 → (L.1 ^ 2) i j = 0 := fun i j hij ↦ by
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 ≤ k.1
    · rw [L.2 i k hik, zero_mul]
    · rw [L.2 k j (show k.1 ≤ j.1 by omega), mul_zero]
  rw [pow_succ L.1 2]
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i.1 ≤ k.1 + 1
  · rw [hsq i k hik, zero_mul]
  · have hi : i.1 < 3 := i.isLt
    rw [L.2 k j (show k.1 ≤ j.1 by omega), mul_zero]

/-- Upper-triangular projection of a `3 × 3` matrix onto `ordBorelSubmodule3 R`. -/
def ordUpperPart3 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) : ordBorelSubmodule3 R :=
  ⟨Matrix.of fun i j ↦ if i ≤ j then X i j else 0, fun _ _ hij ↦ by simp [not_le_of_gt hij]⟩

/-- Strictly lower-triangular projection of a `3 × 3` matrix onto `ordOppUnipSubmodule3 R`. -/
def ordStrictLowerPart3 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    ordOppUnipSubmodule3 R :=
  ⟨Matrix.of fun i j ↦ if j < i then X i j else 0, fun _ _ hij ↦ by simp [not_lt_of_ge hij]⟩

/-- Direct-sum `R`-linear isomorphism `gl_3(R) ≃ₗ[R] b_3(R) × n_3^-(R)`. -/
def ordGl3BorelOppEquiv (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) R ≃ₗ[R] ordBorelSubmodule3 R × ordOppUnipSubmodule3 R where
  toFun X := (ordUpperPart3 X, ordStrictLowerPart3 X)
  map_add' X Y := by
    refine Prod.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_)) (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    · by_cases hij : i ≤ j
      all_goals simp [ordUpperPart3, hij]
    · by_cases hij : j < i
      all_goals simp [ordStrictLowerPart3, hij]
  map_smul' c X := by
    refine Prod.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_)) (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    · by_cases hij : i ≤ j
      all_goals simp [ordUpperPart3, hij]
    · by_cases hij : j < i
      all_goals simp [ordStrictLowerPart3, hij]
  invFun P := P.1.1 + P.2.1
  left_inv X := Matrix.ext fun i j ↦ by
    by_cases hij : i ≤ j
    · simp [ordUpperPart3, ordStrictLowerPart3, hij, not_lt_of_ge hij]
    · simp [ordUpperPart3, ordStrictLowerPart3, hij, lt_of_not_ge hij]
  right_inv P := by
    rcases P with ⟨B, L⟩
    refine Prod.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_)) (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    · by_cases hij : i ≤ j
      · simp [ordUpperPart3, hij, L.2 i j hij]
      · simp [ordUpperPart3, hij, B.2 i j (lt_of_not_ge hij)]
    · by_cases hij : j < i
      · simp [ordStrictLowerPart3, hij, B.2 i j hij]
      · simp [ordStrictLowerPart3, hij, L.2 i j (le_of_not_gt hij)]

/-- Complementary direct-sum properties of `ordBorelSubmodule3 R` and `ordOppUnipSubmodule3 R`. -/
theorem ordGl3BorelOpp_splitting (R : Type*) [CommRing R] :
    Function.Bijective (ordGl3BorelOppEquiv R) ∧
      Disjoint (ordBorelSubmodule3 R) (ordOppUnipSubmodule3 R) ∧
      ordBorelSubmodule3 R ⊔ ordOppUnipSubmodule3 R = ⊤ ∧
      (∀ X : Matrix (Fin 3) (Fin 3) R, (ordUpperPart3 X).1 + (ordStrictLowerPart3 X).1 = X) := by
  refine ⟨(ordGl3BorelOppEquiv R).bijective, ?_, ?_, fun X ↦ (ordGl3BorelOppEquiv R).left_inv X⟩
  · rw [Submodule.disjoint_def]
    intro X hB hL
    ext i j
    by_cases hij : i ≤ j
    · exact hL i j hij
    · exact hB i j (lt_of_not_ge hij)
  · rw [eq_top_iff]
    intro X _
    rw [← (ordGl3BorelOppEquiv R).left_inv X]
    exact Submodule.add_mem_sup (ordUpperPart3 X).2 (ordStrictLowerPart3 X).2

/-- Explicit `6`-coordinate `R`-linear equivalence `(Fin 6 → R) ≃ₗ[R] ordBorelSubmodule3 R`. -/
def ordBorelCoordEquiv3 (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] ordBorelSubmodule3 R where
  toFun u :=
    ⟨Matrix.of ![![u 0, u 1, u 2], ![0, u 3, u 4], ![0, 0, u 5]], fun i j ↦ by
      fin_cases i
      all_goals fin_cases j
      all_goals intro hij
      all_goals first | rfl | exact absurd hij (by decide)⟩
  map_add' u v := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_smul' c u := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  invFun B := ![B.1 0 0, B.1 0 1, B.1 0 2, B.1 1 1, B.1 1 2, B.1 2 2]
  left_inv u := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  right_inv B := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals first | rfl | exact (B.2 _ _ (by decide)).symm

/-- Explicit `3`-coordinate `R`-linear equivalence `(Fin 3 → R) ≃ₗ[R] ordOppUnipSubmodule3 R`. -/
def ordOppUnipCoordEquiv3 (R : Type*) [CommRing R] : (Fin 3 → R) ≃ₗ[R] ordOppUnipSubmodule3 R where
  toFun v :=
    ⟨Matrix.of ![![0, 0, 0], ![v 0, 0, 0], ![v 1, v 2, 0]], fun i j ↦ by
      fin_cases i
      all_goals fin_cases j
      all_goals intro hij
      all_goals first | rfl | exact absurd hij (by decide)⟩
  map_add' u v := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_smul' c v := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  invFun L := ![L.1 1 0, L.1 2 0, L.1 2 1]
  left_inv v := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  right_inv L := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals first | rfl | exact (L.2 _ _ (by decide)).symm

/-- Exact dimensions `6` and `3` of `ordBorelSubmodule3 K` and `ordOppUnipSubmodule3 K`. -/
theorem finrank_ordBorel_and_ordOppUnip3 (K : Type*) [Field K] :
    Module.Finite K (ordBorelSubmodule3 K) ∧ Module.Finite K (ordOppUnipSubmodule3 K) ∧
      Module.finrank K (ordBorelSubmodule3 K) = 6 ∧
      Module.finrank K (ordOppUnipSubmodule3 K) = 3 := by
  refine ⟨Module.Finite.equiv (ordBorelCoordEquiv3 K),
    Module.Finite.equiv (ordOppUnipCoordEquiv3 K), ?_, ?_⟩
  · rw [← (ordBorelCoordEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · rw [← (ordOppUnipCoordEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Exact `finrank` `9 + 3 * d_w` of the `d_w`-embedding framed flag tangent module over `K`. -/
theorem finrank_ordFramedFlagTangent3 (K : Type*) [Field K] (p : OrdSplitPlace) :
    Module.Finite K (Matrix (Fin 3) (Fin 3) K × (Fin (ordLocalDeg p) → ordOppUnipSubmodule3 K)) ∧
      Module.finrank K
        (Matrix (Fin 3) (Fin 3) K × (Fin (ordLocalDeg p) → ordOppUnipSubmodule3 K)) =
        ordGenericTangentDim3 p := by
  obtain ⟨_, hLfin, _, hLdim⟩ := finrank_ordBorel_and_ordOppUnip3 K
  have : Module.Finite K (ordOppUnipSubmodule3 K) := hLfin
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Module.finrank_pi_fintype,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hLdim]
  dsimp only [ordGenericTangentDim3]
  ring

/-- Truncated geometric-series inverse matrix `I_3 - L + L^2` for `L ∈ ordOppUnipSubmodule3 R`. -/
def ordBigCellInvMat3 {R : Type*} [CommRing R] (L : ordOppUnipSubmodule3 R) :
    Matrix (Fin 3) (Fin 3) R := 1 - L.1 + L.1 ^ 2

/-- Two-sided inverse identities `(1 + L) * (1 - L + L^2) = 1` and `(1 - L + L^2) * (1 + L) = 1`. -/
theorem ordBigCellInvMat3_mul_identities {R : Type*} [CommRing R] (L : ordOppUnipSubmodule3 R) :
    (1 + L.1) * ordBigCellInvMat3 L = 1 ∧ ordBigCellInvMat3 L * (1 + L.1) = 1 := by
  have h3 : L.1 ^ 3 = 0 := pow_three_eq_zero_ordOppUnip3 L
  refine ⟨?_, ?_⟩
  · calc
      (1 + L.1) * (1 - L.1 + L.1 ^ 2) = 1 + L.1 ^ 3 := by noncomm_ring
      _ = 1 := by rw [h3, add_zero]
  · calc
      (1 - L.1 + L.1 ^ 2) * (1 + L.1) = 1 + L.1 ^ 3 := by noncomm_ring
      _ = 1 := by rw [h3, add_zero]

/-- Open Bruhat big-cell chart `n_3^-(R) → GL_3(R)` sending `L ↦ I_3 + L`. -/
def ordBigCellGl3 (R : Type*) [CommRing R] (L : ordOppUnipSubmodule3 R) :
    Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨1 + L.1, ordBigCellInvMat3 L,
    (ordBigCellInvMat3_mul_identities L).1, (ordBigCellInvMat3_mul_identities L).2⟩

/-- Simp coercion of `ordBigCellGl3 R L` to `M_3(R)`. -/
@[scoped simp] theorem coe_ordBigCellGl3 {R : Type*} [CommRing R] (L : ordOppUnipSubmodule3 R) :
    (ordBigCellGl3 R L : Matrix (Fin 3) (Fin 3) R) = 1 + L.1 := rfl

/-- Simp unfolding of the explicit inverse matrix field `(ordBigCellGl3 R L).inv` in `GL_3(R)`. -/
@[scoped simp] theorem inv_val_ordBigCellGl3 {R : Type*} [CommRing R] (L : ordOppUnipSubmodule3 R) :
    (ordBigCellGl3 R L).inv = ordBigCellInvMat3 L := rfl

/-- The Bruhat big-cell chart maps `0 ↦ 1` and is injective over every commutative ring `R`. -/
theorem ordBigCellGl3_zero_and_injective (R : Type*) [CommRing R] :
    ordBigCellGl3 R 0 = 1 ∧ Function.Injective (ordBigCellGl3 R) := by
  refine ⟨?_, fun L₁ L₂ hEq ↦ Subtype.ext (add_left_cancel (congrArg Units.val hEq))⟩
  ext i j
  simp [ordBigCellGl3]

/-! ### Section 2: Geraghty's Flat Reduced Quotient and Characteristic-Zero Point Bijection -/

/-- The `π`-power torsion ideal `I_{π^∞}(R) = {r ∈ R | ∃ k : ℕ, π^k * r = 0}`. -/
def ordPiTorsionIdeal {R : Type*} [CommRing R] (π : R) : Ideal R where
  carrier := {r : R | ∃ k : ℕ, π ^ k * r = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨ka, hka⟩ ⟨kb, hkb⟩ ↦ ⟨ka + kb, by linear_combination π ^ kb * hka + π ^ ka * hkb⟩
  smul_mem' c := fun ⟨k, hk⟩ ↦ ⟨k, by
    rw [smul_eq_mul]
    linear_combination c * hk⟩

/-- Simp membership characterization of `ordPiTorsionIdeal π`. -/
@[scoped simp] theorem mem_ordPiTorsionIdeal_iff {R : Type*} [CommRing R] (π r : R) :
    r ∈ ordPiTorsionIdeal π ↔ ∃ k : ℕ, π ^ k * r = 0 := Iff.rfl

/-- Saturated `π`-torsion-nilradical ideal `I_{π, nil}(R) = {r | ∃ k, IsNilpotent (π^k * r)}`. -/
def ordPiSatNilIdeal {R : Type*} [CommRing R] (π : R) : Ideal R where
  carrier := {r : R | ∃ k : ℕ, IsNilpotent (π ^ k * r)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨ka, hka⟩ ⟨kb, hkb⟩ ↦ by
    refine ⟨ka + kb, ?_⟩
    rw [← mem_nilradical] at hka hkb ⊢
    have hsplit : π ^ (ka + kb) * (a + b) = π ^ kb * (π ^ ka * a) + π ^ ka * (π ^ kb * b) := by ring
    rw [hsplit]
    exact (nilradical R).add_mem
      ((nilradical R).mul_mem_left (π ^ kb) hka) ((nilradical R).mul_mem_left (π ^ ka) hkb)
  smul_mem' c := fun {a} ⟨k, hk⟩ ↦ by
    refine ⟨k, ?_⟩
    rw [← mem_nilradical] at hk ⊢
    have hmul : π ^ k * (c • a) = c * (π ^ k * a) := by
      rw [smul_eq_mul]
      ring
    rw [hmul]
    exact (nilradical R).mul_mem_left c hk

/-- Simp membership characterization of `ordPiSatNilIdeal π`. -/
@[scoped simp] theorem mem_ordPiSatNilIdeal_iff {R : Type*} [CommRing R] (π r : R) :
    r ∈ ordPiSatNilIdeal π ↔ ∃ k : ℕ, IsNilpotent (π ^ k * r) := Iff.rfl

/-- Containment of torsion and nilradical in `ordPiSatNilIdeal π` and radicality. -/
theorem ordPiSatNilIdeal_le_and_isRadical {R : Type*} [CommRing R] (π : R) :
    ordPiTorsionIdeal π ≤ ordPiSatNilIdeal π ∧ nilradical R ≤ ordPiSatNilIdeal π ∧
      (ordPiSatNilIdeal π).IsRadical := by
  refine ⟨fun r ⟨k, hk⟩ ↦ ⟨k, 1, by rw [pow_one, hk]⟩, ?_, ?_⟩
  · intro r hr
    exact ⟨0, by simpa using mem_nilradical.mp hr⟩
  · rintro r ⟨m, k, n, hkn⟩
    cases m with
    | zero =>
      have hzero : (π ^ k) ^ n = 0 := by simpa using hkn
      exact ⟨k, n, by rw [mul_pow, hzero, zero_mul]⟩
    | succ m' =>
      refine ⟨k, (m' + 1) * n, ?_⟩
      calc
        (π ^ k * r) ^ ((m' + 1) * n) = ((π ^ k) ^ m') ^ n * (π ^ k * r ^ (m' + 1)) ^ n := by ring
        _ = 0 := by rw [hkn, mul_zero]

/-- Multiplication by the residue class of `π` on `R ⧸ ordPiSatNilIdeal π` is injective. -/
theorem mul_mk_ordPiSatNilIdeal_injective {R : Type*} [CommRing R] (π : R) :
    Function.Injective
      (fun x : R ⧸ ordPiSatNilIdeal π ↦ Ideal.Quotient.mk (ordPiSatNilIdeal π) π * x) := by
  intro x y hxy
  obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only at hxy
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
  rw [Ideal.Quotient.eq]
  have hmul : π * (rx - ry) ∈ ordPiSatNilIdeal π := by
    convert hxy using 1
    ring
  rcases hmul with ⟨k, hk⟩
  refine ⟨k + 1, ?_⟩
  convert hk using 1
  ring

/-- The saturated quotient `R ⧸ ordPiSatNilIdeal π` is a reduced ring with `nilradical = ⊥`. -/
theorem isReduced_quotient_ordPiSatNilIdeal {R : Type*} [CommRing R] (π : R) :
    IsReduced (R ⧸ ordPiSatNilIdeal π) ∧ nilradical (R ⧸ ordPiSatNilIdeal π) = ⊥ := by
  have hred : IsReduced (R ⧸ ordPiSatNilIdeal π) := ⟨fun x ⟨m, hxm⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hxm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ordPiSatNilIdeal_le_and_isRadical π).2.2 ⟨m, hxm⟩)⟩
  exact ⟨hred, nilradical_eq_bot_iff.mpr hred⟩

/-- Bijection `((R ⧸ ordPiSatNilIdeal (ell : R)) →+* K) ≃ (R →+* K)` in characteristic zero. -/
def ordFlatQuotientCharZeroEquiv (R K : Type*) [CommRing R] [Field K] [CharZero K]
    {ell : ℕ} (hell : 1 ≤ ell) :
    ((R ⧸ ordPiSatNilIdeal (ell : R)) →+* K) ≃ (R →+* K) where
  toFun ψ := ψ.comp (Ideal.Quotient.mk (ordPiSatNilIdeal (ell : R)))
  invFun φ := Ideal.Quotient.lift (ordPiSatNilIdeal (ell : R)) φ fun r ⟨k, n, hkn⟩ ↦ by
    have hmap : ((φ (ell : R)) ^ k * φ r) ^ n = 0 := by
      rw [← map_pow, ← map_mul, ← map_pow, hkn, map_zero]
    have hmul : (ell : K) ^ k * φ r = 0 := by
      simpa [map_natCast] using IsNilpotent.eq_zero ⟨n, hmap⟩
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))
  left_inv ψ := by
    ext r
    rfl
  right_inv φ := by
    ext r
    rfl

/-- Canonical characteristic-zero generic-fiber point bijection at `p : OrdSplitPlace`. -/
def ordPlaceCharZeroPointEquiv (R K : Type*) [CommRing R] [Field K] [CharZero K]
    (p : OrdSplitPlace) : ((R ⧸ ordPiSatNilIdeal (ordResPrime p : R)) →+* K) ≃ (R →+* K) :=
  ordFlatQuotientCharZeroEquiv R K (le_trans (by norm_num : 1 ≤ 5) (ordSplitPlace_pos_and_odd p).1)

/-- Simp evaluation of `ordPlaceCharZeroPointEquiv`. -/
@[scoped simp] theorem ordPlaceCharZeroPointEquiv_apply {R K : Type*} [CommRing R]
    [Field K] [CharZero K] (p : OrdSplitPlace)
    (ψ : (R ⧸ ordPiSatNilIdeal (ordResPrime p : R)) →+* K) (r : R) :
    ordPlaceCharZeroPointEquiv R K p ψ r =
      ψ (Ideal.Quotient.mk (ordPiSatNilIdeal (ordResPrime p : R)) r) := rfl

/-- Bijectivity of `ordFlatQuotientCharZeroEquiv` and `ordPlaceCharZeroPointEquiv`. -/
theorem bijective_ordPlaceCharZeroPointEquiv (R K : Type*) [CommRing R] [Field K] [CharZero K]
    (p : OrdSplitPlace) {ell : ℕ} (hell : 1 ≤ ell) :
    Function.Bijective (ordFlatQuotientCharZeroEquiv R K hell) ∧
      Function.Bijective (ordPlaceCharZeroPointEquiv R K p) :=
  ⟨(ordFlatQuotientCharZeroEquiv R K hell).bijective, (ordPlaceCharZeroPointEquiv R K p).bijective⟩

/-! ### Section 3: Generic-Fiber Flag Uniqueness, Formal Smoothness, and Base-Change Scaling -/

/-- Pairwise distinctness of a `3`-tuple of diagonal eigenvalues `(c₁, c₂, c₃)`. -/
def IsOrdRegularEigen3 {K : Type*} (c₁ c₂ c₃ : K) : Prop := c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃

/-- Every `w : OrdRegularWeight3` induces pairwise distinct eigenvalues in characteristic zero. -/
theorem isOrdRegularEigen3_of_ordRegularWeight3 (K : Type*) [Field K] [CharZero K]
    (w : OrdRegularWeight3) :
    IsOrdRegularEigen3 (ordWeight1 w : K) (ordWeight2 w : K) (ordWeight3 w : K) := by
  obtain ⟨h32, h21, h31⟩ := ordRegularWeight3_strict_lt w
  exact ⟨by exact_mod_cast ne_of_gt h21, by exact_mod_cast ne_of_gt h31,
    by exact_mod_cast ne_of_gt h32⟩

/-- Diagonal `3 × 3` matrix `diag(c₁, c₂, c₃)` over `R`. -/
def ordDiagEigenMat3 {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![c₁, c₂, c₃]

/-- Conjugation `(I_3 - L + L^2) * M * (I_3 + L)` of `M ∈ M_3(R)` by `ordBigCellGl3 R L`. -/
def ordBigCellConj3 {R : Type*} [CommRing R] (L : ordOppUnipSubmodule3 R)
    (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  ordBigCellInvMat3 L * M * (1 + L.1)

private theorem ordBigCellConj3_diag_lower_entries {R : Type*} [CommRing R]
    (c₁ c₂ c₃ : R) (L : ordOppUnipSubmodule3 R) :
    ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) 1 0 = (c₂ - c₁) * L.1 1 0 ∧
      ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) 2 1 = (c₃ - c₂) * L.1 2 1 ∧
      ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) 2 0 =
        (c₁ - c₂) * L.1 2 1 * L.1 1 0 + (c₃ - c₁) * L.1 2 0 := by
  have h00 : L.1 0 0 = 0 := L.2 0 0 (by decide)
  have h01 : L.1 0 1 = 0 := L.2 0 1 (by decide)
  have h02 : L.1 0 2 = 0 := L.2 0 2 (by decide)
  have h11 : L.1 1 1 = 0 := L.2 1 1 (by decide)
  have h12 : L.1 1 2 = 0 := L.2 1 2 (by decide)
  have h22 : L.1 2 2 = 0 := L.2 2 2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [ordBigCellConj3, ordBigCellInvMat3, ordDiagEigenMat3, pow_two, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      h00, h01, h02, h11, h12, h22]
    norm_num
    ring

/-- **Generic-fiber Borel flag uniqueness at regular weights**: `(I_3 - L + L^2) D (I_3 + L)` lies
in `ordBorelSubmodule3 K` if and only if `L = 0`. -/
theorem ordBigCellConj3_diag_mem_borel_iff {K : Type*} [Field K] {c₁ c₂ c₃ : K}
    (hreg : IsOrdRegularEigen3 c₁ c₂ c₃) (L : ordOppUnipSubmodule3 K) :
    ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) ∈ ordBorelSubmodule3 K ↔ L = 0 := by
  refine ⟨fun hB ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨h12, h13, h23⟩ := hreg
    obtain ⟨e10, e21, e20⟩ := ordBigCellConj3_diag_lower_entries c₁ c₂ c₃ L
    have z10 : ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) 1 0 = 0 := hB 1 0 (by decide)
    have z21 : ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) 2 1 = 0 := hB 2 1 (by decide)
    have z20 : ordBigCellConj3 L (ordDiagEigenMat3 c₁ c₂ c₃) 2 0 = 0 := hB 2 0 (by decide)
    rw [e10] at z10
    rw [e21] at z21
    have hL10 : L.1 1 0 = 0 := (mul_eq_zero.mp z10).resolve_left (sub_ne_zero.mpr h12.symm)
    have hL21 : L.1 2 1 = 0 := (mul_eq_zero.mp z21).resolve_left (sub_ne_zero.mpr h23.symm)
    rw [e20, hL10, mul_zero, zero_add] at z20
    have hL20 : L.1 2 0 = 0 := (mul_eq_zero.mp z20).resolve_left (sub_ne_zero.mpr h13.symm)
    apply (ordOppUnipCoordEquiv3 K).symm.injective
    ext k
    fin_cases k
    · exact hL10
    · exact hL20
    · exact hL21
  · subst hL
    have hEq : ordBigCellConj3 (0 : ordOppUnipSubmodule3 K) (ordDiagEigenMat3 c₁ c₂ c₃) =
        ordDiagEigenMat3 c₁ c₂ c₃ := by simp [ordBigCellConj3, ordBigCellInvMat3]
    rw [hEq]
    exact fun i j hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)

/-- Characteristic-zero specialization of Borel flag uniqueness to any `w : OrdRegularWeight3`. -/
theorem ordBigCellConj3_regularWeight_eq_zero {K : Type*} [Field K] [CharZero K]
    (w : OrdRegularWeight3) {L : ordOppUnipSubmodule3 K}
    (hB : ordBigCellConj3 L
      (ordDiagEigenMat3 (ordWeight1 w : K) (ordWeight2 w : K) (ordWeight3 w : K)) ∈
        ordBorelSubmodule3 K) : L = 0 :=
  (ordBigCellConj3_diag_mem_borel_iff (isOrdRegularEigen3_of_ordRegularWeight3 K w) L).mp hB

/-- Infinitesimal flag differential `L ↦ ordStrictLowerPart3 (D * L - L * D)`. -/
def ordFlagDiffLinear3 {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) :
    ordOppUnipSubmodule3 R →ₗ[R] ordOppUnipSubmodule3 R where
  toFun L := ordStrictLowerPart3 (ordDiagEigenMat3 c₁ c₂ c₃ * L.1 - L.1 * ordDiagEigenMat3 c₁ c₂ c₃)
  map_add' L₁ L₂ := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if j < i then
        (ordDiagEigenMat3 c₁ c₂ c₃ * (L₁.1 + L₂.1) -
          (L₁.1 + L₂.1) * ordDiagEigenMat3 c₁ c₂ c₃) i j else 0) =
      (if j < i then
        (ordDiagEigenMat3 c₁ c₂ c₃ * L₁.1 - L₁.1 * ordDiagEigenMat3 c₁ c₂ c₃) i j else 0) +
      (if j < i then
        (ordDiagEigenMat3 c₁ c₂ c₃ * L₂.1 - L₂.1 * ordDiagEigenMat3 c₁ c₂ c₃) i j else 0)
    by_cases hij : j < i
    · simp only [hij, ↓reduceIte, mul_add, add_mul, Matrix.sub_apply, Matrix.add_apply]
      ring
    · simp [hij]
  map_smul' r L := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if j < i then
        (ordDiagEigenMat3 c₁ c₂ c₃ * (r • L.1) -
          (r • L.1) * ordDiagEigenMat3 c₁ c₂ c₃) i j else 0) =
      r * (if j < i then
        (ordDiagEigenMat3 c₁ c₂ c₃ * L.1 - L.1 * ordDiagEigenMat3 c₁ c₂ c₃) i j else 0)
    by_cases hij : j < i
    · simp only [hij, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    · simp [hij]

/-- Bijective rigidity of `ordFlagDiffLinear3` at pairwise distinct eigenvalues over `K`. -/
theorem bijective_ordFlagDiffLinear3_of_regular {K : Type*} [Field K] {c₁ c₂ c₃ : K}
    (hreg : IsOrdRegularEigen3 c₁ c₂ c₃) :
    Function.Injective (ordFlagDiffLinear3 c₁ c₂ c₃) ∧
      Function.Bijective (ordFlagDiffLinear3 c₁ c₂ c₃) ∧
      LinearMap.ker (ordFlagDiffLinear3 c₁ c₂ c₃) = ⊥ := by
  obtain ⟨h12, h13, h23⟩ := hreg
  have hcoord : ∀ L : ordOppUnipSubmodule3 K,
      (ordOppUnipCoordEquiv3 K).symm (ordFlagDiffLinear3 c₁ c₂ c₃ L) =
        ![(c₂ - c₁) * L.1 1 0, (c₃ - c₁) * L.1 2 0, (c₃ - c₂) * L.1 2 1] := fun L ↦ by
    ext k
    fin_cases k
    all_goals
      simp only [ordOppUnipCoordEquiv3, ordFlagDiffLinear3, ordStrictLowerPart3, ordDiagEigenMat3,
        LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
      ring
  have hinj : Function.Injective (ordFlagDiffLinear3 c₁ c₂ c₃) := fun L₁ L₂ hEq ↦ by
    have hc := congrArg (ordOppUnipCoordEquiv3 K).symm hEq
    rw [hcoord L₁, hcoord L₂] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    apply (ordOppUnipCoordEquiv3 K).symm.injective
    ext k
    fin_cases k
    · exact mul_left_cancel₀ (sub_ne_zero.mpr h12.symm) h0
    · exact mul_left_cancel₀ (sub_ne_zero.mpr h13.symm) h1
    · exact mul_left_cancel₀ (sub_ne_zero.mpr h23.symm) h2
  have hsurj : Function.Surjective (ordFlagDiffLinear3 c₁ c₂ c₃) := fun M ↦
    ⟨ordOppUnipCoordEquiv3 K
      ![(c₂ - c₁)⁻¹ * M.1 1 0, (c₃ - c₁)⁻¹ * M.1 2 0, (c₃ - c₂)⁻¹ * M.1 2 1], by
      apply (ordOppUnipCoordEquiv3 K).symm.injective
      rw [hcoord]
      ext k
      fin_cases k
      · simp [ordOppUnipCoordEquiv3, mul_inv_cancel_left₀ (sub_ne_zero.mpr h12.symm)]
      · simp [ordOppUnipCoordEquiv3, mul_inv_cancel_left₀ (sub_ne_zero.mpr h13.symm)]
      · simp [ordOppUnipCoordEquiv3, mul_inv_cancel_left₀ (sub_ne_zero.mpr h23.symm)]⟩
  exact ⟨hinj, ⟨hinj, hsurj⟩, LinearMap.ker_eq_bot.mpr hinj⟩

/-- Truncated formal power series evaluation `MvPowerSeries (Fin d) K →ₐ[K] A` at `a ∈ I^d`. -/
noncomputable def ordTruncPowerSeriesEval {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {d n : ℕ} (I : Ideal A) (hIn : I ^ n = ⊥) (a : Fin d → A) (ha : ∀ i : Fin d, a i ∈ I) :
    MvPowerSeries (Fin d) K →ₐ[K] A :=
  (Ideal.Quotient.liftₐ (MvPolynomial.idealOfVars (Fin d) K ^ n) (MvPolynomial.aeval a)
    fun q hq ↦ by
      let f : MvPolynomial (Fin d) K →+* A := (MvPolynomial.aeval a).toRingHom
      have hspan : Ideal.map f (MvPolynomial.idealOfVars (Fin d) K) ≤ I := by
        rw [MvPolynomial.idealOfVars, Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simpa [f] using ha i
      have hmem := Ideal.mem_map_of_mem f hq
      rw [Ideal.map_pow] at hmem
      have hbot : f q ∈ (⊥ : Ideal A) := hIn ▸ pow_le_pow_left' hspan n hmem
      rwa [Ideal.mem_bot] at hbot).comp
    ((MvPowerSeries.truncTotalAlgHom (Fin d) K n).restrictScalars K)

/-- Evaluation of `ordTruncPowerSeriesEval` on coordinate variables `MvPowerSeries.X i`. -/
theorem ordTruncPowerSeriesEval_X {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {d n : ℕ} (I : Ideal A) (hIn : I ^ n = ⊥) (a : Fin d → A)
    (ha : ∀ i : Fin d, a i ∈ I) (i : Fin d) :
    ordTruncPowerSeriesEval I hIn a ha (MvPowerSeries.X i : MvPowerSeries (Fin d) K) = a i := by
  have hmk : Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin d) K ^ n)
      (MvPowerSeries.truncTotal n (MvPowerSeries.X i : MvPowerSeries (Fin d) K)) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin d) K ^ n) (MvPolynomial.X i) := by
    rw [← MvPolynomial.coe_X i, Ideal.Quotient.eq, MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPowerSeries.coeff_truncTotal _ hx,
      MvPolynomial.coeff_coe]
  rw [ordTruncPowerSeriesEval, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
    MvPowerSeries.truncTotalAlgHom_apply, hmk]
  exact MvPolynomial.aeval_X a i

/-- **Formal smoothness of `MvPowerSeries (Fin (ordGenericTangentDim3 p)) K`** across any
surjective `K`-algebra map `π : B →ₐ[K] A` with square-zero kernel `(RingHom.ker π)^2 = ⊥`. -/
theorem exists_sqZero_lift_ordGenericPowerSeries3 {K A B : Type*} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (p : OrdSplitPlace) (π : B →ₐ[K] A) (hsurj : Function.Surjective π)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) {n : ℕ} (I : Ideal A) (hIn : I ^ n = ⊥)
    (a : Fin (ordGenericTangentDim3 p) → A) (ha : ∀ i, a i ∈ I) :
    ∃ Ψ : MvPowerSeries (Fin (ordGenericTangentDim3 p)) K →ₐ[K] B,
      π.comp Ψ = ordTruncPowerSeriesEval I hIn a ha := by
  classical
  let b : Fin (ordGenericTangentDim3 p) → B := fun i ↦ Classical.choose (hsurj (a i))
  have hb_map : ∀ i, π (b i) = a i := fun i ↦ Classical.choose_spec (hsurj (a i))
  let J : Ideal B := I.comap π.toRingHom
  have hbJ : ∀ i, b i ∈ J := fun i ↦ by
    change π (b i) ∈ I
    rw [hb_map i]
    exact ha i
  have hJn_ker : J ^ n ≤ RingHom.ker π.toRingHom := fun y hy ↦ by
    have hmap := Ideal.mem_map_of_mem π.toRingHom hy
    rw [Ideal.map_pow] at hmap
    have hbot : π.toRingHom y ∈ (⊥ : Ideal A) := hIn ▸ pow_le_pow_left' Ideal.map_comap_le n hmap
    exact Ideal.mem_bot.mp hbot
  have hJ2n : J ^ (2 * n) = ⊥ :=
    eq_bot_iff.mpr (by rw [Nat.mul_comm, pow_mul, ← hsq]
                       exact pow_le_pow_left' hJn_ker 2)
  refine ⟨ordTruncPowerSeriesEval J hJ2n b hbJ, AlgHom.ext fun f ↦ ?_⟩
  change π (MvPolynomial.aeval b (MvPowerSeries.truncTotal (2 * n) f)) =
    MvPolynomial.aeval a (MvPowerSeries.truncTotal n f)
  have hcomp : π.comp (MvPolynomial.aeval b) = MvPolynomial.aeval a :=
    MvPolynomial.algHom_ext fun i ↦ by simp [hb_map i]
  have hpi := AlgHom.congr_fun hcomp (MvPowerSeries.truncTotal (2 * n) f)
  change π (MvPolynomial.aeval b (MvPowerSeries.truncTotal (2 * n) f)) =
    MvPolynomial.aeval a (MvPowerSeries.truncTotal (2 * n) f) at hpi
  rw [hpi]
  let fa : MvPolynomial (Fin (ordGenericTangentDim3 p)) K →+* A := (MvPolynomial.aeval a).toRingHom
  have hspan : Ideal.map fa (MvPolynomial.idealOfVars (Fin (ordGenericTangentDim3 p)) K) ≤ I := by
    rw [MvPolynomial.idealOfVars, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [fa] using ha i
  have hmem := Ideal.mem_map_of_mem fa
    (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars
      (l := n) (m := 2 * n) (n := n) (by omega) (le_refl n) f)
  rw [Ideal.map_pow] at hmem
  have hbot : fa (MvPowerSeries.truncTotal (2 * n) f - MvPowerSeries.truncTotal n f) ∈
      (⊥ : Ideal A) := hIn ▸ pow_le_pow_left' hspan n hmem
  rw [Ideal.mem_bot, map_sub] at hbot
  change MvPolynomial.aeval a (MvPowerSeries.truncTotal (2 * n) f) -
    MvPolynomial.aeval a (MvPowerSeries.truncTotal n f) = 0 at hbot
  exact sub_eq_zero.mp hbot

/-- Finite local extension scaling of `p : OrdSplitPlace` by `(sr + 1)` and `(sf + 1)`. -/
def ordBaseChangePlace (p : OrdSplitPlace) (sr sf : ℕ) : OrdSplitPlace :=
  ⟨p.primeShift, p.ramShift * (sr + 1) + sr, p.inertShift * (sf + 1) + sf⟩

/-- Exact degree and Krull-dimension scaling of `ordBaseChangePlace p sr sf`. -/
theorem ordBaseChangePlace_scaling (p : OrdSplitPlace) (sr sf : ℕ) :
    ordResPrime (ordBaseChangePlace p sr sf) = ordResPrime p ∧
      ordRamIdx (ordBaseChangePlace p sr sf) = ordRamIdx p * (sr + 1) ∧
      ordInertDeg (ordBaseChangePlace p sr sf) = ordInertDeg p * (sf + 1) ∧
      ordKrullDim3 (ordBaseChangePlace p sr sf) =
        10 + 3 * ordLocalDeg p * ((sr + 1) * (sf + 1)) := by
  dsimp only [ordResPrime, ordRamIdx, ordInertDeg, ordLocalDeg, ordGenericTangentDim3,
    ordKrullDim3, ordBaseChangePlace]
  exact ⟨rfl, by ring, by ring, by ring⟩

/-! ### Section 4: Global CM Split-Place Unitary `U(3)` Patching Parity Balance -/

/-- Nonempty finite family of local split places above `ℓ` decomposing `[F^+ : ℚ] = ∑ d_j ≥ 1`. -/
structure CmSplitDecomposition where
  /-- First split place `w_1` above `ℓ`. -/
  headPlace : OrdSplitPlace
  /-- Remaining split places `w_2, ..., w_s` above `ℓ`. -/
  tailPlaces : List OrdSplitPlace

/-- Extensionality for `CmSplitDecomposition`. -/
@[scoped ext] theorem CmSplitDecomposition.ext {c₁ c₂ : CmSplitDecomposition}
    (hh : c₁.headPlace = c₂.headPlace) (ht : c₁.tailPlaces = c₂.tailPlaces) : c₁ = c₂ := by
  rcases c₁ with ⟨_, _⟩
  rcases c₂ with ⟨_, _⟩
  subst hh ht
  rfl

/-- Full nonempty list of split places `w_1, ..., w_s` of `c : CmSplitDecomposition`. -/
def cmSplitPlaces (c : CmSplitDecomposition) : List OrdSplitPlace := c.headPlace :: c.tailPlaces

/-- Number `s ≥ 1` of split places above `ℓ` in `c : CmSplitDecomposition`. -/
def cmSplitPlaceCount (c : CmSplitDecomposition) : ℕ := (cmSplitPlaces c).length

/-- Totally real field degree `g^+ = [F^+ : ℚ] = ∑_{j=1}^s d_{w_j} ≥ 1` of `c`. -/
def cmRealDegree (c : CmSplitDecomposition) : ℕ := ((cmSplitPlaces c).map ordLocalDeg).sum

/-- Total framed generic-fiber ordinary tangent dimension `∑_{j=1}^s (9 + 3 d_{w_j})` of `c`. -/
def cmTotalFramedOrdDim3 (c : CmSplitDecomposition) : ℕ :=
  ((cmSplitPlaces c).map ordGenericTangentDim3).sum

private theorem sum_ordGenericTangentDim3_list (ps : List OrdSplitPlace) :
    (ps.map ordGenericTangentDim3).sum = 9 * ps.length + 3 * (ps.map ordLocalDeg).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ordGenericTangentDim3]
    rw [ih]
    ring

/-- Global split-place ordinary dimension sum `9 s + 3 g^+` and net dimension `3 g^+`. -/
theorem cmTotalFramedOrdDim3_balance (c : CmSplitDecomposition) :
    1 ≤ cmSplitPlaceCount c ∧ 1 ≤ cmRealDegree c ∧
      cmTotalFramedOrdDim3 c = 9 * cmSplitPlaceCount c + 3 * cmRealDegree c ∧
      cmTotalFramedOrdDim3 c - 9 * cmSplitPlaceCount c = 3 * cmRealDegree c := by
  have hs : 1 ≤ cmSplitPlaceCount c := by simp [cmSplitPlaceCount, cmSplitPlaces]
  have hd : 1 ≤ cmRealDegree c := by
    simp only [cmRealDegree, cmSplitPlaces, List.map_cons, List.sum_cons]
    have hhead : 1 ≤ ordLocalDeg c.headPlace := (ordLocalDeg_and_krullDim3_eq c.headPlace).1
    omega
  have hsum : cmTotalFramedOrdDim3 c = 9 * cmSplitPlaceCount c + 3 * cmRealDegree c :=
    sum_ordGenericTangentDim3_list (cmSplitPlaces c)
  exact ⟨hs, hd, hsum, by omega⟩

/-- Skew-symmetric `3 × 3` matrix submodule `{X ∈ M_3(R) | X^T = -X}`. -/
def ordSkewSubmodule3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {X | X.transpose = -X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = -(X + Y)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  smul_mem' c {X} hX := by
    change (c • X).transpose = -(c • X)
    rw [Matrix.transpose_smul, hX, smul_neg]

/-- Simp membership test for `ordSkewSubmodule3`. -/
@[scoped simp] theorem mem_ordSkewSubmodule3_iff {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : X ∈ ordSkewSubmodule3 R ↔ X.transpose = -X := Iff.rfl

/-- Symmetric `3 × 3` matrix submodule `{X ∈ M_3(R) | X^T = X}`. -/
def ordSymSubmodule3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {X | X.transpose = X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = X + Y
    rw [Matrix.transpose_add, hX, hY]
  smul_mem' c {X} hX := by
    change (c • X).transpose = c • X
    rw [Matrix.transpose_smul, hX]

/-- Simp membership test for `ordSymSubmodule3`. -/
@[scoped simp] theorem mem_ordSymSubmodule3_iff {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : X ∈ ordSymSubmodule3 R ↔ X.transpose = X := Iff.rfl

/-- Over any characteristic-zero field `K`, skew-symmetric matrices have zero diagonal. -/
theorem diag_eq_zero_of_mem_ordSkewSubmodule3 {K : Type*} [Field K] [CharZero K]
    {X : Matrix (Fin 3) (Fin 3) K} (hX : X ∈ ordSkewSubmodule3 K) (i : Fin 3) : X i i = 0 := by
  have hentry : X i i = -X i i := by simpa [Matrix.transpose_apply] using congrFun (congrFun hX i) i
  have htwo : (2 : K) * X i i = 0 := by linear_combination hentry
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Characteristic-zero projection `X ↦ (1/2) (X - X^T)` onto `ordSkewSubmodule3 K`. -/
def ordSkewProj3 {K : Type*} [Field K] [CharZero K] (X : Matrix (Fin 3) (Fin 3) K) :
    ordSkewSubmodule3 K :=
  ⟨((1 : K) / 2) • (X - X.transpose), Matrix.ext fun i j ↦
    mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) (by
      dsimp
      ring)⟩

/-- Characteristic-zero projection `X ↦ (1/2) (X + X^T)` onto `ordSymSubmodule3 K`. -/
def ordSymProj3 {K : Type*} [Field K] [CharZero K] (X : Matrix (Fin 3) (Fin 3) K) :
    ordSymSubmodule3 K :=
  ⟨((1 : K) / 2) • (X + X.transpose), Matrix.ext fun i j ↦
    mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) (by
      dsimp
      ring)⟩

/-- Direct-sum `K`-linear decomposition `M_3(K) ≃ₗ[K] ordSkewSubmodule3 K × ordSymSubmodule3 K`. -/
def ordGl3SkewSymEquiv (K : Type*) [Field K] [CharZero K] :
    Matrix (Fin 3) (Fin 3) K ≃ₗ[K] ordSkewSubmodule3 K × ordSymSubmodule3 K where
  toFun X := (ordSkewProj3 X, ordSymProj3 X)
  map_add' X Y := Prod.ext
    (Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [ordSkewProj3]
      ring)
    (Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [ordSymProj3]
      ring)
  map_smul' c X := Prod.ext
    (Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [ordSkewProj3]
      ring)
    (Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [ordSymProj3]
      ring)
  invFun P := P.1.1 + P.2.1
  left_inv X := Matrix.ext fun i j ↦ by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    dsimp [ordSkewProj3, ordSymProj3]
    field_simp [h2]
    ring
  right_inv P := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    rcases P with ⟨A, S⟩
    refine Prod.ext (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
      (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
    · have hAij : A.1 j i = -A.1 i j := congrFun (congrFun A.2 i) j
      have hSij : S.1 j i = S.1 i j := congrFun (congrFun S.2 i) j
      change (1 : K) / 2 * (A.1 i j + S.1 i j - (A.1 j i + S.1 j i)) = A.1 i j
      rw [hAij, hSij]
      field_simp [h2]
      ring
    · have hAij : A.1 j i = -A.1 i j := congrFun (congrFun A.2 i) j
      have hSij : S.1 j i = S.1 i j := congrFun (congrFun S.2 i) j
      change (1 : K) / 2 * (A.1 i j + S.1 i j + (A.1 j i + S.1 j i)) = S.1 i j
      rw [hAij, hSij]
      field_simp [h2]
      ring

/-- Direct-sum properties of `ordSkewSubmodule3 K` and `ordSymSubmodule3 K`. -/
theorem ordGl3SkewSym_splitting (K : Type*) [Field K] [CharZero K] :
    Function.Bijective (ordGl3SkewSymEquiv K) ∧
      Disjoint (ordSkewSubmodule3 K) (ordSymSubmodule3 K) ∧
      ordSkewSubmodule3 K ⊔ ordSymSubmodule3 K = ⊤ ∧
      (∀ X : Matrix (Fin 3) (Fin 3) K, (ordSkewProj3 X).1 + (ordSymProj3 X).1 = X) := by
  refine ⟨(ordGl3SkewSymEquiv K).bijective, ?_, ?_, fun X ↦ (ordGl3SkewSymEquiv K).left_inv X⟩
  · rw [Submodule.disjoint_def]
    intro X hSkew hSym
    ext i j
    have hneg : X i j = -X i j := by simpa using congrFun (congrFun (hSym.symm.trans hSkew) i) j
    have htwo : (2 : K) * X i j = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  · rw [eq_top_iff]
    intro X _
    rw [← (ordGl3SkewSymEquiv K).left_inv X]
    exact Submodule.add_mem_sup (ordSkewProj3 X).2 (ordSymProj3 X).2

/-- Explicit `3`-coordinate `K`-linear equivalence `(Fin 3 → K) ≃ₗ[K] ordSkewSubmodule3 K`. -/
def ordSkewCoordEquiv3 (K : Type*) [Field K] [CharZero K] :
    (Fin 3 → K) ≃ₗ[K] ordSkewSubmodule3 K where
  toFun v := ⟨Matrix.of ![![0, v 0, v 1], ![-v 0, 0, v 2], ![-v 1, -v 2, 0]], by
    rw [mem_ordSkewSubmodule3_iff]
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp⟩
  map_add' u v := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
    all_goals ring
  map_smul' c v := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [mul_neg]
  invFun A := ![A.1 0 1, A.1 0 2, A.1 1 2]
  left_inv v := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  right_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    have h00 : A.1 0 0 = 0 := diag_eq_zero_of_mem_ordSkewSubmodule3 A.2 0
    have h11 : A.1 1 1 = 0 := diag_eq_zero_of_mem_ordSkewSubmodule3 A.2 1
    have h22 : A.1 2 2 = 0 := diag_eq_zero_of_mem_ordSkewSubmodule3 A.2 2
    have h10 : A.1 1 0 = -A.1 0 1 := congrFun (congrFun A.2 0) 1
    have h20 : A.1 2 0 = -A.1 0 2 := congrFun (congrFun A.2 0) 2
    have h21 : A.1 2 1 = -A.1 1 2 := congrFun (congrFun A.2 1) 2
    fin_cases i
    all_goals fin_cases j
    all_goals simp [h00, h11, h22, h10, h20, h21]

/-- Explicit `6`-coordinate `R`-linear equivalence `(Fin 6 → R) ≃ₗ[R] ordSymSubmodule3 R`. -/
def ordSymCoordEquiv3 (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] ordSymSubmodule3 R where
  toFun u := ⟨Matrix.of ![![u 0, u 1, u 2], ![u 1, u 3, u 4], ![u 2, u 4, u 5]], by
    rw [mem_ordSymSubmodule3_iff]
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals rfl⟩
  map_add' u v := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_smul' c u := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  invFun S := ![S.1 0 0, S.1 0 1, S.1 0 2, S.1 1 1, S.1 1 2, S.1 2 2]
  left_inv u := funext fun k ↦ by
    fin_cases k
    all_goals rfl
  right_inv S := Subtype.ext <| Matrix.ext fun i j ↦ by
    have h10 : S.1 1 0 = S.1 0 1 := congrFun (congrFun S.2 0) 1
    have h20 : S.1 2 0 = S.1 0 2 := congrFun (congrFun S.2 0) 2
    have h21 : S.1 2 1 = S.1 1 2 := congrFun (congrFun S.2 1) 2
    fin_cases i
    all_goals fin_cases j
    all_goals simp [h10, h20, h21]

/-- Exact dimensions `3` and `6` of `ordSkewSubmodule3 K` and `ordSymSubmodule3 K`. -/
theorem finrank_ordSkew_and_ordSym3 (K : Type*) [Field K] [CharZero K] :
    Module.Finite K (ordSkewSubmodule3 K) ∧ Module.Finite K (ordSymSubmodule3 K) ∧
      Module.finrank K (ordSkewSubmodule3 K) = 3 ∧ Module.finrank K (ordSymSubmodule3 K) = 6 := by
  refine ⟨Module.Finite.equiv (ordSkewCoordEquiv3 K),
    Module.Finite.equiv (ordSymCoordEquiv3 K), ?_, ?_⟩
  · rw [← (ordSkewCoordEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · rw [← (ordSymCoordEquiv3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- **Global CM split-place unitary `U(3)` patching parity balance** (Geraghty Section 3.3 and
Thorne Theorem 7.1): odd-multiplier archimedean `H^0` cancels net split-`ℓ` ordinary dimension. -/
theorem cmOddUnitaryPatchingBalance3 (K : Type*) [Field K] [CharZero K]
    (c : CmSplitDecomposition) :
    Module.Finite K (Fin (cmRealDegree c) → ordSkewSubmodule3 K) ∧
      Module.finrank K (Fin (cmRealDegree c) → ordSkewSubmodule3 K) = 3 * cmRealDegree c ∧
      cmTotalFramedOrdDim3 c =
        9 * cmSplitPlaceCount c + Module.finrank K (Fin (cmRealDegree c) → ordSkewSubmodule3 K) ∧
      ((cmTotalFramedOrdDim3 c : ℤ) - 9 * (cmSplitPlaceCount c : ℤ) -
        (Module.finrank K (Fin (cmRealDegree c) → ordSkewSubmodule3 K) : ℤ)) = 0 := by
  obtain ⟨hSkewFin, _, hSkewDim, _⟩ := finrank_ordSkew_and_ordSym3 K
  have : Module.Finite K (ordSkewSubmodule3 K) := hSkewFin
  have hArchDim :
      Module.finrank K (Fin (cmRealDegree c) → ordSkewSubmodule3 K) = 3 * cmRealDegree c := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hSkewDim, Nat.mul_comm]
  have hTot : cmTotalFramedOrdDim3 c = 9 * cmSplitPlaceCount c + 3 * cmRealDegree c :=
    (cmTotalFramedOrdDim3_balance c).2.2.1
  refine ⟨inferInstance, hArchDim, by rw [hArchDim, hTot], ?_⟩
  rw [hArchDim, hTot]
  push_cast
  ring

/-! ### Section 5: Multi-Prime Closed Ground Producers and Sharpness Obstructions -/

/-- Closed ground split place at `(ℓ, e_w, f_w) = (5, 1, 1)` (`d_w = 1`, Krull dimension `13`). -/
def ordPlace5Unram : OrdSplitPlace := ⟨0, 0, 0⟩

/-- Closed ground split place at `(ℓ, e_w, f_w) = (7, 2, 1)` (`d_w = 2`, Krull dimension `16`). -/
def ordPlace7Ram : OrdSplitPlace := ⟨1, 1, 0⟩

/-- Closed ground split place at `(ℓ, e_w, f_w) = (11, 2, 2)` (`d_w = 4`, Krull dimension `22`). -/
def ordPlace11Mixed : OrdSplitPlace := ⟨3, 1, 1⟩

/-- Exact ground evaluations of `ordPlace5Unram`, `ordPlace7Ram`, and `ordPlace11Mixed`. -/
theorem ordGroundPlaces_5_7_11_eval :
    (ordResPrime ordPlace5Unram = 5 ∧ ordLocalDeg ordPlace5Unram = 1 ∧
      ordGenericTangentDim3 ordPlace5Unram = 12 ∧ ordKrullDim3 ordPlace5Unram = 13) ∧
      (ordResPrime ordPlace7Ram = 7 ∧ ordLocalDeg ordPlace7Ram = 2 ∧
        ordGenericTangentDim3 ordPlace7Ram = 15 ∧ ordKrullDim3 ordPlace7Ram = 16) ∧
      (ordResPrime ordPlace11Mixed = 11 ∧ ordLocalDeg ordPlace11Mixed = 4 ∧
        ordGenericTangentDim3 ordPlace11Mixed = 21 ∧ ordKrullDim3 ordPlace11Mixed = 22) ∧
      ordBaseChangePlace ordPlace5Unram 1 1 = ⟨0, 1, 1⟩ :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- Closed ground regular cocharacter weight `(λ_1, λ_2, λ_3) = (2, 1, 0)`. -/
def ordRegWtParallel3 : OrdRegularWeight3 := ⟨0, 0, 0⟩

/-- Closed ground regular cocharacter weight `(λ_1, λ_2, λ_3) = (3, 0, -2)` with unequal gaps. -/
def ordRegWtStretched3 : OrdRegularWeight3 := ⟨-2, 1, 2⟩

/-- Exact ground evaluations of `ordRegWtParallel3` and `ordRegWtStretched3`. -/
theorem ordGroundRegularWeights_eval :
    (ordWeight1 ordRegWtParallel3 = 2 ∧ ordWeight2 ordRegWtParallel3 = 1 ∧
      ordWeight3 ordRegWtParallel3 = 0) ∧
      (ordWeight1 ordRegWtStretched3 = 3 ∧ ordWeight2 ordRegWtStretched3 = 0 ∧
        ordWeight3 ordRegWtStretched3 = -2) ∧
      IsOrdRegularEigen3 (2 : ℚ) (1 : ℚ) (0 : ℚ) ∧
      ordDiagEigenMat3 (2 : ℚ) (1 : ℚ) (0 : ℚ) 0 0 = 2 :=
  ⟨by decide, by decide, ⟨by norm_num, by norm_num, by norm_num⟩, by simp [ordDiagEigenMat3]⟩

/-- Closed ground single-place CM split decomposition (`s = 1`, `g^+ = 1`). -/
def cmSplitSingle5 : CmSplitDecomposition := ⟨ordPlace5Unram, []⟩

/-- Closed ground three-place CM split decomposition (`s = 3`, `g^+ = 1 + 2 + 4 = 7`). -/
def cmSplitThreePlaces : CmSplitDecomposition := ⟨ordPlace5Unram, [ordPlace7Ram, ordPlace11Mixed]⟩

/-- Exact ground evaluations of `cmSplitSingle5` and `cmSplitThreePlaces`. -/
theorem cmGroundSplitDecompositions_eval :
    (cmSplitPlaces cmSplitSingle5 = [ordPlace5Unram] ∧ cmSplitPlaceCount cmSplitSingle5 = 1 ∧
      cmRealDegree cmSplitSingle5 = 1 ∧ cmTotalFramedOrdDim3 cmSplitSingle5 = 12) ∧
      (cmSplitPlaceCount cmSplitThreePlaces = 3 ∧ cmRealDegree cmSplitThreePlaces = 7 ∧
        cmTotalFramedOrdDim3 cmSplitThreePlaces = 48 ∧
        cmTotalFramedOrdDim3 cmSplitThreePlaces - 9 * cmSplitPlaceCount cmSplitThreePlaces = 21) :=
  ⟨⟨rfl, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Closed ground evaluations of the four matrix coordinate equivalences on standard vectors. -/
theorem ordGroundMatrixCoords_eval :
    (ordBorelCoordEquiv3 ℤ ![1, 0, 0, 1, 0, 1]).1 = 1 ∧
      (ordOppUnipCoordEquiv3 ℤ ![1, 0, 1]).1 2 1 = 1 ∧
      (ordSkewCoordEquiv3 ℚ ![1, 0, 0]).1 1 0 = -1 ∧
      (ordSymCoordEquiv3 ℤ ![1, 0, 0, 1, 0, 1]).1 = 1 := by
  refine ⟨?_, rfl, by norm_num [ordSkewCoordEquiv3], ?_⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals rfl
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals rfl

/-- Ground evaluation of `ordTruncPowerSeriesEval` on `TrivSqZeroExt ℚ ℚ`. -/
theorem ordTruncPowerSeriesEval_ground_dualNumber :
    let I : Ideal (TrivSqZeroExt ℚ ℚ) := RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
    ∃ hI : I ^ 2 = ⊥, ∃ a : Fin 2 → TrivSqZeroExt ℚ ℚ, ∃ ha : ∀ i, a i ∈ I,
      ordTruncPowerSeriesEval I hI a ha
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) = TrivSqZeroExt.inr 1 := by
  intro I
  have hI : I ^ 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ hu hv ↦ Ideal.add_mem _ hu hv)
    intro u hu v hv
    have hu_eq : u = TrivSqZeroExt.inr u.snd := TrivSqZeroExt.ext (show u.fst = 0 from hu) rfl
    have hv_eq : v = TrivSqZeroExt.inr v.snd := TrivSqZeroExt.ext (show v.fst = 0 from hv) rfl
    rw [hu_eq, hv_eq, TrivSqZeroExt.inr_mul_inr, Ideal.mem_bot]
  refine ⟨hI, ![TrivSqZeroExt.inr 1, 0], fun i ↦ ?_, by rw [ordTruncPowerSeriesEval_X]
                                                        rfl⟩
  fin_cases i
  · exact rfl
  · exact Ideal.zero_mem I

/-- Local Krull dimension `10 + 2 * d_w` associated to a `(2, 1)`-parabolic flag variety. -/
def ordParabolic21KrullDim3 (p : OrdSplitPlace) : ℕ := 10 + 2 * ordLocalDeg p

/-- **Sharpness Obstruction (a)**: collided eigenvalues admit nonzero `L ∈ ordOppUnipSubmodule3 K`
preserving `ordBorelSubmodule3 K`, alongside `(2, 1)`-parabolic drop `10 + 2 d_w < 10 + 3 d_w`. -/
theorem sharpness_collided_and_parabolic21_drop {K : Type*} [Field K]
    (c c₃ : K) (p : OrdSplitPlace) :
    (∃ L : ordOppUnipSubmodule3 K,
      L ≠ 0 ∧ ordBigCellConj3 L (ordDiagEigenMat3 c c c₃) ∈ ordBorelSubmodule3 K ∧
        ordFlagDiffLinear3 c c c₃ L = 0) ∧
      ordParabolic21KrullDim3 p < ordKrullDim3 p ∧
      ordParabolic21KrullDim3 p + ordLocalDeg p = ordKrullDim3 p := by
  have hd : 1 ≤ ordLocalDeg p := (ordLocalDeg_and_krullDim3_eq p).1
  refine ⟨?_, ?_, ?_⟩
  · let L : ordOppUnipSubmodule3 K := ordOppUnipCoordEquiv3 K ![1, 0, 0]
    have hcomm : ordDiagEigenMat3 c c c₃ * L.1 = L.1 * ordDiagEigenMat3 c c c₃ := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals
        simp [L, ordOppUnipCoordEquiv3, ordDiagEigenMat3, Matrix.mul_apply, Fin.sum_univ_three]
    have hconj : ordBigCellConj3 L (ordDiagEigenMat3 c c c₃) = ordDiagEigenMat3 c c c₃ := by
      calc
        ordBigCellInvMat3 L * ordDiagEigenMat3 c c c₃ * (1 + L.1) =
            ordBigCellInvMat3 L * (ordDiagEigenMat3 c c c₃ + ordDiagEigenMat3 c c c₃ * L.1) := by
          noncomm_ring
        _ = ordBigCellInvMat3 L * (ordDiagEigenMat3 c c c₃ + L.1 * ordDiagEigenMat3 c c c₃) := by
          rw [hcomm]
        _ = (ordBigCellInvMat3 L * (1 + L.1)) * ordDiagEigenMat3 c c c₃ := by noncomm_ring
        _ = ordDiagEigenMat3 c c c₃ := by rw [(ordBigCellInvMat3_mul_identities L).2, one_mul]
    refine ⟨L, fun hzero ↦ one_ne_zero (congrFun (congrFun (congrArg Subtype.val hzero) 1) 0),
      ?_, Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
    · rw [hconj]
      exact fun i j hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
    · change (if j < i then
        (ordDiagEigenMat3 c c c₃ * L.1 - L.1 * ordDiagEigenMat3 c c c₃) i j else 0) = 0
      rw [hcomm, sub_self]
      simp
  · dsimp only [ordParabolic21KrullDim3, ordKrullDim3, ordGenericTangentDim3]
    omega
  · dsimp only [ordParabolic21KrullDim3, ordKrullDim3, ordGenericTangentDim3]
    omega

/-- Integral double-branch subring `{(a, b) ∈ ℤ × ℤ | ℓ ∣ (b - a)}`. -/
def ordDoubleBranchSubring (ell : ℕ) : Subring (ℤ × ℤ) where
  carrier := {ab : ℤ × ℤ | (ell : ℤ) ∣ (ab.2 - ab.1)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' {x y} := fun ⟨kx, hkx⟩ ⟨ky, hky⟩ ↦ ⟨kx * y.2 + x.1 * ky, by
    change x.2 * y.2 - x.1 * y.1 = (ell : ℤ) * (kx * y.2 + x.1 * ky)
    linear_combination y.2 * hkx + x.1 * hky⟩
  zero_mem' := ⟨0, by simp⟩
  add_mem' {x y} := fun ⟨kx, hkx⟩ ⟨ky, hky⟩ ↦ ⟨kx + ky, by
    change (x.2 + y.2) - (x.1 + y.1) = (ell : ℤ) * (kx + ky)
    linear_combination hkx + hky⟩
  neg_mem' {x} := fun ⟨kx, hkx⟩ ↦ ⟨-kx, by
    change -x.2 - -x.1 = (ell : ℤ) * -kx
    linear_combination -hkx⟩

/-- First generic-fiber `ℚ`-branch homomorphism `(a, b) ↦ a` on `ordDoubleBranchSubring ell`. -/
def ordBranchPointLeft (ell : ℕ) : ordDoubleBranchSubring ell →+* ℚ :=
  (Int.castRingHom ℚ).comp ((RingHom.fst ℤ ℤ).comp (ordDoubleBranchSubring ell).subtype)

/-- Second generic-fiber `ℚ`-branch homomorphism `(a, b) ↦ b` on `ordDoubleBranchSubring ell`. -/
def ordBranchPointRight (ell : ℕ) : ordDoubleBranchSubring ell →+* ℚ :=
  (Int.castRingHom ℚ).comp ((RingHom.snd ℤ ℤ).comp (ordDoubleBranchSubring ell).subtype)

/-- Special-fiber mod-`ℓ` reduction homomorphism `(a, b) ↦ (a : ZMod ell)`. -/
def ordBranchSpecialHom (ell : ℕ) : ordDoubleBranchSubring ell →+* ZMod ell :=
  (Int.castRingHom (ZMod ell)).comp ((RingHom.fst ℤ ℤ).comp (ordDoubleBranchSubring ell).subtype)

/-- Scoped `ordDoubleBranchSubring ell`-module structure on `ℚ` via `ordBranchPointLeft ell`. -/
scoped instance instModuleDoubleBranchRat (ell : ℕ) : Module (ordDoubleBranchSubring ell) ℚ :=
  RingHom.toModule (ordBranchPointLeft ell)

/-- Scoped `ordDoubleBranchSubring ell`-module structure on `ZMod ell` via `ordBranchSpecialHom`. -/
scoped instance instModuleDoubleBranchZMod (ell : ℕ) :
    Module (ordDoubleBranchSubring ell) (ZMod ell) :=
  RingHom.toModule (ordBranchSpecialHom ell)

/-- Closed ground evaluation of `ordDoubleBranchSubring 5` and its three branch homomorphisms. -/
theorem ordGroundDoubleBranch_eval :
    ((2, 7) : ℤ × ℤ) ∈ ordDoubleBranchSubring 5 ∧
      ordBranchPointLeft 5 ⟨(2, 7), ⟨1, by decide⟩⟩ = 2 ∧
      ordBranchPointRight 5 ⟨(2, 7), ⟨1, by decide⟩⟩ = 7 ∧
      ordBranchSpecialHom 5 ⟨(2, 7), ⟨1, by decide⟩⟩ = 2 :=
  ⟨⟨1, by decide⟩, by norm_num [ordBranchPointLeft], by norm_num [ordBranchPointRight], by decide⟩

/-- **Sharpness Obstruction (b)**: `ordDoubleBranchSubring (ordResPrime p)` is reduced and
`ℓ`-torsion-free with zero generic `ℚ`-derivations yet nonzero mod-`ℓ` `ZMod ell`-derivation. -/
theorem sharpness_doubleBranch_special_deriv (p : OrdSplitPlace) :
    IsReduced (ordDoubleBranchSubring (ordResPrime p)) ∧
      ordPiSatNilIdeal (ordResPrime p : ordDoubleBranchSubring (ordResPrime p)) = ⊥ ∧
      ordBranchPointLeft (ordResPrime p) ≠ ordBranchPointRight (ordResPrime p) ∧
      ((∀ D : Derivation ℤ (ordDoubleBranchSubring (ordResPrime p)) ℚ, D = 0) ∧
        ∃ δ : Derivation ℤ (ordDoubleBranchSubring (ordResPrime p)) (ZMod (ordResPrime p)),
          δ ≠ 0) := by
  set ell := ordResPrime p
  have hell5 : 5 ≤ ell := (ordSplitPlace_pos_and_odd p).1
  have hell_ne_int : (ell : ℤ) ≠ 0 := by positivity
  have hell_ne_rat : (ell : ℚ) ≠ 0 := by positivity
  let g : ordDoubleBranchSubring ell := ⟨(0, (ell : ℤ)), ⟨1, by ring⟩⟩
  refine ⟨⟨fun x ⟨n, hxn⟩ ↦ Subtype.ext (Prod.ext
    (IsNilpotent.eq_zero ⟨n, congrArg (fun u : ordDoubleBranchSubring ell ↦ u.1.1) hxn⟩)
    (IsNilpotent.eq_zero ⟨n, congrArg (fun u : ordDoubleBranchSubring ell ↦ u.1.2) hxn⟩))⟩,
    ?_, fun hEq ↦ hell_ne_rat (RingHom.congr_fun hEq g).symm, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨k, n, hkn⟩
    rw [Ideal.mem_bot]
    have h1 : ((ell : ℤ) ^ k * x.1.1) ^ n = 0 :=
      congrArg (fun u : ordDoubleBranchSubring ell ↦ u.1.1) hkn
    have h2 : ((ell : ℤ) ^ k * x.1.2) ^ n = 0 :=
      congrArg (fun u : ordDoubleBranchSubring ell ↦ u.1.2) hkn
    exact Subtype.ext (Prod.ext
      ((mul_eq_zero.mp (IsNilpotent.eq_zero ⟨n, h1⟩)).resolve_left (pow_ne_zero k hell_ne_int))
      ((mul_eq_zero.mp (IsNilpotent.eq_zero ⟨n, h2⟩)).resolve_left (pow_ne_zero k hell_ne_int)))
  · intro D
    have hg_sq : g * g = (ell : ℤ) • g := Subtype.ext (Prod.ext (by simp [g]) rfl)
    have hDg_lhs : D (g * g) = (ell : ℚ) * D g := by
      rw [hg_sq, D.map_smul, zsmul_eq_mul]
      push_cast
      rfl
    have hDg_rhs : D (g * g) = 0 := by
      rw [D.leibniz]
      change ordBranchPointLeft ell g * D g + ordBranchPointLeft ell g * D g = 0
      have hleft : ordBranchPointLeft ell g = 0 := rfl
      rw [hleft, zero_mul, add_zero]
    have hDg : D g = 0 := (mul_eq_zero.mp (hDg_lhs.symm.trans hDg_rhs)).resolve_left hell_ne_rat
    ext x
    rcases x.2 with ⟨k, hk⟩
    have hx_decomp : x = algebraMap ℤ (ordDoubleBranchSubring ell) x.1.1 + k • g :=
      Subtype.ext (Prod.ext (by simp [g]) (by change x.1.2 = x.1.1 + k * (ell : ℤ)
                                              linarith))
    rw [hx_decomp, map_add, D.map_algebraMap, D.map_smul, hDg, smul_zero, add_zero]
    rfl
  · let δ : Derivation ℤ (ordDoubleBranchSubring ell) (ZMod ell) :=
      { toFun := fun x ↦ (((x.1.2 - x.1.1) / (ell : ℤ) : ℤ) : ZMod ell)
        map_add' := fun x y ↦ by
          rcases x.2 with ⟨kx, hkx⟩
          rcases y.2 with ⟨ky, hky⟩
          have hxy : (x + y).1.2 - (x + y).1.1 = (ell : ℤ) * (kx + ky) := by
            change (x.1.2 + y.1.2) - (x.1.1 + y.1.1) = (ell : ℤ) * (kx + ky)
            linear_combination hkx + hky
          rw [hxy, hkx, hky]
          simp only [Int.mul_ediv_cancel_left _ hell_ne_int, Int.cast_add]
        map_smul' := fun c x ↦ by
          rcases x.2 with ⟨kx, hkx⟩
          have hcx : (c • x).1.2 - (c • x).1.1 = (ell : ℤ) * (c * kx) := by
            change c * x.1.2 - c * x.1.1 = (ell : ℤ) * (c * kx)
            linear_combination c * hkx
          rw [hcx, hkx]
          simp only [Int.mul_ediv_cancel_left _ hell_ne_int, RingHom.id_apply, zsmul_eq_mul,
            Int.cast_mul]
        map_one_eq_zero' := by
          change ((((1 : ℤ) - 1) / (ell : ℤ) : ℤ) : ZMod ell) = 0
          simp
        leibniz' := fun x y ↦ by
          rcases x.2 with ⟨kx, hkx⟩
          rcases y.2 with ⟨ky, hky⟩
          have hy2 : y.1.2 = y.1.1 + (ell : ℤ) * ky := by linear_combination hky
          have hmul : (x * y).1.2 - (x * y).1.1 =
              (ell : ℤ) * (x.1.1 * ky + y.1.1 * kx + (ell : ℤ) * kx * ky) := by
            change x.1.2 * y.1.2 - x.1.1 * y.1.1 = _
            rw [hy2]
            linear_combination (y.1.1 + (ell : ℤ) * ky) * hkx
          change ((((x * y).1.2 - (x * y).1.1) / (ell : ℤ) : ℤ) : ZMod ell) =
            (x.1.1 : ZMod ell) * (((y.1.2 - y.1.1) / (ell : ℤ) : ℤ) : ZMod ell) +
              (y.1.1 : ZMod ell) * (((x.1.2 - x.1.1) / (ell : ℤ) : ℤ) : ZMod ell)
          rw [hmul, hkx, hky]
          simp only [Int.mul_ediv_cancel_left _ hell_ne_int]
          push_cast
          rw [CharP.cast_eq_zero (ZMod ell) ell]
          ring }
    refine ⟨δ, fun hzero ↦ ?_⟩
    have hg_val : δ g = 0 := DFunLike.congr_fun hzero g
    have hg_one : δ g = 1 := by
      change ((((ell : ℤ) - 0) / (ell : ℤ) : ℤ) : ZMod ell) = 1
      have h1 : (ell : ℤ) - 0 = (ell : ℤ) * 1 := by ring
      rw [h1, Int.mul_ediv_cancel_left _ hell_ne_int, Int.cast_one]
    have : Fact (1 < ell) := ⟨by omega⟩
    exact one_ne_zero (hg_one.symm.trans hg_val)

/-- **Sharpness Obstruction (c)**: on `ZMod ell × TrivSqZeroExt ℤ ℤ`, pure torsion and torsion-free
nilpotents witness `ordPiTorsionIdeal < ordPiSatNilIdeal`, with `IsEmpty (ZMod ell →+* K)`. -/
theorem sharpness_torsion_nilpotent_charZero
    (K : Type*) [Field K] [CharZero K] (p : OrdSplitPlace) :
    ((1 : ZMod (ordResPrime p)), (0 : TrivSqZeroExt ℤ ℤ)) ∈
      ordPiTorsionIdeal (ordResPrime p : ZMod (ordResPrime p) × TrivSqZeroExt ℤ ℤ) ∧
      (((0 : ZMod (ordResPrime p)), TrivSqZeroExt.inr (1 : ℤ)) ∈
          ordPiSatNilIdeal (ordResPrime p : ZMod (ordResPrime p) × TrivSqZeroExt ℤ ℤ) ∧
        ((0 : ZMod (ordResPrime p)), TrivSqZeroExt.inr (1 : ℤ)) ∉
          ordPiTorsionIdeal (ordResPrime p : ZMod (ordResPrime p) × TrivSqZeroExt ℤ ℤ)) ∧
      ordPiTorsionIdeal (ordResPrime p : ZMod (ordResPrime p) × TrivSqZeroExt ℤ ℤ) <
        ordPiSatNilIdeal (ordResPrime p : ZMod (ordResPrime p) × TrivSqZeroExt ℤ ℤ) ∧
      IsEmpty (ZMod (ordResPrime p) →+* K) := by
  set ell := ordResPrime p
  have hell5 : 5 ≤ ell := (ordSplitPlace_pos_and_odd p).1
  have h1 : ((1 : ZMod ell), (0 : TrivSqZeroExt ℤ ℤ)) ∈
      ordPiTorsionIdeal (ell : ZMod ell × TrivSqZeroExt ℤ ℤ) :=
    ⟨1, by
      rw [pow_one]
      exact Prod.ext (by change (ell : ZMod ell) * 1 = 0
                         simp) (mul_zero _)⟩
  have h2_sat : ((0 : ZMod ell), TrivSqZeroExt.inr (1 : ℤ)) ∈
      ordPiSatNilIdeal (ell : ZMod ell × TrivSqZeroExt ℤ ℤ) :=
    ⟨0, 2, by
      rw [pow_zero, one_mul, pow_two]
      exact Prod.ext rfl (TrivSqZeroExt.inr_mul_inr ℤ (1 : ℤ) (1 : ℤ))⟩
  have hpow_inr : ∀ k : ℕ, (ell : TrivSqZeroExt ℤ ℤ) ^ k * TrivSqZeroExt.inr (1 : ℤ) =
      TrivSqZeroExt.inr ((ell : ℤ) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih]
      have hinl : (ell : TrivSqZeroExt ℤ ℤ) = TrivSqZeroExt.inl (ell : ℤ) := rfl
      rw [hinl, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, ← pow_succ']
  have h2_not_tor : ((0 : ZMod ell), TrivSqZeroExt.inr (1 : ℤ)) ∉
      ordPiTorsionIdeal (ell : ZMod ell × TrivSqZeroExt ℤ ℤ) := fun ⟨k, hk⟩ ↦ by
    have hprod : (ell : TrivSqZeroExt ℤ ℤ) ^ k * TrivSqZeroExt.inr (1 : ℤ) = 0 :=
      congrArg Prod.snd hk
    rw [hpow_inr k] at hprod
    exact pow_ne_zero k (by positivity : (ell : ℤ) ≠ 0) (congrArg TrivSqZeroExt.snd hprod)
  refine ⟨h1, ⟨h2_sat, h2_not_tor⟩,
    lt_of_le_of_ne (ordPiSatNilIdeal_le_and_isRadical _).1 (fun hEq ↦ h2_not_tor (hEq ▸ h2_sat)),
    ⟨fun φ ↦ ?_⟩⟩
  have hcast : φ (ell : ZMod ell) = (ell : K) := map_natCast φ ell
  rw [CharP.cast_eq_zero (ZMod ell) ell, map_zero] at hcast
  exact Nat.cast_ne_zero.mpr (by omega) hcast.symm

/-- **Sharpness Obstruction (d)**: even multiplier `ν(c_v) = +1` yields real-place dimension `6 g^+`
and strictly negative Greenberg-Wiles defect `-3 * g^+ < 0`. -/
theorem sharpness_cmEvenMultiplier_imbalance (K : Type*) [Field K] [CharZero K]
    (c : CmSplitDecomposition) :
    Module.Finite K (Fin (cmRealDegree c) → ordSymSubmodule3 K) ∧
      Module.finrank K (Fin (cmRealDegree c) → ordSymSubmodule3 K) = 6 * cmRealDegree c ∧
      ((cmTotalFramedOrdDim3 c : ℤ) - 9 * (cmSplitPlaceCount c : ℤ) -
        (Module.finrank K (Fin (cmRealDegree c) → ordSymSubmodule3 K) : ℤ)) =
          -3 * (cmRealDegree c : ℤ) ∧
      ((cmTotalFramedOrdDim3 c : ℤ) - 9 * (cmSplitPlaceCount c : ℤ) -
        (Module.finrank K (Fin (cmRealDegree c) → ordSymSubmodule3 K) : ℤ)) < 0 := by
  obtain ⟨_, hSymFin, _, hSymDim⟩ := finrank_ordSkew_and_ordSym3 K
  have : Module.Finite K (ordSymSubmodule3 K) := hSymFin
  have hEvenDim :
      Module.finrank K (Fin (cmRealDegree c) → ordSymSubmodule3 K) = 6 * cmRealDegree c := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hSymDim, Nat.mul_comm]
  obtain ⟨_, hgpos, hTot, _⟩ := cmTotalFramedOrdDim3_balance c
  have hdefect :
      ((cmTotalFramedOrdDim3 c : ℤ) - 9 * (cmSplitPlaceCount c : ℤ) -
        (Module.finrank K (Fin (cmRealDegree c) → ordSymSubmodule3 K) : ℤ)) =
          -3 * (cmRealDegree c : ℤ) := by
    rw [hEvenDim, hTot]
    push_cast
    ring
  exact ⟨inferInstance, hEvenDim, hdefect, by omega⟩

/-- **Sharpness Obstruction (e)**: over `ZMod 2`, `ordSkewSubmodule3 = ordSymSubmodule3` contains
`1`, fails to span `M_3(ZMod 2)`, and jumps in dimension from `3` to `6`. -/
theorem sharpness_charTwo_skewSym_collapse :
    ordSkewSubmodule3 (ZMod 2) = ordSymSubmodule3 (ZMod 2) ∧
      ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∈ ordSkewSubmodule3 (ZMod 2) ∧
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 0 ≠ 0) ∧
      ordSkewSubmodule3 (ZMod 2) ⊔ ordSymSubmodule3 (ZMod 2) ≠ ⊤ ∧
      (Module.Finite (ZMod 2) (ordSkewSubmodule3 (ZMod 2)) ∧
        Module.finrank (ZMod 2) (ordSkewSubmodule3 (ZMod 2)) = 6) := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hEq : ordSkewSubmodule3 (ZMod 2) = ordSymSubmodule3 (ZMod 2) := by
    ext X
    simp only [mem_ordSkewSubmodule3_iff, mem_ordSymSubmodule3_iff]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ (congrFun (congrFun h i) j).trans (hneg (X i j)),
      fun h ↦ Matrix.ext fun i j ↦ (congrFun (congrFun h i) j).trans (hneg (X i j)).symm⟩
  have hone : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∈ ordSkewSubmodule3 (ZMod 2) := by
    rw [hEq, mem_ordSymSubmodule3_iff, Matrix.transpose_one]
  have hsup : ordSkewSubmodule3 (ZMod 2) ⊔ ordSymSubmodule3 (ZMod 2) ≠ ⊤ := by
    rw [hEq, sup_idem]
    intro htop
    let E : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
    have hE : E ∈ ordSymSubmodule3 (ZMod 2) := htop ▸ Submodule.mem_top
    exact one_ne_zero (congrFun (congrFun hE 1) 0)
  have hFin : Module.Finite (ZMod 2) (ordSkewSubmodule3 (ZMod 2)) :=
    hEq ▸ Module.Finite.equiv (ordSymCoordEquiv3 (ZMod 2))
  have hDim : Module.finrank (ZMod 2) (ordSkewSubmodule3 (ZMod 2)) = 6 := by
    rw [hEq, ← (ordSymCoordEquiv3 (ZMod 2)).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hEq, ⟨hone, by simp⟩, hsup, ⟨hFin, hDim⟩⟩

end NumberTheory.GaloisDeformation.OrdinaryWeightG3
