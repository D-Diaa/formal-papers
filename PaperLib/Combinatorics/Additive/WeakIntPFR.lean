module

public import PaperLib.Combinatorics.Additive.FreimanStructure
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Marton Exponents, Integer Affine Rank, and Weak Integer PFR Exponents

This module develops the exponent predicates and structural properties for Marton's polynomial
Freiman–Ruzsa formulation in characteristic `2` and the weak polynomial Freiman–Ruzsa formulation on
finite-dimensional integer lattices `Fin D → ℤ`, together with the integer affine-rank theory on
`Fin D → ℤ`, proved under standard Lean axioms.

1. **Marton polynomial Freiman–Ruzsa exponents (`ZMod.IsMartonPFRExponent`)**: for `C : ℝ`, every
   nonempty `A ⊆ Fin n → ZMod 2` with `#(A + A) ≤ K * #A` is covered by at most `2 * K ^ C` cosets
   of a subspace `H ≤ Fin n → ZMod 2` with `Nat.card H ≤ #A`. Under standard Lean axioms, we prove
   `1 ≤ K`, exponent monotonicity, parameter nonnegativity `0 ≤ C`, the quadratic coset-to-doubling
   converse `#(A + A) ≤ (r.choose 2 + 1) * #A` whenever `#T ≤ r`, and factor-of-`2` sharpness
   `2 ≤ #T` on `(Finset.univ : Finset (Fin n → ZMod 2)).erase 0` for `2 ≤ n`.
2. **Integer affine rank and `ℤ`-module rank bridge (`Finset.intAffineRank`)**: coordinatewise cast
   `Finset.intToRatEmbedding D : (Fin D → ℤ) ↪ (Fin D → ℚ)`, elementary cardinality and ambient
   dimension bounds, exact equality with `Module.finrank ℤ (vectorSpan ℤ A)`, translation,
   negation, and injective `ℤ`-linear invariance, and full-rank evaluation on
   `Finset.stdIntSimplex D`.
3. **Weak integer polynomial Freiman–Ruzsa exponents (`Finset.IsWeakIntPFRExponent`)**: for
   `C₁ C₂ : ℝ`, every nonempty `A ⊆ Fin D → ℤ` with `#(A + A) ≤ K * #A` admits `A' ⊆ A` with
   `#A * K ^ (-C₁ / 2) ≤ #A'` and `A'.intAffineRank ≤ C₂ * Real.log K`. Under standard Lean axioms,
   we prove parameter monotonicity, nonempty subset extraction, nonnegativity `0 ≤ C₁` and
   `0 ≤ C₂`, and the unconditional torsion-free small-doubling base case `K < 3 / 2`.

## Main declarations

* `ZMod.IsMartonPFRExponent`, `ZMod.isMartonPFRExponent_def`, `ZMod.isMartonPFRExponent_iff`,
  `ZMod.one_le_of_nonempty_of_card_add_self_le`, `ZMod.IsMartonPFRExponent.mono`,
  `ZMod.IsMartonPFRExponent.nonneg`: Marton PFR exponent predicate and basic parameter laws.
* `ZMod.card_add_self_le_choose_two_add_one`, `ZMod.card_add_self_le_choose_two_add_one_mul_card`,
  `ZMod.card_univ_erase_zero`, `ZMod.card_add_self_univ_erase_zero`,
  `ZMod.two_le_cosets_erase_zero`: characteristic-`2` coset-to-doubling converse and factor-of-`2`
  sharpness on punctured hypercubes.
* `Finset.intToRatEmbedding`, `Finset.intToRatEmbedding_apply`, `Finset.intAffineRank`,
  `Finset.intAffineRank_def`, `Finset.intAffineRank_empty`, `Finset.intAffineRank_singleton`,
  `Finset.intAffineRank_mono`, `Finset.intAffineRank_le_card_sub_one`,
  `Finset.intAffineRank_le_card`, `Finset.intAffineRank_le_dim`: integer affine rank and bounds.
* `Finset.finrank_span_rat_image_intToRatEmbedding`,
  `Finset.intAffineRank_eq_finrank_vectorSpan_int`, `Finset.intAffineRank_eq_finrank_span_sub`:
  exact bridge between rational affine rank and free `ℤ`-module rank over PID submodules.
* `Finset.intAffineRank_image_add_left`, `Finset.intAffineRank_image_add_right`,
  `Finset.intAffineRank_image_of_injective_linearMap`, `Finset.intAffineRank_image_linearEquiv`,
  `Finset.intAffineRank_neg`, `Finset.stdIntSimplex`, `Finset.stdIntSimplex_def`,
  `Finset.mem_stdIntSimplex_iff`, `Finset.stdIntSimplex_nonempty`, `Finset.card_stdIntSimplex`,
  `Finset.intAffineRank_stdIntSimplex`: invariance properties and full-rank integer simplex witness.
* `Finset.IsWeakIntPFRExponent`, `Finset.isWeakIntPFRExponent_def`,
  `Finset.isWeakIntPFRExponent_iff`, `Finset.one_le_of_nonempty_of_card_add_self_le`,
  `Finset.IsWeakIntPFRExponent.mono`, `Finset.IsWeakIntPFRExponent.exists_nonempty_subset`,
  `Finset.IsWeakIntPFRExponent.nonneg_left`, `Finset.IsWeakIntPFRExponent.nonneg_right`,
  `Finset.card_eq_one_of_card_add_self_lt_three_halves`,
  `Finset.exists_weak_pfr_subset_of_lt_three_halves`: weak integer PFR exponent predicate,
  structural laws, and unconditional `K < 3 / 2` base case.
-/

public section

open scoped Finset Pointwise

namespace ZMod

section MartonPFR

/-- Marton polynomial Freiman–Ruzsa exponent `C` over `Fin n → ZMod 2`: for every `n : ℕ`, every
nonempty finite subset `A ⊆ Fin n → ZMod 2`, and every `K : ℝ` satisfying `#(A + A) ≤ K * #A`,
there exist a subspace `H : Submodule (ZMod 2) (Fin n → ZMod 2)` and a finite translate set
`T ⊆ Fin n → ZMod 2` such that `Nat.card H ≤ #A`, `#T ≤ 2 * K ^ C`, and `A ⊆ T + H`. -/
def IsMartonPFRExponent (C : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃A : Finset (Fin n → ZMod 2)⦄, A.Nonempty →
    ∀ ⦃K : ℝ⦄, (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
      ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
        Nat.card H ≤ #A ∧ (#T : ℝ) ≤ 2 * K ^ C ∧
          (A : Set (Fin n → ZMod 2)) ⊆ (T : Set (Fin n → ZMod 2)) + (H : Set (Fin n → ZMod 2))

/-- Definitional unfolding of `ZMod.IsMartonPFRExponent`. -/
theorem isMartonPFRExponent_def (C : ℝ) :
    IsMartonPFRExponent C =
      ∀ ⦃n : ℕ⦄ ⦃A : Finset (Fin n → ZMod 2)⦄, A.Nonempty →
        ∀ ⦃K : ℝ⦄, (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
          ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
            Nat.card H ≤ #A ∧ (#T : ℝ) ≤ 2 * K ^ C ∧
              (A : Set (Fin n → ZMod 2)) ⊆
                (T : Set (Fin n → ZMod 2)) + (H : Set (Fin n → ZMod 2)) := by
  rfl

/-- Characterization of `ZMod.IsMartonPFRExponent`. -/
@[simp, grind =]
theorem isMartonPFRExponent_iff {C : ℝ} :
    IsMartonPFRExponent C ↔
      ∀ ⦃n : ℕ⦄ ⦃A : Finset (Fin n → ZMod 2)⦄, A.Nonempty →
        ∀ ⦃K : ℝ⦄, (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
          ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
            Nat.card H ≤ #A ∧ (#T : ℝ) ≤ 2 * K ^ C ∧
              (A : Set (Fin n → ZMod 2)) ⊆
                (T : Set (Fin n → ZMod 2)) + (H : Set (Fin n → ZMod 2)) := by
  rfl

/-- Any nonempty finite subset `A ⊆ Fin n → ZMod 2` satisfying `#(A + A) ≤ K * #A` forces
`1 ≤ K`, proved under standard Lean axioms. -/
theorem one_le_of_nonempty_of_card_add_self_le {n : ℕ} {A : Finset (Fin n → ZMod 2)}
    (hA : A.Nonempty) {K : ℝ} (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    1 ≤ K := by
  have hpos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcard : (#A : ℝ) ≤ (#(A + A) : ℝ) := Nat.cast_le.mpr Finset.card_le_card_add_self
  nlinarith

/-- Exponent monotonicity of `ZMod.IsMartonPFRExponent`: if `C₁ ≤ C₂` and `C₁` is a Marton PFR
exponent, then `C₂` is also a Marton PFR exponent, proved under standard Lean axioms. -/
theorem IsMartonPFRExponent.mono {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (h : IsMartonPFRExponent C₁) :
    IsMartonPFRExponent C₂ := by
  intro n A hA K hK
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hK
  obtain ⟨H, T, hH, hT, hAT⟩ := h hA hK
  refine ⟨H, T, hH, hT.trans ?_, hAT⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 hC) (by norm_num)

/-- Every Marton polynomial Freiman–Ruzsa exponent `C` satisfies `0 ≤ C`, proved under standard
Lean axioms by testing `A = {0}` at large doubling parameter `K`. -/
theorem IsMartonPFRExponent.nonneg {C : ℝ} (h : IsMartonPFRExponent C) : 0 ≤ C := by
  by_contra hlt
  push Not at hlt
  let A : Finset (Fin 0 → ZMod 2) := {0}
  have hA : A.Nonempty := Finset.singleton_nonempty 0
  let K : ℝ := (3 : ℝ) ^ (-1 / C)
  have hexp_pos : 0 < -1 / C := div_pos_of_neg_of_neg (by norm_num) hlt
  have hK_gt : 1 < K := Real.one_lt_rpow (by norm_num) hexp_pos
  have hadd : (#(A + A) : ℝ) ≤ K * (#A : ℝ) := by
    have hAA : A + A = {0} := by simp [A]
    rw [hAA]
    simp only [A, Finset.card_singleton, Nat.cast_one, mul_one]
    exact hK_gt.le
  obtain ⟨H, T, _, hT, hAT⟩ := h hA hadd
  have h0_mem : (0 : Fin 0 → ZMod 2) ∈ (T : Set (Fin 0 → ZMod 2)) + (H : Set (Fin 0 → ZMod 2)) :=
    hAT (by simp [A])
  rcases Set.mem_add.mp h0_mem with ⟨t, ht, _, _, _⟩
  have hT_pos : 1 ≤ #T := Finset.card_pos.mpr ⟨t, Finset.mem_coe.mp ht⟩
  have hT_real : (1 : ℝ) ≤ (#T : ℝ) := Nat.one_le_cast.mpr hT_pos
  have hKC : K ^ C = (1 / 3 : ℝ) := by
    dsimp [K]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hmul : (-1 / C) * C = -1 := div_mul_cancel₀ (-1) hlt.ne
    rw [hmul]
    norm_num
  rw [hKC] at hT
  linarith

private lemma pi_zmod_two_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

/-- In `Fin n → ZMod 2`, every finite subset `T` satisfies `#(T + T) ≤ (#T).choose 2 + 1`, since
diagonal sums collapse to `0` and off-diagonal sums are symmetric, proved under standard Lean
axioms. -/
theorem card_add_self_le_choose_two_add_one {n : ℕ} (T : Finset (Fin n → ZMod 2)) :
    #(T + T) ≤ (#T).choose 2 + 1 := by
  induction T using Finset.cons_induction with
  | empty =>
    simp
  | cons x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · have hsingleton :
        Finset.cons x ∅ hx + Finset.cons x ∅ hx = ({0} : Finset (Fin n → ZMod 2)) := by
        ext z
        simp [pi_zmod_two_add_self]
      rw [hsingleton]
      simp
    · have hsub :
        Finset.cons x s hx + Finset.cons x s hx ⊆ (s + s) ∪ s.image (x + ·) := by
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
        simp only [Finset.mem_cons] at ha hb
        simp only [Finset.mem_union, Finset.mem_image]
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · left
          rw [pi_zmod_two_add_self b, ← pi_zmod_two_add_self y]
          exact Finset.add_mem_add hy hy
        · right
          exact ⟨b, hb, rfl⟩
        · right
          exact ⟨a, ha, add_comm b a⟩
        · left
          exact Finset.add_mem_add ha hb
      have hcard_le :
          #(Finset.cons x s hx + Finset.cons x s hx) ≤ #(s + s) + #s := by
        calc
          #(Finset.cons x s hx + Finset.cons x s hx)
            ≤ #((s + s) ∪ s.image (x + ·)) := Finset.card_le_card hsub
          _ ≤ #(s + s) + #(s.image (x + ·)) := Finset.card_union_le _ _
          _ ≤ #(s + s) + #s := Nat.add_le_add_left Finset.card_image_le _
      have hchoose : (#(Finset.cons x s hx)).choose 2 = (#s).choose 2 + #s := by
        rw [Finset.card_cons, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      omega

/-- **Coset-to-doubling converse in characteristic `2`**: if `A ⊆ Fin n → ZMod 2` is covered by
`#T ≤ r` translates of a subspace `H ≤ Fin n → ZMod 2` satisfying `Nat.card H ≤ #A`, then
`#(A + A) ≤ (r.choose 2 + 1) * #A`, proved under standard Lean axioms. -/
theorem card_add_self_le_choose_two_add_one_mul_card {n r : ℕ}
    {A T : Finset (Fin n → ZMod 2)} {H : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hH : Nat.card H ≤ #A)
    (hAT : (A : Set (Fin n → ZMod 2)) ⊆ (T : Set (Fin n → ZMod 2)) + (H : Set (Fin n → ZMod 2)))
    (hr : #T ≤ r) :
    #(A + A) ≤ (r.choose 2 + 1) * #A := by
  classical
  let H₀ : Finset (Fin n → ZMod 2) := (H : Set (Fin n → ZMod 2)).toFinset
  have hH₀_card : #H₀ = Nat.card H := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  have hA_sub : A ⊆ T + H₀ := by
    rw [← Finset.coe_subset, Finset.coe_add, Set.coe_toFinset]
    exact hAT
  have hH₀_add : H₀ + H₀ ⊆ H₀ := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
    exact Set.mem_toFinset.mpr (H.add_mem (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv))
  have hAA_sub : A + A ⊆ (T + T) + H₀ := by
    calc
      A + A ⊆ (T + H₀) + (T + H₀) := Finset.add_subset_add hA_sub hA_sub
      _ = (T + T) + (H₀ + H₀) := add_add_add_comm T H₀ T H₀
      _ ⊆ (T + T) + H₀ := Finset.add_subset_add Finset.Subset.rfl hH₀_add
  have hTT : #(T + T) ≤ r.choose 2 + 1 :=
    (card_add_self_le_choose_two_add_one T).trans
      (Nat.add_le_add_right (Nat.choose_mono 2 hr) 1)
  calc
    #(A + A) ≤ #((T + T) + H₀) := Finset.card_le_card hAA_sub
    _ ≤ #(T + T) * #H₀ := Finset.card_add_le
    _ = #(T + T) * Nat.card H := by rw [hH₀_card]
    _ ≤ (r.choose 2 + 1) * #A := Nat.mul_le_mul hTT hH

/-- Exact cardinality of the punctured hypercube
`(Finset.univ : Finset (Fin n → ZMod 2)).erase 0`. -/
theorem card_univ_erase_zero (n : ℕ) :
    #((Finset.univ : Finset (Fin n → ZMod 2)).erase 0) = 2 ^ n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_fin, ZMod.card]

/-- For `2 ≤ n`, the sumset of the punctured hypercube
`A = (Finset.univ : Finset (Fin n → ZMod 2)).erase 0` with itself equals all of `Finset.univ` and
has cardinality `2 ^ n`, proved under standard Lean axioms. -/
theorem card_add_self_univ_erase_zero {n : ℕ} (hn : 2 ≤ n) :
    #(((Finset.univ : Finset (Fin n → ZMod 2)).erase 0) +
      ((Finset.univ : Finset (Fin n → ZMod 2)).erase 0)) = 2 ^ n := by
  let A : Finset (Fin n → ZMod 2) := (Finset.univ : Finset (Fin n → ZMod 2)).erase 0
  have hAA : A + A = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    let e₀ : Fin n → ZMod 2 := Pi.single i₀ 1
    let e₁ : Fin n → ZMod 2 := Pi.single i₁ 1
    have he₀ : e₀ ≠ 0 := by
      intro h
      have h1 : (1 : ZMod 2) = 0 := by simpa [e₀] using congrFun h i₀
      exact one_ne_zero h1
    have he₁ : e₁ ≠ 0 := by
      intro h
      have h1 : (1 : ZMod 2) = 0 := by simpa [e₁] using congrFun h i₁
      exact one_ne_zero h1
    have he₀₁ : e₀ ≠ e₁ := by
      intro h
      have h1 : (1 : ZMod 2) = 0 := by
        simpa [e₀, e₁, Pi.single_eq_of_ne hi] using congrFun h i₀
      exact one_ne_zero h1
    by_cases hx : x = 0
    · subst hx
      rw [← pi_zmod_two_add_self e₀]
      exact Finset.add_mem_add (Finset.mem_erase.mpr ⟨he₀, Finset.mem_univ _⟩)
        (Finset.mem_erase.mpr ⟨he₀, Finset.mem_univ _⟩)
    · let y : Fin n → ZMod 2 := if x = e₀ then e₁ else e₀
      have hy0 : y ≠ 0 := by
        dsimp [y]
        split_ifs with hxe
        · exact he₁
        · exact he₀
      have hyx : y ≠ x := by
        dsimp [y]
        split_ifs with hxe
        · rw [hxe]
          exact he₀₁.symm
        · exact Ne.symm hxe
      have hy_add_ne : y + x ≠ 0 := by
        intro hsum
        apply hyx
        calc
          y = y + (y + x) := by rw [hsum, add_zero]
          _ = (y + y) + x := (add_assoc y y x).symm
          _ = x := by rw [pi_zmod_two_add_self, zero_add]
      have hsum_eq : y + (y + x) = x := by
        rw [← add_assoc, pi_zmod_two_add_self, zero_add]
      rw [← hsum_eq]
      exact Finset.add_mem_add (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩)
        (Finset.mem_erase.mpr ⟨hy_add_ne, Finset.mem_univ _⟩)
  change #(A + A) = 2 ^ n
  rw [hAA, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card]

/-- **Factor-of-`2` sharpness for Marton's conjecture**: for `2 ≤ n`, the punctured hypercube
`A = (Finset.univ : Finset (Fin n → ZMod 2)).erase 0` satisfies `#A = 2 ^ n - 1`,
`#(A + A) = 2 ^ n` (so `#(A + A) / #A → 1`), yet any subspace `H ≤ Fin n → ZMod 2` with
`Nat.card H ≤ #A` and translate set `T` covering `A ⊆ T + H` necessarily satisfies `2 ≤ #T`,
proved under standard Lean axioms. -/
theorem two_le_cosets_erase_zero {n : ℕ} (hn : 2 ≤ n) :
    let A : Finset (Fin n → ZMod 2) := (Finset.univ : Finset (Fin n → ZMod 2)).erase 0
    #A = 2 ^ n - 1 ∧ #(A + A) = 2 ^ n ∧
      ∀ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
        Nat.card H ≤ #A →
          (A : Set (Fin n → ZMod 2)) ⊆
            (T : Set (Fin n → ZMod 2)) + (H : Set (Fin n → ZMod 2)) →
          2 ≤ #T := by
  refine ⟨card_univ_erase_zero n, card_add_self_univ_erase_zero hn, ?_⟩
  intro H T hH hAT
  classical
  let A : Finset (Fin n → ZMod 2) := (Finset.univ : Finset (Fin n → ZMod 2)).erase 0
  let H₀ : Finset (Fin n → ZMod 2) := (H : Set (Fin n → ZMod 2)).toFinset
  have hH₀_card : #H₀ = Nat.card H := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  have hA_sub : A ⊆ T + H₀ := by
    rw [← Finset.coe_subset, Finset.coe_add, Set.coe_toFinset]
    exact hAT
  have hcard_cov : #A ≤ #T * Nat.card H := by
    calc
      #A ≤ #(T + H₀) := Finset.card_le_card hA_sub
      _ ≤ #T * #H₀ := Finset.card_add_le
      _ = #T * Nat.card H := by rw [hH₀_card]
  have hpow_ge : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hcardA : #A = 2 ^ n - 1 := card_univ_erase_zero n
  have hH_le : Nat.card H ≤ 2 ^ n - 1 := by
    simpa only [A, card_univ_erase_zero] using hH
  have hlagrange : Nat.card H * H.toAddSubgroup.index = 2 ^ n := by
    have hmul := AddSubgroup.card_mul_index H.toAddSubgroup
    have hcardG : Nat.card (Fin n → ZMod 2) = 2 ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
        ZMod.card]
    simpa [hcardG] using hmul
  have hidx_ge_two : 2 ≤ H.toAddSubgroup.index := by
    by_contra hlt
    have h01 : H.toAddSubgroup.index = 0 ∨ H.toAddSubgroup.index = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, mul_zero] at hlagrange
      omega
    · rw [h1, mul_one] at hlagrange
      omega
  have h2H : 2 * Nat.card H ≤ 2 ^ n := by
    calc
      2 * Nat.card H = Nat.card H * 2 := Nat.mul_comm _ _
      _ ≤ Nat.card H * H.toAddSubgroup.index := Nat.mul_le_mul_left _ hidx_ge_two
      _ = 2 ^ n := hlagrange
  by_contra hT_lt
  have hT_le : #T ≤ 1 := by omega
  have hA_le_H : 2 ^ n - 1 ≤ Nat.card H := by
    calc
      2 ^ n - 1 = #A := hcardA.symm
      _ ≤ #T * Nat.card H := hcard_cov
      _ ≤ 1 * Nat.card H := Nat.mul_le_mul_right _ hT_le
      _ = Nat.card H := one_mul _
  omega

end MartonPFR

end ZMod

namespace Finset

section IntAffineRank

/-- Coordinatewise cast embedding `(Fin D → ℤ) ↪ (Fin D → ℚ)`. -/
def intToRatEmbedding (D : ℕ) : (Fin D → ℤ) ↪ (Fin D → ℚ) where
  toFun x i := (x i : ℚ)
  inj' _ _ h := funext fun i ↦ Int.cast_injective (congrFun h i)

/-- Coordinatewise evaluation of `Finset.intToRatEmbedding`. -/
@[simp, grind =]
theorem intToRatEmbedding_apply (D : ℕ) (x : Fin D → ℤ) (i : Fin D) :
    intToRatEmbedding D x i = (x i : ℚ) := by
  rfl

/-- The integer affine rank of a finite subset `A ⊆ Fin D → ℤ`, defined as the rational affine
rank of its image in `Fin D → ℚ`. -/
noncomputable def intAffineRank {D : ℕ} (A : Finset (Fin D → ℤ)) : ℕ :=
  ratAffineRank (A.map (intToRatEmbedding D))

/-- Definitional unfolding of `Finset.intAffineRank`. -/
theorem intAffineRank_def {D : ℕ} (A : Finset (Fin D → ℤ)) :
    A.intAffineRank = ratAffineRank (A.map (intToRatEmbedding D)) := by
  rfl

@[simp, grind =]
theorem intAffineRank_empty {D : ℕ} :
    (∅ : Finset (Fin D → ℤ)).intAffineRank = 0 := by
  simp [intAffineRank_def]

@[simp, grind =]
theorem intAffineRank_singleton {D : ℕ} (a : Fin D → ℤ) :
    ({a} : Finset (Fin D → ℤ)).intAffineRank = 0 := by
  simp [intAffineRank_def]

/-- Monotonicity of `Finset.intAffineRank` under subset inclusion, proved under standard Lean
axioms. -/
theorem intAffineRank_mono {D : ℕ} {A B : Finset (Fin D → ℤ)} (hAB : A ⊆ B) :
    A.intAffineRank ≤ B.intAffineRank := by
  rw [intAffineRank_def, intAffineRank_def, ratAffineRank_def, ratAffineRank_def]
  apply Submodule.finrank_mono
  apply vectorSpan_mono ℚ
  exact Finset.coe_subset.mpr (Finset.map_subset_map.mpr hAB)

/-- Every nonempty finite subset `A ⊆ Fin D → ℤ` has integer affine rank at most `#A - 1`, proved
under standard Lean axioms. -/
theorem intAffineRank_le_card_sub_one {D : ℕ} {A : Finset (Fin D → ℤ)} (hA : A.Nonempty) :
    A.intAffineRank ≤ #A - 1 := by
  rw [intAffineRank_def]
  simpa using ratAffineRank_le_card_sub_one hA.map

/-- Every finite subset `A ⊆ Fin D → ℤ` has integer affine rank at most `#A`, proved under standard
Lean axioms. -/
theorem intAffineRank_le_card {D : ℕ} (A : Finset (Fin D → ℤ)) :
    A.intAffineRank ≤ #A := by
  rw [intAffineRank_def]
  simpa using ratAffineRank_le_card (A.map (intToRatEmbedding D))

/-- Every finite subset `A ⊆ Fin D → ℤ` has integer affine rank at most the ambient dimension `D`,
proved under standard Lean axioms. -/
theorem intAffineRank_le_dim {D : ℕ} (A : Finset (Fin D → ℤ)) :
    A.intAffineRank ≤ D := by
  rw [intAffineRank_def, ratAffineRank_def]
  calc
    Module.finrank ℚ (vectorSpan ℚ ((A.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) :
        Set (Fin D → ℚ)))
      ≤ Module.finrank ℚ (Fin D → ℚ) := Submodule.finrank_le _
    _ = D := Module.finrank_fin_fun ℚ

private def intToRatLinearMap (D : ℕ) : (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℚ) where
  toFun := intToRatEmbedding D
  map_add' x y := by ext i; simp
  map_smul' n x := by ext i; simp

/-- Over the principal ideal domain `ℤ`, the `ℚ`-span of the image of any submodule
`W ≤ (Fin D → ℤ)` in `Fin D → ℚ` has `ℚ`-dimension equal to `Module.finrank ℤ W`, proved under
standard Lean axioms. -/
theorem finrank_span_rat_image_intToRatEmbedding (D : ℕ) (W : Submodule ℤ (Fin D → ℤ)) :
    Module.finrank ℚ (Submodule.span ℚ (intToRatEmbedding D '' (W : Set (Fin D → ℤ)))) =
      Module.finrank ℤ W := by
  let r : ℕ := Module.finrank ℤ W
  let b : Module.Basis (Fin r) ℤ W := Module.finBasis ℤ W
  let v : Fin r → (Fin D → ℚ) := fun k ↦ intToRatEmbedding D (b k : Fin D → ℤ)
  have hv_lin : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    let N : ℕ := ∏ j : Fin r, (q j).den
    have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ Rat.den_pos (q j)
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    let m : Fin r → ℤ := fun k ↦ (q k).num * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℤ)
    have hmk : ∀ k : Fin r, (m k : ℚ) = (N : ℚ) * q k := fun k ↦ by
      have hN_eq : ((q k).den : ℚ) * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ k)
      have hq_den : q k * ((q k).den : ℚ) = ((q k).num : ℚ) := Rat.mul_den_eq_num (q k)
      calc
        (m k : ℚ) = ((q k).num : ℚ) * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℚ) := by
          simp [m]
        _ = (q k * ((q k).den : ℚ)) * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℚ) := by
          rw [hq_den]
        _ = (N : ℚ) * q k := by
          rw [← hN_eq]; ring
    have hsum_int : ∑ k : Fin r, m k • b k = 0 := by
      apply Subtype.ext
      ext i
      apply Int.cast_injective (α := ℚ)
      have hcoe : (((∑ k : Fin r, m k • b k : W) : Fin D → ℤ) i : ℚ) =
          ∑ k : Fin r, (m k : ℚ) * ((b k : Fin D → ℤ) i : ℚ) := by
        simp
      have hi : ∑ k : Fin r, q k * v k i = 0 := by
        simpa [Pi.zero_apply] using congrFun hq i
      rw [hcoe, Submodule.coe_zero, Pi.zero_apply, Int.cast_zero]
      calc
        ∑ k : Fin r, (m k : ℚ) * ((b k : Fin D → ℤ) i : ℚ)
          = ∑ k : Fin r, ((N : ℚ) * q k) * v k i := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hmk k]
            rfl
        _ = (N : ℚ) * ∑ k : Fin r, q k * v k i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [hi, mul_zero]
    have hm_zero : ∀ k : Fin r, m k = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent m hsum_int
    intro k
    have hmul_zero : (N : ℚ) * q k = 0 := by
      rw [← hmk k, hm_zero k, Int.cast_zero]
    exact (mul_eq_zero.mp hmul_zero).resolve_left hN_ne
  have hspan_eq :
      Submodule.span ℚ (intToRatEmbedding D '' (W : Set (Fin D → ℤ))) =
        Submodule.span ℚ (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      have hw_sum : (⟨w, hw⟩ : W) = ∑ k : Fin r, (b.repr ⟨w, hw⟩ k) • b k :=
        (b.sum_repr ⟨w, hw⟩).symm
      have hy_eq :
          intToRatEmbedding D w = ∑ k : Fin r, ((b.repr ⟨w, hw⟩ k : ℚ)) • v k := by
        ext i
        have hwi : w i = ∑ k : Fin r, b.repr ⟨w, hw⟩ k * (b k : Fin D → ℤ) i := by
          have hval := congrArg (fun u : W ↦ (u : Fin D → ℤ) i) hw_sum
          simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul] using hval
        simp [v, hwi]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨(b k : Fin D → ℤ), (b k).2, rfl⟩
  rw [hspan_eq, finrank_span_eq_card hv_lin, Fintype.card_fin]

private theorem span_rat_image_span_int {D : ℕ} (S : Set (Fin D → ℤ)) :
    Submodule.span ℚ (intToRatEmbedding D '' (Submodule.span ℤ S : Set (Fin D → ℤ))) =
      Submodule.span ℚ (intToRatEmbedding D '' S) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun y _ ↦
      intToRatEmbedding D y ∈ Submodule.span ℚ (intToRatEmbedding D '' S)) ?_ ?_ ?_ ?_ hx
    · exact fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩
    · change intToRatLinearMap D 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      change intToRatLinearMap D (x + y) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro n x _ ihx
      have hsmul : intToRatEmbedding D (n • x) = (n : ℚ) • intToRatEmbedding D x := by
        ext i; simp
      rw [hsmul]
      exact Submodule.smul_mem _ (n : ℚ) ihx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

/-- **Exact `ℤ`-module rank characterization**: the integer affine rank of `A ⊆ Fin D → ℤ` equals
the `ℤ`-rank of the direction submodule `vectorSpan ℤ (A : Set (Fin D → ℤ))`, proved under standard
Lean axioms. -/
theorem intAffineRank_eq_finrank_vectorSpan_int {D : ℕ} (A : Finset (Fin D → ℤ)) :
    A.intAffineRank = Module.finrank ℤ (vectorSpan ℤ (A : Set (Fin D → ℤ))) := by
  rw [intAffineRank_def, ratAffineRank_def,
    ← finrank_span_rat_image_intToRatEmbedding D (vectorSpan ℤ (A : Set (Fin D → ℤ)))]
  have hset :
      ((A.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) -ᵥ
          ((A.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) =
        intToRatEmbedding D '' ((A : Set (Fin D → ℤ)) -ᵥ (A : Set (Fin D → ℤ))) := by
    ext y
    simp only [coe_map, Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      refine ⟨a₁ - a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, ?_⟩
      ext i; simp
    · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
      refine ⟨intToRatEmbedding D a₁, ⟨a₁, ha₁, rfl⟩, intToRatEmbedding D a₂, ⟨a₂, ha₂, rfl⟩, ?_⟩
      ext i; simp
  have hsub :
      vectorSpan ℚ ((A.map (intToRatEmbedding D) : Finset (Fin D → ℚ)) : Set (Fin D → ℚ)) =
        Submodule.span ℚ (intToRatEmbedding D '' (vectorSpan ℤ (A : Set (Fin D → ℤ)) :
          Set (Fin D → ℤ))) := by
    rw [vectorSpan_def, vectorSpan_def, span_rat_image_span_int, hset]
  rw [hsub]

/-- **Translated `ℤ`-span characterization**: for any basepoint `a₀ ∈ A`, the integer affine rank
of `A ⊆ Fin D → ℤ` equals the `ℤ`-rank of the submodule generated by `{a - a₀ | a ∈ A}`, proved
under standard Lean axioms. -/
theorem intAffineRank_eq_finrank_span_sub {D : ℕ}
    {A : Finset (Fin D → ℤ)} {a₀ : Fin D → ℤ} (ha₀ : a₀ ∈ A) :
    A.intAffineRank =
      Module.finrank ℤ
        (Submodule.span ℤ (((A.image (· - a₀)) : Finset (Fin D → ℤ)) : Set (Fin D → ℤ))) := by
  rw [intAffineRank_eq_finrank_vectorSpan_int]
  have hset :
      ((· -ᵥ a₀) '' (A : Set (Fin D → ℤ))) =
        (((A.image (· - a₀)) : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) := by
    ext x
    simp [vsub_eq_sub]
  have hsub :
      vectorSpan ℤ (A : Set (Fin D → ℤ)) =
        Submodule.span ℤ (((A.image (· - a₀)) : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) := by
    rw [vectorSpan_eq_span_vsub_set_right ℤ ha₀, hset]
  rw [hsub]

/-- Left-translation invariance of `Finset.intAffineRank`. -/
@[grind =]
theorem intAffineRank_image_add_left {D : ℕ}
    (t : Fin D → ℤ) (A : Finset (Fin D → ℤ)) :
    (A.image (t + ·)).intAffineRank = A.intAffineRank := by
  rw [intAffineRank_eq_finrank_vectorSpan_int, intAffineRank_eq_finrank_vectorSpan_int]
  have hset :
      (((A.image (t + ·) : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) -ᵥ
          ((A.image (t + ·) : Finset (Fin D → ℤ)) : Set (Fin D → ℤ))) =
        ((A : Set (Fin D → ℤ)) -ᵥ (A : Set (Fin D → ℤ))) := by
    ext x
    simp only [coe_image, Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      exact ⟨a₁, ha₁, a₂, ha₂, by abel⟩
    · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      exact ⟨t + a₁, ⟨a₁, ha₁, rfl⟩, t + a₂, ⟨a₂, ha₂, rfl⟩, by abel⟩
  have hsub :
      vectorSpan ℤ ((A.image (t + ·) : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) =
        vectorSpan ℤ (A : Set (Fin D → ℤ)) := by
    rw [vectorSpan_def, vectorSpan_def, hset]
  rw [hsub]

/-- Right-translation invariance of `Finset.intAffineRank`. -/
theorem intAffineRank_image_add_right {D : ℕ}
    (t : Fin D → ℤ) (A : Finset (Fin D → ℤ)) :
    (A.image (· + t)).intAffineRank = A.intAffineRank := by
  have heq : (· + t : (Fin D → ℤ) → (Fin D → ℤ)) = (t + ·) := funext fun a ↦ add_comm a t
  rw [heq, intAffineRank_image_add_left]

/-- Invariance of `Finset.intAffineRank` under injective `ℤ`-linear maps between integer lattices,
proved under standard Lean axioms. -/
theorem intAffineRank_image_of_injective_linearMap {D₁ D₂ : ℕ}
    {f : (Fin D₁ → ℤ) →ₗ[ℤ] (Fin D₂ → ℤ)}
    (hf : Function.Injective f) (A : Finset (Fin D₁ → ℤ)) :
    (A.image f).intAffineRank = A.intAffineRank := by
  rw [intAffineRank_eq_finrank_vectorSpan_int, intAffineRank_eq_finrank_vectorSpan_int]
  have hset :
      ((f '' (A : Set (Fin D₁ → ℤ))) -ᵥ (f '' (A : Set (Fin D₁ → ℤ)))) =
        f '' ((A : Set (Fin D₁ → ℤ)) -ᵥ (A : Set (Fin D₁ → ℤ))) := by
    ext y
    simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      exact ⟨a₁ - a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, map_sub f a₁ a₂⟩
    · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
      exact ⟨f a₁, ⟨a₁, ha₁, rfl⟩, f a₂, ⟨a₂, ha₂, rfl⟩, (map_sub f a₁ a₂).symm⟩
  have hmap :
       vectorSpan ℤ ((A.image f : Finset (Fin D₂ → ℤ)) : Set (Fin D₂ → ℤ)) =
        (vectorSpan ℤ (A : Set (Fin D₁ → ℤ))).map f := by
    rw [coe_image, vectorSpan_def, vectorSpan_def, hset, Submodule.map_span]
  rw [hmap]
  exact (Submodule.equivMapOfInjective f hf (vectorSpan ℤ (A : Set (Fin D₁ → ℤ)))).symm.finrank_eq

/-- Invariance of `Finset.intAffineRank` under `ℤ`-linear equivalences between integer lattices. -/
@[simp, grind =]
theorem intAffineRank_image_linearEquiv {D₁ D₂ : ℕ}
    (e : (Fin D₁ → ℤ) ≃ₗ[ℤ] (Fin D₂ → ℤ)) (A : Finset (Fin D₁ → ℤ)) :
    (A.image e).intAffineRank = A.intAffineRank :=
  intAffineRank_image_of_injective_linearMap (f := e.toLinearMap) e.injective A

/-- Pointwise negation invariance of `Finset.intAffineRank`. -/
@[simp, grind =]
theorem intAffineRank_neg {D : ℕ} (A : Finset (Fin D → ℤ)) :
    (-A).intAffineRank = A.intAffineRank := by
  have hneg : (-A) = A.image (LinearEquiv.neg ℤ (M := Fin D → ℤ)) := by
    ext x
    simp only [mem_neg, mem_image, LinearEquiv.neg_apply]
  rw [hneg, intAffineRank_image_linearEquiv]

/-- The standard integer simplex `{0} ∪ {e_i | i : Fin D}` in `Fin D → ℤ`. -/
def stdIntSimplex (D : ℕ) : Finset (Fin D → ℤ) :=
  insert 0 (Finset.univ.image fun i : Fin D ↦ Pi.single i (1 : ℤ))

/-- Definitional unfolding of `Finset.stdIntSimplex`. -/
theorem stdIntSimplex_def (D : ℕ) :
    stdIntSimplex D = insert 0 (Finset.univ.image fun i : Fin D ↦ Pi.single i (1 : ℤ)) := by
  rfl

/-- Membership characterization for `Finset.stdIntSimplex`. -/
@[simp, grind =]
theorem mem_stdIntSimplex_iff {D : ℕ} {x : Fin D → ℤ} :
    x ∈ stdIntSimplex D ↔ x = 0 ∨ ∃ i : Fin D, Pi.single i (1 : ℤ) = x := by
  simp [stdIntSimplex_def]

/-- `Finset.stdIntSimplex D` is always nonempty. -/
theorem stdIntSimplex_nonempty (D : ℕ) : (stdIntSimplex D).Nonempty :=
  ⟨0, mem_stdIntSimplex_iff.mpr (Or.inl rfl)⟩

/-- Exact cardinality `#(stdIntSimplex D) = D + 1`. -/
@[simp, grind =]
theorem card_stdIntSimplex (D : ℕ) : #(stdIntSimplex D) = D + 1 := by
  rw [stdIntSimplex_def]
  have h0 : (0 : Fin D → ℤ) ∉ (Finset.univ.image fun i : Fin D ↦ Pi.single i (1 : ℤ)) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro i hi
    have h1 : (1 : ℤ) = 0 := by simpa using congrFun hi i
    omega
  have hinj : Function.Injective (fun i : Fin D ↦ Pi.single i (1 : ℤ)) := by
    intro i j hij
    by_contra hne
    have h1 : (Pi.single i (1 : ℤ) : Fin D → ℤ) i = (Pi.single j (1 : ℤ) : Fin D → ℤ) i :=
      congrFun hij i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    omega
  rw [card_insert_of_notMem h0, card_image_of_injective _ hinj, card_fin, add_comm]

/-- Concrete witness: the standard integer simplex in `Fin D → ℤ` has full integer affine rank
`D`, proved under standard Lean axioms. -/
@[simp, grind =]
theorem intAffineRank_stdIntSimplex (D : ℕ) :
    (stdIntSimplex D).intAffineRank = D := by
  rw [intAffineRank_eq_finrank_vectorSpan_int]
  have htop : vectorSpan ℤ ((stdIntSimplex D : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin D, x i • Pi.single i (1 : ℤ) := by
      ext j
      simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) ?_
    have hi_mem : Pi.single i (1 : ℤ) ∈ stdIntSimplex D :=
      mem_stdIntSimplex_iff.mpr (Or.inr ⟨i, rfl⟩)
    have h0_mem : (0 : Fin D → ℤ) ∈ stdIntSimplex D :=
      mem_stdIntSimplex_iff.mpr (Or.inl rfl)
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℤ hi_mem h0_mem
  rw [htop, finrank_top, Module.finrank_fin_fun]

end IntAffineRank

section WeakIntPFR

/-- Weak polynomial Freiman–Ruzsa exponent pair `(C₁, C₂)` over finite-dimensional integer
lattices: for every `D : ℕ`, every nonempty finite `A ⊆ Fin D → ℤ`, and every `K : ℝ` with
`#(A + A) ≤ K * #A`, there exists `A' ⊆ A` with `#A * K ^ (-C₁ / 2) ≤ #A'` and
`A'.intAffineRank ≤ C₂ * Real.log K`. -/
def IsWeakIntPFRExponent (C₁ C₂ : ℝ) : Prop :=
  ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
    A.Nonempty → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
      ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
        (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K

/-- Definitional unfolding of `Finset.IsWeakIntPFRExponent`. -/
theorem isWeakIntPFRExponent_def (C₁ C₂ : ℝ) :
    IsWeakIntPFRExponent C₁ C₂ =
      ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
        A.Nonempty → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
          ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
            (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  rfl

/-- Characterization of `Finset.IsWeakIntPFRExponent`. -/
@[simp, grind =]
theorem isWeakIntPFRExponent_iff {C₁ C₂ : ℝ} :
    IsWeakIntPFRExponent C₁ C₂ ↔
      ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
        A.Nonempty → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
          ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
            (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  rfl

/-- Any nonempty finite subset `A` of a cancellative additive commutative monoid satisfying
`#(A + A) ≤ K * #A` forces `1 ≤ K`, proved under standard Lean axioms. -/
theorem one_le_of_nonempty_of_card_add_self_le {G : Type*} [AddCommMonoid G] [IsCancelAdd G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    1 ≤ K := by
  have hpos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcard : (#A : ℝ) ≤ (#(A + A) : ℝ) := Nat.cast_le.mpr card_le_card_add_self
  nlinarith

/-- Parameter monotonicity of `Finset.IsWeakIntPFRExponent`: increasing either `C₁` or `C₂`
weakens the exponent requirement, proved under standard Lean axioms. -/
theorem IsWeakIntPFRExponent.mono {C₁ C₂ C₁' C₂' : ℝ} (hC₁ : C₁ ≤ C₁') (hC₂ : C₂ ≤ C₂')
    (h : IsWeakIntPFRExponent C₁ C₂) :
    IsWeakIntPFRExponent C₁' C₂' := by
  intro D A K hA hK
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hK
  obtain ⟨A', hA'sub, hcard, hrank⟩ := h D A K hA hK
  refine ⟨A', hA'sub, ?_, ?_⟩
  · have hpow : K ^ (-C₁' / 2) ≤ K ^ (-C₁ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg #A)).trans hcard
  · exact hrank.trans (mul_le_mul_of_nonneg_right hC₂ (Real.log_nonneg hK1))

/-- Every subset `A' ⊆ A` produced by `Finset.IsWeakIntPFRExponent` on a nonempty `A` is itself
nonempty, proved under standard Lean axioms. -/
theorem IsWeakIntPFRExponent.exists_nonempty_subset {C₁ C₂ : ℝ} (h : IsWeakIntPFRExponent C₁ C₂)
    {D : ℕ} {A : Finset (Fin D → ℤ)} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ A' ⊆ A, A'.Nonempty ∧ (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
      (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (one_le_of_nonempty_of_card_add_self_le hA hK)
  obtain ⟨A', hsub, hcard, hrank⟩ := h D A K hA hK
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hA.card_pos) (Real.rpow_pos_of_pos hK_pos _)) hcard
  exact ⟨A', hsub, Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos), hcard, hrank⟩

/-- Any weak polynomial Freiman–Ruzsa exponent pair `(C₁, C₂)` necessarily satisfies `0 ≤ C₁`,
proved under standard Lean axioms. -/
theorem IsWeakIntPFRExponent.nonneg_left {C₁ C₂ : ℝ} (h : IsWeakIntPFRExponent C₁ C₂) :
    0 ≤ C₁ := by
  by_contra hlt
  push Not at hlt
  let A : Finset (Fin 1 → ℤ) := {0}
  have hA : A.Nonempty := singleton_nonempty 0
  have hadd : (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) := by
    have hAA : A + A = {0} := by simp [A]
    rw [hAA]
    simp [A]
  obtain ⟨A', hsub, hcard, _⟩ := h 1 A 2 hA hadd
  have hcard_le : (#A' : ℝ) ≤ 1 := by
    have : #A' ≤ #A := card_le_card hsub
    simpa [A] using this
  have hgt : 1 < (2 : ℝ) ^ (-C₁ / 2) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  have hcardA : (#A : ℝ) = 1 := by simp [A]
  rw [hcardA, one_mul] at hcard
  linarith

/-- Any weak polynomial Freiman–Ruzsa exponent pair `(C₁, C₂)` necessarily satisfies `0 ≤ C₂`,
proved under standard Lean axioms. -/
theorem IsWeakIntPFRExponent.nonneg_right {C₁ C₂ : ℝ} (h : IsWeakIntPFRExponent C₁ C₂) :
    0 ≤ C₂ := by
  by_contra hlt
  push Not at hlt
  let A : Finset (Fin 1 → ℤ) := {0}
  have hA : A.Nonempty := singleton_nonempty 0
  have hadd : (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) := by
    have hAA : A + A = {0} := by simp [A]
    rw [hAA]
    simp [A]
  obtain ⟨A', _, _, hrank⟩ := h 1 A 2 hA hadd
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : C₂ * Real.log 2 < 0 := mul_neg_of_neg_of_pos hlt hlog_pos
  have hnonneg : (0 : ℝ) ≤ (A'.intAffineRank : ℝ) := Nat.cast_nonneg _
  linarith

/-- In any torsion-free additive group, a nonempty finite subset `A` with
`#(A + A) < (3 / 2) * #A` must be a singleton (`#A = 1`), proved under standard Lean axioms via
the torsion-free Cauchy–Davenport bound `2 * #A - 1 ≤ #(A + A)`. -/
theorem card_eq_one_of_card_add_self_lt_three_halves {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    (hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ)) :
    #A = 1 := by
  have hcd : #A + #A - 1 ≤ #(A + A) := cauchy_davenport_of_isAddTorsionFree hA hA
  have hpos : 1 ≤ #A := hA.card_pos
  have hcd_real : (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A + A) : ℝ) := by
    have hnat : ((#A + #A - 1 : ℕ) : ℝ) ≤ (#(A + A) : ℝ) := Nat.cast_le.mpr hcd
    have hsub : ((#A + #A - 1 : ℕ) : ℝ) = (2 : ℝ) * (#A : ℝ) - 1 := by
      have h1 : 1 ≤ #A + #A := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      ring
    rwa [hsub] at hnat
  have hlt2 : (#A : ℝ) < 2 := by linarith
  have hlt2_nat : #A < 2 := by exact_mod_cast hlt2
  omega

/-- **Unconditional small-doubling base case (`K < 3 / 2`) for weak integer PFR**: for every
nonempty finite subset `A ⊆ Fin D → ℤ`, every doubling parameter `K < 3 / 2` with
`#(A + A) ≤ K * #A`, and all `C₁ ≥ 0`, `C₂ ≥ 0`, `A` is a singleton and `A' = A` satisfies both
the polynomial density bound `#A * K ^ (-C₁ / 2) ≤ #A'` and the logarithmic rank bound
`A'.intAffineRank ≤ C₂ * Real.log K`, proved under standard Lean axioms. -/
theorem exists_weak_pfr_subset_of_lt_three_halves {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) {K C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (hlt : K < 3 / 2) :
    ∃ A' ⊆ A, (#A : ℝ) * K ^ (-C₁ / 2) ≤ (#A' : ℝ) ∧
      (A'.intAffineRank : ℝ) ≤ C₂ * Real.log K := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hAA_lt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ) :=
    hK.trans_lt (mul_lt_mul_of_pos_right hlt hA_pos)
  have hcard1 : #A = 1 := card_eq_one_of_card_add_self_lt_three_halves hA hAA_lt
  obtain ⟨a, rfl⟩ := card_eq_one.mp hcard1
  have hK1 : 1 ≤ K := one_le_of_nonempty_of_card_add_self_le hA hK
  refine ⟨{a}, Subset.rfl, ?_, ?_⟩
  · have hpow : K ^ (-C₁ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
    simpa using hpow
  · rw [intAffineRank_singleton, Nat.cast_zero]
    exact mul_nonneg hC₂ (Real.log_nonneg hK1)

end WeakIntPFR

end Finset
