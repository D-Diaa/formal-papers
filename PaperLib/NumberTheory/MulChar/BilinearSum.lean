module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.MulChar.Orthogonality

/-!
# Bilinear Character Sums, Vinogradov's Inequality, and Roots-of-Unity Sumsets

Reusable Layer 3 theory for bilinear multiplicative character sums over rings and finite fields,
establishing Vinogradov's classical square-root cancellation bound, its canonical corollary for
sumsets inside proper subgroups of roots of unity, and the open bilinear character-sum cancellation
conjecture:

1. **Bilinear multiplicative character sums (`MulChar.bilinearSum`)**:
   over any commutative monoid `R` with addition and any commutative semiring `S`,
   `χ.bilinearSum A B = ∑ a ∈ A, ∑ b ∈ B, χ (a + b)`, with complete algebraic API
   (`bilinearSum_def`, empty/singleton evaluation, commutativity under `[AddCommMagma R]`,
   disjoint-union additivity, constant-one evaluation, complex conjugation, and the trivial
   triangle-inequality bound `‖χ.bilinearSum A B‖ ≤ |A| · |B|` under `[Finite Rˣ]`).
2. **Vinogradov's bilinear character-sum estimate over finite fields**:
   for any finite field `F` and nontrivial complex character `χ ≠ 1`, shifted inner-product
   orthogonality `∑ b : F, χ (a₁ + b) * star (χ (a₂ + b)) = if a₁ = a₂ then |F| - 1 else -1`
   (`MulChar.sum_mul_star_add_eq`) yields the exact second moment
   `∑ b : F, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 = |A| · (|F| - |A|)` (`MulChar.sum_norm_sum_add_sq_eq`),
   the refined squared Cauchy–Schwarz bound `‖χ.bilinearSum A B‖ ^ 2 ≤ |A| · |B| · (|F| - |A|)`
   (`MulChar.norm_bilinearSum_sq_le`), Vinogradov's inequality
   `‖χ.bilinearSum A B‖ ≤ √(|F| · |A| · |B|)` (`MulChar.norm_bilinearSum_le_sqrt_card_mul`), and
   its prime-field specialization `MulChar.norm_bilinearSum_zmod_le_sqrt`.
3. **Roots-of-unity sumset corollary**:
   combining subgroup annihilators (`MulChar.annihilatorFinset`) with Vinogradov's estimate shows
   that whenever `d ∣ |F| - 1` with `d < |F| - 1`, there exists a nontrivial character `χ ≠ 1`
   equal to `1` on all `d`-th roots of unity (`MulChar.exists_ne_one_apply_eq_one_of_pow_eq_one`),
   forcing `|A| · |B| ≤ |F|` whenever `A + B ⊆ {x ∈ F | x ^ d = 1}`
   (`MulChar.card_mul_card_le_card_of_add_pow_eq_one`,
   `MulChar.card_mul_card_le_of_add_pow_eq_one_zmod`).
4. **Open bilinear character-sum conjecture, unconditional `ε ≥ 1/2` range, and witnesses**:
   defines the canonical open predicate `MulChar.BilinearSumNontrivialConjecture` (standard Lean
   axioms `Prop`),
   proves unconditional strict cancellation whenever `|A| · |B| > |F|`
   (`MulChar.norm_bilinearSum_lt_card_mul_card_of_card_lt`) and for all exponents `ε ≥ 1/2`
   (`MulChar.bilinearSumNontrivial_of_half_le`), derives the conditional roots-of-unity sumset
   consequence (`MulChar.exists_card_le_rpow_of_bilinearSumNontrivialConjecture`), and exhibits
   concrete `[Nontrivial]` cancellation and hypothesis-sharpness witnesses on `ZMod 5` and
   `ZMod 11`.

## Main declarations

- `MulChar.bilinearSum`, `MulChar.bilinearSum_def`, `MulChar.bilinearSum_empty_left`,
  `MulChar.bilinearSum_empty_right`, `MulChar.bilinearSum_singleton_left`,
  `MulChar.bilinearSum_singleton_right`, `MulChar.bilinearSum_comm`,
  `MulChar.bilinearSum_union_left`, `MulChar.bilinearSum_union_right`,
  `MulChar.bilinearSum_eq_card_mul_card_of_forall_eq_one`, `MulChar.star_bilinearSum`,
  `MulChar.norm_bilinearSum_le_card_mul_card`: bilinear character sum definition, algebraic API,
  and trivial bound.
- `MulChar.sum_mul_star_add_eq`, `MulChar.sum_norm_sum_add_sq_eq`,
  `MulChar.norm_bilinearSum_sq_le`, `MulChar.norm_bilinearSum_le_sqrt_card_mul`,
  `MulChar.norm_bilinearSum_zmod_le_sqrt`: shifted orthogonality, exact second moment, and
  Vinogradov's bilinear character-sum inequality over finite fields and prime fields.
- `MulChar.exists_ne_one_apply_eq_one_of_pow_eq_one`,
  `MulChar.card_mul_card_le_card_of_add_pow_eq_one`,
  `MulChar.card_mul_card_le_of_add_pow_eq_one_zmod`: annihilator existence and Vinogradov bound
  for sumsets contained in proper subgroups of roots of unity.
- `MulChar.BilinearSumNontrivialConjecture`, `MulChar.bilinearSumNontrivialConjecture_def`,
  `MulChar.bilinearSumNontrivialConjecture_iff`,
  `MulChar.norm_bilinearSum_lt_card_mul_card_of_card_lt`,
  `MulChar.norm_bilinearSum_zmod_lt_card_mul_card_of_card_lt`,
  `MulChar.bilinearSumNontrivial_of_half_le`,
  `MulChar.exists_card_le_rpow_of_bilinearSumNontrivialConjecture`: open bilinear cancellation
  conjecture, unconditional `|A| · |B| > |F|` and `ε ≥ 1/2` theorems, and conditional sumset bound.
- `MulChar.exists_norm_bilinearSum_lt_card_mul_card_zmod_five`,
  `MulChar.exists_norm_bilinearSum_one_gt_sqrt_zmod_five`,
  `MulChar.exists_card_mul_card_gt_of_add_pow_four_eq_one_zmod_five`,
  `MulChar.exists_norm_bilinearSum_eq_card_mul_card_zmod_five`,
  `MulChar.exists_norm_bilinearSum_eq_card_mul_card_zmod_eleven`: concrete `[Nontrivial]`
  cancellation and sharpness witnesses on `ZMod 5` and `ZMod 11`.
-/

@[expose] public section

namespace MulChar

/-! ### 1. Bilinear multiplicative character sums and algebraic API -/

section BilinearSumBasic

variable {R S : Type*} [CommMonoid R] [Add R] [CommSemiring S]

/-- The bilinear multiplicative character sum $S_\chi(A, B) = \sum_{a \in A} \sum_{b \in B}
\chi(a + b)$ of a multiplicative character $\chi : R \to S$ over finite subsets $A, B \subseteq R$.
-/
def bilinearSum (χ : MulChar R S) (A B : Finset R) : S :=
  ∑ a ∈ A, ∑ b ∈ B, χ (a + b)

/-- Definitional unfolding of `MulChar.bilinearSum`. -/
theorem bilinearSum_def (χ : MulChar R S) (A B : Finset R) :
    χ.bilinearSum A B = ∑ a ∈ A, ∑ b ∈ B, χ (a + b) := rfl

/-- The bilinear character sum vanishes when the left index set is empty. -/
@[simp, grind =]
theorem bilinearSum_empty_left (χ : MulChar R S) (B : Finset R) :
    χ.bilinearSum ∅ B = 0 := by
  simp only [bilinearSum_def, Finset.sum_empty]

/-- The bilinear character sum vanishes when the right index set is empty. -/
@[simp, grind =]
theorem bilinearSum_empty_right (χ : MulChar R S) (A : Finset R) :
    χ.bilinearSum A ∅ = 0 := by
  simp only [bilinearSum_def, Finset.sum_empty, Finset.sum_const_zero]

/-- On a left singleton `{a}`, `χ.bilinearSum {a} B` reduces to `∑ b ∈ B, χ (a + b)`. -/
@[simp, grind =]
theorem bilinearSum_singleton_left (χ : MulChar R S) (a : R) (B : Finset R) :
    χ.bilinearSum {a} B = ∑ b ∈ B, χ (a + b) := by
  rw [bilinearSum_def, Finset.sum_singleton]

/-- On a right singleton `{b}`, `χ.bilinearSum A {b}` reduces to `∑ a ∈ A, χ (a + b)`. -/
@[simp, grind =]
theorem bilinearSum_singleton_right (χ : MulChar R S) (A : Finset R) (b : R) :
    χ.bilinearSum A {b} = ∑ a ∈ A, χ (a + b) := by
  rw [bilinearSum_def]
  simp only [Finset.sum_singleton]

/-- Left additivity of `MulChar.bilinearSum` over disjoint unions of finite sets. -/
theorem bilinearSum_union_left [DecidableEq R] (χ : MulChar R S) {A₁ A₂ : Finset R}
    (h : Disjoint A₁ A₂) (B : Finset R) :
    χ.bilinearSum (A₁ ∪ A₂) B = χ.bilinearSum A₁ B + χ.bilinearSum A₂ B := by
  rw [bilinearSum_def, Finset.sum_union h, bilinearSum_def, bilinearSum_def]

/-- Right additivity of `MulChar.bilinearSum` over disjoint unions of finite sets. -/
theorem bilinearSum_union_right [DecidableEq R] (χ : MulChar R S) (A : Finset R)
    {B₁ B₂ : Finset R} (h : Disjoint B₁ B₂) :
    χ.bilinearSum A (B₁ ∪ B₂) = χ.bilinearSum A B₁ + χ.bilinearSum A B₂ := by
  rw [bilinearSum_def, bilinearSum_def, bilinearSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_union h

/-- If $\chi(a + b) = 1$ for every $a \in A$ and $b \in B$, then the bilinear character sum attains
the maximal algebraic value $|A| \cdot |B|$ in `S`. -/
theorem bilinearSum_eq_card_mul_card_of_forall_eq_one {χ : MulChar R S} {A B : Finset R}
    (h : ∀ a ∈ A, ∀ b ∈ B, χ (a + b) = 1) :
    χ.bilinearSum A B = (A.card : S) * (B.card : S) := by
  rw [bilinearSum_def]
  calc ∑ a ∈ A, ∑ b ∈ B, χ (a + b)
      = ∑ a ∈ A, ∑ _b ∈ B, (1 : S) :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ h a ha b hb
    _ = (A.card : S) * (B.card : S) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

end BilinearSumBasic

section BilinearSumComm

variable {R S : Type*} [CommMonoid R] [AddCommMagma R] [CommSemiring S]

/-- Symmetry $S_\chi(A, B) = S_\chi(B, A)$ of `MulChar.bilinearSum` when addition on `R` is
commutative. -/
theorem bilinearSum_comm (χ : MulChar R S) (A B : Finset R) :
    χ.bilinearSum A B = χ.bilinearSum B A := by
  rw [bilinearSum_def, bilinearSum_def, Finset.sum_comm]
  simp_rw [add_comm]

end BilinearSumComm

private lemma norm_apply_le_one_complex {R : Type*} [CommMonoid R] [Finite Rˣ]
    (χ : MulChar R ℂ) (x : R) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [norm_apply_unit]
  · rw [map_nonunit _ hx, norm_zero]
    exact zero_le_one

section BilinearSumComplex

variable {R : Type*} [CommMonoid R] [Add R] [Finite Rˣ]

/-- Complex conjugation of a complex bilinear character sum replaces $\chi$ by $\chi^{-1}$:
$\overline{S_\chi(A, B)} = S_{\chi^{-1}}(A, B)$. -/
theorem star_bilinearSum (χ : MulChar R ℂ) (A B : Finset R) :
    star (χ.bilinearSum A B) = χ⁻¹.bilinearSum A B := by
  simp only [bilinearSum_def, star_sum, star_apply_complex]

/-- **Trivial bound for complex bilinear character sums**: over any commutative monoid `R` with
addition and finite unit group `Rˣ`, every complex multiplicative character $\chi$ satisfies
$\|S_\chi(A, B)\| \le |A|\,|B|$. -/
theorem norm_bilinearSum_le_card_mul_card (χ : MulChar R ℂ) (A B : Finset R) :
    ‖χ.bilinearSum A B‖ ≤ (A.card : ℝ) * (B.card : ℝ) := by
  rw [bilinearSum_def]
  calc ‖∑ a ∈ A, ∑ b ∈ B, χ (a + b)‖
      ≤ ∑ a ∈ A, ‖∑ b ∈ B, χ (a + b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, ‖χ (a + b)‖ :=
        Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ B, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ norm_apply_le_one_complex χ (a + b)
    _ = (A.card : ℝ) * (B.card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

end BilinearSumComplex

/-! ### 2. Vinogradov's bilinear character-sum estimate over finite fields -/

section Vinogradov

variable {F : Type*} [Field F] [Fintype F]

/-- **Shifted inner-product orthogonality for nontrivial complex characters over a finite field**:
for any nontrivial character $\chi : F \to \mathbb{C}$ and $a_1, a_2 \in F$,
$\sum_{b \in F} \chi(a_1 + b)\,\overline{\chi(a_2 + b)}$ equals $|F| - 1$ when $a_1 = a_2$ and
equals $-1$ when $a_1 \neq a_2$. -/
theorem sum_mul_star_add_eq [DecidableEq F] {χ : MulChar F ℂ} (hχ : χ ≠ 1) (a₁ a₂ : F) :
    ∑ b : F, χ (a₁ + b) * star (χ (a₂ + b)) =
      if a₁ = a₂ then (Fintype.card F - 1 : ℂ) else -1 := by
  simp_rw [star_apply_complex]
  split_ifs with h
  · subst h
    have hshift : ∑ b : F, χ (a₁ + b) * χ⁻¹ (a₁ + b) = ∑ x : F, χ x * χ⁻¹ x :=
      Fintype.sum_equiv (Equiv.addLeft a₁) _ _ fun _ ↦ rfl
    rw [hshift]
    have hmul : ∀ x : F, χ x * χ⁻¹ x = (1 : MulChar F ℂ) x := fun x ↦ by
      rw [← mul_apply, mul_inv_cancel]
    simp_rw [hmul]
    rw [sum_one_eq_card_units, Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · set d : F := a₁ - a₂ with hd_def
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    have hshift : ∑ b : F, χ (a₁ + b) * χ⁻¹ (a₂ + b) = ∑ y : F, χ (d + y) * χ⁻¹ y :=
      Fintype.sum_equiv (Equiv.addLeft a₂) _ _ fun b ↦ by
        change χ (a₁ + b) * χ⁻¹ (a₂ + b) = χ (d + (a₂ + b)) * χ⁻¹ (a₂ + b)
        rw [hd_def, ← add_assoc, sub_add_cancel]
    rw [hshift]
    have hzero : ∑ y : F, χ (d + y) * χ⁻¹ y =
        ∑ y ∈ Finset.univ.erase (0 : F), χ (d + y) * χ⁻¹ y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero, mul_zero,
        zero_add]
    rw [hzero]
    have hterm : ∀ y ∈ Finset.univ.erase (0 : F), χ (d + y) * χ⁻¹ y = χ (d * y⁻¹ + 1) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      let u : Fˣ := Units.mk0 y hy0
      have hu : (u : F) = y := Units.val_mk0 hy0
      have huinv : ((u⁻¹ : Fˣ) : F) = y⁻¹ := by simp [u]
      calc χ (d + y) * χ⁻¹ y
          = χ (d + y) * χ⁻¹ (u : F) := by rw [hu]
        _ = χ (d + y) * χ y⁻¹ := by rw [inv_apply_unit, huinv]
        _ = χ ((d + y) * y⁻¹) := (map_mul χ _ _).symm
        _ = χ (d * y⁻¹ + 1) := by rw [add_mul, mul_inv_cancel₀ hy0]
    rw [Finset.sum_congr rfl hterm]
    have hbij : ∑ y ∈ Finset.univ.erase (0 : F), χ (d * y⁻¹ + 1) =
        ∑ t ∈ Finset.univ.erase (1 : F), χ t := by
      refine Finset.sum_bij (fun y _ ↦ d * y⁻¹ + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h1
        exact mul_ne_zero hd (inv_ne_zero hy0) (add_eq_right.mp h1)
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : d * y₁⁻¹ = d * y₂⁻¹ := add_right_cancel heq
        exact inv_injective (mul_left_cancel₀ hd h1)
      · intro t ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
        have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
        refine ⟨d * (t - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hsub),
          Finset.mem_univ _⟩, ?_⟩
        rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_add_cancel]
    rw [hbij]
    have hsum0 : ∑ t : F, χ t = 0 := sum_eq_zero_of_ne_one hχ
    have hsplit : χ 1 + ∑ t ∈ Finset.univ.erase (1 : F), χ t = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ (1 : F)), hsum0]
    rw [MulChar.map_one] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit

/-- **Exact second moment of shifted character sums**: for any nontrivial complex character
$\chi : F \to \mathbb{C}$ on a finite field $F$ and any subset $A \subseteq F$,
$\sum_{b \in F} \bigl\|\sum_{a \in A} \chi(a + b)\bigr\|^2 = |A|\,(|F| - |A|)$. -/
theorem sum_norm_sum_add_sq_eq {χ : MulChar F ℂ} (hχ : χ ≠ 1) (A : Finset F) :
    ∑ b : F, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 = (A.card : ℝ) * ((Fintype.card F : ℝ) - (A.card : ℝ)) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hlhs : ∑ b : F, ((‖∑ a ∈ A, χ (a + b)‖ : ℂ) ^ 2) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b : F, χ (a₁ + b) * star (χ (a₂ + b)) := by
    have hsq : ∀ b : F, ((‖∑ a ∈ A, χ (a + b)‖ : ℂ) ^ 2) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, χ (a₁ + b) * star (χ (a₂ + b)) := fun b ↦ by
      have hconj := Complex.mul_conj (∑ a ∈ A, χ (a + b))
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at hconj
      rw [← hconj, ← RCLike.star_def, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
  rw [hlhs]
  simp_rw [sum_mul_star_add_eq hχ]
  have hinner : ∀ a₁ ∈ A,
      (∑ a₂ ∈ A, if a₁ = a₂ then (Fintype.card F - 1 : ℂ) else -1) =
        (Fintype.card F : ℂ) - (A.card : ℂ) := by
    intro a₁ ha₁
    have hite : ∀ a₂ : F,
        (if a₁ = a₂ then (Fintype.card F - 1 : ℂ) else -1) =
          (if a₁ = a₂ then (Fintype.card F : ℂ) else 0) + (-1 : ℂ) := fun a₂ ↦ by
      split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left ha₁, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- **Refined squared Vinogradov inequality**: for any nontrivial complex character
$\chi : F \to \mathbb{C}$ on a finite field $F$ and any $A, B \subseteq F$,
$\|S_\chi(A, B)\|^2 \le |A|\,|B|\,(|F| - |A|)$. -/
theorem norm_bilinearSum_sq_le {χ : MulChar F ℂ} (hχ : χ ≠ 1) (A B : Finset F) :
    ‖χ.bilinearSum A B‖ ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) * ((Fintype.card F : ℝ) - (A.card : ℝ)) := by
  have hrew : χ.bilinearSum A B = ∑ b ∈ B, ∑ a ∈ A, χ (a + b) := by
    rw [bilinearSum_def, Finset.sum_comm]
  have htri : ‖χ.bilinearSum A B‖ ≤ ∑ b ∈ B, ‖∑ a ∈ A, χ (a + b)‖ := by
    rw [hrew]
    exact norm_sum_le _ _
  have hcs : (∑ b ∈ B, ‖∑ a ∈ A, χ (a + b)‖) ^ 2 ≤
      (B.card : ℝ) * ∑ b ∈ B, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) (fun b ↦ ‖∑ a ∈ A, χ (a + b)‖)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hext : ∑ b ∈ B, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 ≤ ∑ b : F, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun b ↦ sq_nonneg _
  calc ‖χ.bilinearSum A B‖ ^ 2
      ≤ (∑ b ∈ B, ‖∑ a ∈ A, χ (a + b)‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (B.card : ℝ) * ∑ b ∈ B, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 := hcs
    _ ≤ (B.card : ℝ) * ∑ b : F, ‖∑ a ∈ A, χ (a + b)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hext (Nat.cast_nonneg _)
    _ = (B.card : ℝ) * ((A.card : ℝ) * ((Fintype.card F : ℝ) - (A.card : ℝ))) := by
        rw [sum_norm_sum_add_sq_eq hχ A]
    _ = (A.card : ℝ) * (B.card : ℝ) * ((Fintype.card F : ℝ) - (A.card : ℝ)) := by ring

/-- **Vinogradov's bilinear character-sum inequality over finite fields**: for any finite field $F$,
nontrivial complex character $\chi : F \to \mathbb{C}$, and subsets $A, B \subseteq F$,
$\|S_\chi(A, B)\| \le \sqrt{|F|\,|A|\,|B|}$. -/
theorem norm_bilinearSum_le_sqrt_card_mul {χ : MulChar F ℂ} (hχ : χ ≠ 1) (A B : Finset F) :
    ‖χ.bilinearSum A B‖ ≤ Real.sqrt ((Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖χ.bilinearSum A B‖ ^ 2
      ≤ (A.card : ℝ) * (B.card : ℝ) * ((Fintype.card F : ℝ) - (A.card : ℝ)) :=
        norm_bilinearSum_sq_le hχ A B
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (Fintype.card F : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    _ = (Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by ring

/-- **Vinogradov's bilinear character-sum inequality over prime fields $\mathbb{F}_p$**: for every
prime $p$, nontrivial complex character $\chi : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$, and subsets
$A, B \subseteq \mathbb{Z}/p\mathbb{Z}$, $\|S_\chi(A, B)\| \le \sqrt{p\,|A|\,|B|}$. -/
theorem norm_bilinearSum_zmod_le_sqrt {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) (A B : Finset (ZMod p)) :
    ‖χ.bilinearSum A B‖ ≤ Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by
  simpa only [ZMod.card] using norm_bilinearSum_le_sqrt_card_mul hχ A B

/-! ### 3. Roots-of-unity sumset corollary of Vinogradov's estimate -/

/-- For any finite field $F$ and proper divisor $d \mid |F| - 1$ ($d < |F| - 1$), there exists a
nontrivial complex multiplicative character $\chi : F \to \mathbb{C}$ taking value $1$ on every
$d$-th root of unity in $F$. -/
theorem exists_ne_one_apply_eq_one_of_pow_eq_one {d : ℕ}
    (hd_dvd : d ∣ Fintype.card F - 1) (hd_lt : d < Fintype.card F - 1) :
    ∃ χ : MulChar F ℂ, χ ≠ 1 ∧ ∀ x : F, x ^ d = 1 → χ x = 1 := by
  classical
  have hd_pos : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, zero_dvd_iff] at hd_dvd
    omega
  let H : Subgroup Fˣ := (powMonoidHom d : Fˣ →* Fˣ).ker
  let _ : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) := hasEnoughRootsOfUnity_complex _
  have hcardH : Nat.card H = d := by
    have hker : Nat.card H = (powMonoidHom d : Fˣ →* Fˣ).range.index :=
      (Subgroup.index_range (f := (powMonoidHom d : Fˣ →* Fˣ))).symm
    rw [hker, IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.gcd_comm, Nat.gcd_eq_left hd_dvd]
  have hmul : d * H.index = Fintype.card F - 1 := by
    have hlag := Subgroup.card_mul_index H
    rw [hcardH, Nat.card_eq_fintype_card, Fintype.card_units] at hlag
    exact hlag
  have hindex_gt : 1 < H.index := by
    by_contra hle
    have hle' : H.index ≤ 1 := Nat.not_lt.mp hle
    have : d * H.index ≤ d := by
      calc d * H.index ≤ d * 1 := Nat.mul_le_mul_left d hle'
        _ = d := mul_one d
    omega
  have hcard_ann : 1 < (annihilatorFinset ℂ H).card := by
    rw [card_annihilatorFinset]
    exact hindex_gt
  obtain ⟨χ, hχ_mem, hχ_ne⟩ := Finset.exists_mem_ne hcard_ann (1 : MulChar F ℂ)
  refine ⟨χ, hχ_ne, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0, zero_pow hd_pos.ne'] at hx
  let u : Fˣ := Units.mk0 x hx0
  have huH : u ∈ H := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    ext
    simp [u, hx]
  exact (mem_annihilatorFinset.mp hχ_mem) u huH

/-- **Roots-of-unity sumset corollary of Vinogradov's inequality**: over any finite field $F$, if
$d \mid |F| - 1$ with $d < |F| - 1$ and $A, B \subseteq F$ satisfy $(a + b)^d = 1$ for all
$a \in A$ and $b \in B$, then $|A|\,|B| \le |F|$. -/
theorem card_mul_card_le_card_of_add_pow_eq_one {d : ℕ}
    (hd_dvd : d ∣ Fintype.card F - 1) (hd_lt : d < Fintype.card F - 1) {A B : Finset F}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1) :
    A.card * B.card ≤ Fintype.card F := by
  by_cases h0 : A.card * B.card = 0
  · rw [h0]
    exact Nat.zero_le _
  obtain ⟨χ, hχ_ne, hχ_one⟩ := exists_ne_one_apply_eq_one_of_pow_eq_one (F := F) hd_dvd hd_lt
  have hsum : χ.bilinearSum A B = (A.card : ℂ) * (B.card : ℂ) :=
    bilinearSum_eq_card_mul_card_of_forall_eq_one fun a ha b hb ↦ hχ_one (a + b) (hAB a ha b hb)
  have hnorm : ‖χ.bilinearSum A B‖ = (A.card : ℝ) * (B.card : ℝ) := by
    rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hvin := norm_bilinearSum_le_sqrt_card_mul hχ_ne A B
  rw [hnorm] at hvin
  have hsq : ((A.card : ℝ) * (B.card : ℝ)) ^ 2 ≤
      (Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
    calc ((A.card : ℝ) * (B.card : ℝ)) ^ 2
        ≤ (Real.sqrt ((Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hvin 2
      _ = (Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ) :=
          Real.sq_sqrt (by positivity)
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have : 0 < A.card * B.card := Nat.pos_of_ne_zero h0
    exact_mod_cast this
  have hreal : (A.card : ℝ) * (B.card : ℝ) ≤ (Fintype.card F : ℝ) := by
    nlinarith
  exact_mod_cast hreal

/-- **Prime-field roots-of-unity sumset corollary**: for a prime $p$, a proper divisor
$d \mid p - 1$ ($d < p - 1$), and $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ satisfying
$(a + b)^d = 1$ for all $a \in A$ and $b \in B$, we have $|A|\,|B| \le p$. -/
theorem card_mul_card_le_of_add_pow_eq_one_zmod {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) {A B : Finset (ZMod p)}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1) :
    A.card * B.card ≤ p := by
  have hd_dvd' : d ∣ Fintype.card (ZMod p) - 1 := by rwa [ZMod.card]
  have hd_lt' : d < Fintype.card (ZMod p) - 1 := by rwa [ZMod.card]
  simpa only [ZMod.card] using card_mul_card_le_card_of_add_pow_eq_one hd_dvd' hd_lt' hAB

end Vinogradov

/-! ### 4. Open bilinear character-sum conjecture, unconditional cases, and witnesses -/

section Conjecture

/-- **Open bilinear character-sum cancellation conjecture**: for every $\varepsilon > 0$, there
exists a threshold $P \in \mathbb{N}$ such that for every prime $p \ge P$, every nontrivial
complex multiplicative character $\chi : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$, and all subsets
$A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|A| > p^\varepsilon$ and $|B| > p^\varepsilon$,
strict cancellation $\|S_\chi(A, B)\| < |A|\,|B|$ holds. -/
def BilinearSumNontrivialConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ), P ≤ p → ∀ [Fact p.Prime],
    ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 →
    ∀ (A B : Finset (ZMod p)),
      (p : ℝ) ^ ε < (A.card : ℝ) → (p : ℝ) ^ ε < (B.card : ℝ) →
      ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ)

/-- Definitional unfolding of `MulChar.BilinearSumNontrivialConjecture`. -/
theorem bilinearSumNontrivialConjecture_def :
    BilinearSumNontrivialConjecture =
      (∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ), P ≤ p → ∀ [Fact p.Prime],
        ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 →
        ∀ (A B : Finset (ZMod p)),
          (p : ℝ) ^ ε < (A.card : ℝ) → (p : ℝ) ^ ε < (B.card : ℝ) →
          ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ)) := rfl

/-- Characterization of `MulChar.BilinearSumNontrivialConjecture`. -/
@[simp, grind =]
theorem bilinearSumNontrivialConjecture_iff :
    BilinearSumNontrivialConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ), P ≤ p → ∀ [Fact p.Prime],
        ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 →
        ∀ (A B : Finset (ZMod p)),
          (p : ℝ) ^ ε < (A.card : ℝ) → (p : ℝ) ^ ε < (B.card : ℝ) →
          ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ) := Iff.rfl

/-- **Unconditional non-trivial cancellation above the square-root threshold**: over any finite
field $F$, whenever $\chi : F \to \mathbb{C}$ is nontrivial and $|F| < |A|\,|B|$, Vinogradov's
inequality yields strict cancellation $\|S_\chi(A, B)\| < |A|\,|B|$. -/
theorem norm_bilinearSum_lt_card_mul_card_of_card_lt {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {A B : Finset F}
    (hcard : Fintype.card F < A.card * B.card) :
    ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have : 0 < A.card * B.card := lt_trans Fintype.card_pos hcard
    exact_mod_cast this
  have hlt : (Fintype.card F : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hcard
  have hmul : (Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ) <
      ((A.card : ℝ) * (B.card : ℝ)) ^ 2 := by
    nlinarith
  calc ‖χ.bilinearSum A B‖
      ≤ Real.sqrt ((Fintype.card F : ℝ) * (A.card : ℝ) * (B.card : ℝ)) :=
        norm_bilinearSum_le_sqrt_card_mul hχ A B
    _ < Real.sqrt (((A.card : ℝ) * (B.card : ℝ)) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hmul
    _ = (A.card : ℝ) * (B.card : ℝ) := Real.sqrt_sq hpos.le

/-- Prime-field specialization of `MulChar.norm_bilinearSum_lt_card_mul_card_of_card_lt`: whenever
$p < |A|\,|B|$ and $\chi \neq 1$ on $\mathbb{Z}/p\mathbb{Z}$, $\|S_\chi(A, B)\| < |A|\,|B|$. -/
theorem norm_bilinearSum_zmod_lt_card_mul_card_of_card_lt {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {A B : Finset (ZMod p)}
    (hcard : p < A.card * B.card) :
    ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ) :=
  norm_bilinearSum_lt_card_mul_card_of_card_lt hχ (by rwa [ZMod.card])

/-- **Unconditional validity of the bilinear character-sum cancellation bound for
$\varepsilon \ge 1/2$**: for every prime $p$, nontrivial character $\chi$ on
$\mathbb{Z}/p\mathbb{Z}$, and sets $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ with
$|A|, |B| > p^\varepsilon$ ($\varepsilon \ge 1/2$), strict cancellation
$\|S_\chi(A, B)\| < |A|\,|B|$ holds unconditionally (with threshold $P = 0$). -/
theorem bilinearSumNontrivial_of_half_le {ε : ℝ} (hε : (1 / 2 : ℝ) ≤ ε) {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {A B : Finset (ZMod p)}
    (hA : (p : ℝ) ^ ε < (A.card : ℝ)) (hB : (p : ℝ) ^ ε < (B.card : ℝ)) :
    ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpow : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hp1 hε
  have hA' : (p : ℝ) ^ (1 / 2 : ℝ) < (A.card : ℝ) := hpow.trans_lt hA
  have hB' : (p : ℝ) ^ (1 / 2 : ℝ) < (B.card : ℝ) := hpow.trans_lt hB
  have hmul : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
    mul_lt_mul'' hA' hB' (Real.rpow_pos_of_pos hp0 _).le (Real.rpow_pos_of_pos hp0 _).le
  have hhalf : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) := by
    rw [← Real.rpow_add hp0]
    norm_num
  rw [hhalf] at hmul
  have hcard : p < A.card * B.card := by exact_mod_cast hmul
  exact norm_bilinearSum_zmod_lt_card_mul_card_of_card_lt hχ hcard

/-- **Conditional roots-of-unity sumset bound**: assuming `MulChar.BilinearSumNontrivialConjecture`,
for every $\varepsilon > 0$ and all sufficiently large primes $p$, any sets
$A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ whose sumset lies in the $d$-th roots of unity for a
proper divisor $d \mid p - 1$ ($d < p - 1$) satisfy $|A| \le p^\varepsilon$ or
$|B| \le p^\varepsilon$. -/
theorem exists_card_le_rpow_of_bilinearSumNontrivialConjecture
    (h : BilinearSumNontrivialConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ), P ≤ p → ∀ [Fact p.Prime],
      ∀ {d : ℕ}, d ∣ p - 1 → d < p - 1 →
      ∀ {A B : Finset (ZMod p)}, (∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1) →
      (A.card : ℝ) ≤ (p : ℝ) ^ ε ∨ (B.card : ℝ) ≤ (p : ℝ) ^ ε := by
  obtain ⟨P, hP⟩ := h ε hε
  refine ⟨P, fun p hp _ d hd_dvd hd_lt A B hAB ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hA, hB⟩ := hnot
  have hd_dvd' : d ∣ Fintype.card (ZMod p) - 1 := by rwa [ZMod.card]
  have hd_lt' : d < Fintype.card (ZMod p) - 1 := by rwa [ZMod.card]
  obtain ⟨χ, hχ_ne, hχ_one⟩ := exists_ne_one_apply_eq_one_of_pow_eq_one (F := ZMod p) hd_dvd' hd_lt'
  have hsum : χ.bilinearSum A B = (A.card : ℂ) * (B.card : ℂ) :=
    bilinearSum_eq_card_mul_card_of_forall_eq_one fun a ha b hb ↦ hχ_one (a + b) (hAB a ha b hb)
  have hnorm : ‖χ.bilinearSum A B‖ = (A.card : ℝ) * (B.card : ℝ) := by
    rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  exact (hP p hp χ hχ_ne A B hA hB).ne hnorm

end Conjecture

/-! ### 5. Concrete `[Nontrivial]` cancellation and sharpness witnesses -/

section Witnesses

private lemma quadraticChar_ringHomComp_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : ¬ IsSquare a) :
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
  intro h
  have hq : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ IsSquare.zero)
  have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha0
  have heval := MulChar.ext_iff.mp h hu.unit
  rw [ringHomComp_apply, one_apply_coe, hu.unit_spec, hq] at heval
  norm_num at heval

/-- **Concrete strict-cancellation witness on `ZMod 5`**: for the complex quadratic character
$\chi \neq 1$ and $A = \{0, 1, 2\}$, $B = \{1, 2\}$ ($|A|\,|B| = 6 > 5$), the bilinear character
sum evaluates explicitly to $-2$, giving $\|S_\chi(A, B)\| = 2 < 6 = |A|\,|B|$. -/
theorem exists_norm_bilinearSum_lt_card_mul_card_zmod_five :
    ∃ (χ : MulChar (ZMod 5) ℂ) (A B : Finset (ZMod 5)),
      χ ≠ 1 ∧ 5 < A.card * B.card ∧ ‖χ.bilinearSum A B‖ = 2 ∧
      ‖χ.bilinearSum A B‖ < (A.card : ℝ) * (B.card : ℝ) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let χ : MulChar (ZMod 5) ℂ := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  let A : Finset (ZMod 5) := {0, 1, 2}
  let B : Finset (ZMod 5) := {1, 2}
  have h1 : quadraticChar (ZMod 5) 1 = 1 := MulChar.map_one _
  have h2 : quadraticChar (ZMod 5) 2 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  have h3 : quadraticChar (ZMod 5) 3 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  have h4 : quadraticChar (ZMod 5) 4 = 1 :=
    (quadraticChar_one_iff_isSquare (by decide)).mpr ⟨2, by decide⟩
  have hsum : χ.bilinearSum A B = -2 := by
    rw [bilinearSum_def]
    have hA : A = insert (0 : ZMod 5) (insert (1 : ZMod 5) {(2 : ZMod 5)}) := rfl
    have hB : B = {(1 : ZMod 5), (2 : ZMod 5)} := rfl
    rw [hA, hB]
    rw [Finset.sum_insert (by decide : (0 : ZMod 5) ∉ insert (1 : ZMod 5) {(2 : ZMod 5)}),
      Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({(2 : ZMod 5)} : Finset (ZMod 5))),
      Finset.sum_singleton]
    simp_rw [Finset.sum_pair (by decide : (1 : ZMod 5) ≠ 2)]
    change (((quadraticChar (ZMod 5) (0 + 1) : ℤ) : ℂ) +
        ((quadraticChar (ZMod 5) (0 + 2) : ℤ) : ℂ)) +
      ((((quadraticChar (ZMod 5) (1 + 1) : ℤ) : ℂ) +
        ((quadraticChar (ZMod 5) (1 + 2) : ℤ) : ℂ)) +
      (((quadraticChar (ZMod 5) (2 + 1) : ℤ) : ℂ) +
        ((quadraticChar (ZMod 5) (2 + 2) : ℤ) : ℂ))) = -2
    rw [show (0 + 1 : ZMod 5) = 1 by decide, show (0 + 2 : ZMod 5) = 2 by decide,
      show (1 + 1 : ZMod 5) = 2 by decide, show (1 + 2 : ZMod 5) = 3 by decide,
      show (2 + 1 : ZMod 5) = 3 by decide, show (2 + 2 : ZMod 5) = 4 by decide,
      h1, h2, h3, h4]
    norm_num
  have hnorm : ‖χ.bilinearSum A B‖ = 2 := by
    rw [hsum, norm_neg, Complex.norm_ofNat]
  have hcardA : A.card = 3 := by decide
  have hcardB : B.card = 2 := by decide
  refine ⟨χ, A, B, quadraticChar_ringHomComp_ne_one (a := (2 : ZMod 5)) (by decide),
    by rw [hcardA, hcardB]; decide, hnorm, ?_⟩
  rw [hnorm, hcardA, hcardB]
  norm_num

/-- **Sharpness of `χ ≠ 1` on `ZMod 5`**: for the trivial character `1 : MulChar (ZMod 5) ℂ` and
$A = \{0, 1, 2\}$, $B = \{1, 2\}$ ($|A|\,|B| = 6 > 5$), every sum $a + b$ is a unit in
$\mathbb{Z}/5\mathbb{Z}$, so $\|S_1(A, B)\| = 6 = |A|\,|B| > \sqrt{5\,|A|\,|B|}$, refuting both
strict cancellation and Vinogradov's square-root bound when `χ ≠ 1` is dropped. -/
theorem exists_norm_bilinearSum_one_gt_sqrt_zmod_five :
    ∃ A B : Finset (ZMod 5),
      5 < A.card * B.card ∧
      ‖(1 : MulChar (ZMod 5) ℂ).bilinearSum A B‖ = (A.card : ℝ) * (B.card : ℝ) ∧
      Real.sqrt ((5 : ℝ) * (A.card : ℝ) * (B.card : ℝ)) <
        ‖(1 : MulChar (ZMod 5) ℂ).bilinearSum A B‖ := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A : Finset (ZMod 5) := {0, 1, 2}
  let B : Finset (ZMod 5) := {1, 2}
  have hall : ∀ a ∈ A, ∀ b ∈ B, (1 : MulChar (ZMod 5) ℂ) (a + b) = 1 := by
    intro a ha b hb
    have hne : a + b ≠ 0 := by revert a b ha hb; decide
    exact one_apply (isUnit_iff_ne_zero.mpr hne)
  have hsum : (1 : MulChar (ZMod 5) ℂ).bilinearSum A B = (A.card : ℂ) * (B.card : ℂ) :=
    bilinearSum_eq_card_mul_card_of_forall_eq_one hall
  have hnorm : ‖(1 : MulChar (ZMod 5) ℂ).bilinearSum A B‖ = (A.card : ℝ) * (B.card : ℝ) := by
    rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hcardA : A.card = 3 := by decide
  have hcardB : B.card = 2 := by decide
  refine ⟨A, B, by rw [hcardA, hcardB]; decide, hnorm, ?_⟩
  rw [hnorm, hcardA, hcardB]
  have h30 : (5 : ℝ) * (3 : ℕ) * (2 : ℕ) < ((3 : ℕ) * (2 : ℕ) : ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((5 : ℝ) * (3 : ℕ) * (2 : ℕ))
      < Real.sqrt (((3 : ℕ) * (2 : ℕ) : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h30
    _ = ((3 : ℕ) : ℝ) * (2 : ℕ) := Real.sqrt_sq (by positivity)

/-- **Sharpness of `d < p - 1` on `ZMod 5`**: at $d = 4 = 5 - 1$, $A = \{0, 1, 2\}$ and
$B = \{1, 2\}$ satisfy $(a + b)^4 = 1$ for all $a \in A$, $b \in B$, while $|A|\,|B| = 6 > 5$,
showing that the proper-divisor condition in `MulChar.card_mul_card_le_of_add_pow_eq_one_zmod`
cannot be dropped. -/
theorem exists_card_mul_card_gt_of_add_pow_four_eq_one_zmod_five :
    ∃ A B : Finset (ZMod 5),
      (∀ a ∈ A, ∀ b ∈ B, (a + b) ^ 4 = 1) ∧ 5 < A.card * B.card := by
  refine ⟨{0, 1, 2}, {1, 2}, ?_, by decide⟩
  intro a ha b hb
  revert a b ha hb
  decide

/-- **Sharpness of `|A| · |B| > p` on `ZMod 5`**: for the nontrivial complex quadratic character
$\chi \neq 1$ and $A = \{0\}$, $B = \{1, 4\}$ ($|A|\,|B| = 2 \le 5$), every sum $a + b \in \{1, 4\}$
is a quadratic residue, so $\|S_\chi(A, B)\| = 2 = |A|\,|B|$ achieves no cancellation. -/
theorem exists_norm_bilinearSum_eq_card_mul_card_zmod_five :
    ∃ (χ : MulChar (ZMod 5) ℂ) (A B : Finset (ZMod 5)),
      χ ≠ 1 ∧ A.Nonempty ∧ 1 < B.card ∧ A.card * B.card ≤ 5 ∧
      ‖χ.bilinearSum A B‖ = (A.card : ℝ) * (B.card : ℝ) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let χ : MulChar (ZMod 5) ℂ := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  let A : Finset (ZMod 5) := {0}
  let B : Finset (ZMod 5) := {1, 4}
  have hall : ∀ a ∈ A, ∀ b ∈ B, χ (a + b) = 1 := by
    intro a ha b hb
    have hmem : a + b = 1 ∨ a + b = 4 := by revert a b ha hb; decide
    have hq : quadraticChar (ZMod 5) (a + b) = 1 := by
      rcases hmem with h1 | h4
      · exact (quadraticChar_one_iff_isSquare (by rw [h1]; decide)).mpr ⟨1, by rw [h1]; decide⟩
      · exact (quadraticChar_one_iff_isSquare (by rw [h4]; decide)).mpr ⟨2, by rw [h4]; decide⟩
    change ((quadraticChar (ZMod 5) (a + b) : ℤ) : ℂ) = 1
    rw [hq, Int.cast_one]
  have hsum : χ.bilinearSum A B = (A.card : ℂ) * (B.card : ℂ) :=
    bilinearSum_eq_card_mul_card_of_forall_eq_one hall
  refine ⟨χ, A, B, quadraticChar_ringHomComp_ne_one (a := (2 : ZMod 5)) (by decide),
    by decide, by decide, by decide, ?_⟩
  rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast]

/-- **Non-singleton sharpness of `|A| · |B| > p` on `ZMod 11`**: even when both $A$ and $B$ have
cardinality strictly greater than $1$, taking $A = \{0, 1\}$, $B = \{3, 4\}$ ($|A| = |B| = 2$,
$|A|\,|B| = 4 \le 11$) gives $A + B = \{3, 4, 5\} \subseteq (\mathbb{Z}/11\mathbb{Z})^{\times 2}$,
so the nontrivial complex quadratic character $\chi \neq 1$ satisfies
$\|S_\chi(A, B)\| = 4 = |A|\,|B|$. -/
theorem exists_norm_bilinearSum_eq_card_mul_card_zmod_eleven :
    ∃ (χ : MulChar (ZMod 11) ℂ) (A B : Finset (ZMod 11)),
      χ ≠ 1 ∧ 1 < A.card ∧ 1 < B.card ∧ A.card * B.card ≤ 11 ∧
      ‖χ.bilinearSum A B‖ = (A.card : ℝ) * (B.card : ℝ) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let χ : MulChar (ZMod 11) ℂ := (quadraticChar (ZMod 11)).ringHomComp (Int.castRingHom ℂ)
  let A : Finset (ZMod 11) := {0, 1}
  let B : Finset (ZMod 11) := {3, 4}
  have hall : ∀ a ∈ A, ∀ b ∈ B, χ (a + b) = 1 := by
    intro a ha b hb
    have hmem : a + b = 3 ∨ a + b = 4 ∨ a + b = 5 := by revert a b ha hb; decide
    have hq : quadraticChar (ZMod 11) (a + b) = 1 := by
      rcases hmem with h3 | h4 | h5
      · exact (quadraticChar_one_iff_isSquare (by rw [h3]; decide)).mpr ⟨5, by rw [h3]; decide⟩
      · exact (quadraticChar_one_iff_isSquare (by rw [h4]; decide)).mpr ⟨2, by rw [h4]; decide⟩
      · exact (quadraticChar_one_iff_isSquare (by rw [h5]; decide)).mpr ⟨4, by rw [h5]; decide⟩
    change ((quadraticChar (ZMod 11) (a + b) : ℤ) : ℂ) = 1
    rw [hq, Int.cast_one]
  have hsum : χ.bilinearSum A B = (A.card : ℂ) * (B.card : ℂ) :=
    bilinearSum_eq_card_mul_card_of_forall_eq_one hall
  refine ⟨χ, A, B, quadraticChar_ringHomComp_ne_one (a := (2 : ZMod 11)) (by decide),
    by decide, by decide, by decide, ?_⟩
  rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_natCast]

end Witnesses

end MulChar
