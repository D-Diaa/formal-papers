module

public import PaperLib.AlgebraicGeometry.RiemannRoch.ToddPolynomial
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.Algebra.TrivSqZeroExt.Basic

import Mathlib.Algebra.Algebra.Rat

/-!
# Truncated Exponential Chern Characters, Split-Bundle Newton Identities, and Uniqueness

This module extends `PaperLib.AlgebraicGeometry.RiemannRoch.ToddPolynomial` and
`PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial` with foundations in Lean with
standard axioms for
the truncated exponential Chern character, degree-$2$ and degree-$3$ split-bundle Newton bridges,
normalized total Chern polynomials and degree-$3$ Segre inversion, ring- and group-homomorphism
uniqueness on line-bundle-generated Grothendieck rings, and dual-number non-vacuity and sharpness
witnesses.

## Main declarations

- `AlgebraicGeometry.truncChernChar_succ`, `AlgebraicGeometry.truncChernChar_eq_of_pow_eq_zero`,
  `AlgebraicGeometry.truncChernChar_mul_eq_of_mul_eq_zero`,
  `AlgebraicGeometry.map_truncChernChar_ringHom`,
  `AlgebraicGeometry.truncChernChar_add_of_mul_pow_eq_zero`,
  `AlgebraicGeometry.truncChernChar_mul_neg_of_pow_eq_zero`,
  `AlgebraicGeometry.truncChernChar_neg_mul_of_pow_eq_zero`,
  `AlgebraicGeometry.isUnit_truncChernChar_of_pow_eq_zero`,
  `AlgebraicGeometry.IsGradedRatChow.truncChernChar_add_of_gt_eq_bot`,
  `AlgebraicGeometry.IsGradedRatChow.truncChernChar_mul_neg_of_gt_eq_bot`,
  `AlgebraicGeometry.IsGradedRatChow.isUnit_truncChernChar_of_gt_eq_bot`,
  `AlgebraicGeometry.truncChernCharMonoidHom`,
  `AlgebraicGeometry.IsGradedRatChow.truncChernCharMonoidHom`.
- `AlgebraicGeometry.truncatedChernChar`, `AlgebraicGeometry.truncatedChernChar_lineBundle`,
  `AlgebraicGeometry.truncChernChar_three_eq_truncatedChernChar_add`,
  `AlgebraicGeometry.truncatedChernChar_whitney_add`, `AlgebraicGeometry.truncatedChernChar_dual`,
  `AlgebraicGeometry.sum_truncChernChar_two_eq_truncatedChernChar`,
  `AlgebraicGeometry.sum_truncChernChar_two_neg_eq_truncatedChernChar`,
  `AlgebraicGeometry.chernCharPow_three_eq_chernClass`,
  `AlgebraicGeometry.sum_truncChernChar_three_eq`.
- `AlgebraicGeometry.IsTotalChernPoly`, `AlgebraicGeometry.IsTotalChernPoly.mul`,
  `AlgebraicGeometry.IsTotalChernPoly.prod`, `AlgebraicGeometry.isTotalChernPoly_totalChernPoly`,
  `AlgebraicGeometry.IsTotalChernPoly.coeff_mul_one`,
  `AlgebraicGeometry.IsTotalChernPoly.coeff_mul_two`,
  `AlgebraicGeometry.IsTotalChernPoly.coeff_mul_three`, `AlgebraicGeometry.segreClass3`,
  `AlgebraicGeometry.segreClass3_inversion`, `AlgebraicGeometry.segreClass3_dual`,
  `AlgebraicGeometry.segreClass3_zero`.
- `AlgebraicGeometry.chernChar_ringHom_unique_of_subring_closure_eq_top`,
  `AlgebraicGeometry.chernChar_addMonoidHom_unique_of_addSubgroup_closure_eq_top`.
- `AlgebraicGeometry.dualNumCodim`, `AlgebraicGeometry.isGradedRatChow_dualNum`,
  `AlgebraicGeometry.dualNumLineClass`, `AlgebraicGeometry.dualNumChHom`,
  `AlgebraicGeometry.dualNumChHom_unique`, `AlgebraicGeometry.truncChernChar_one_add_ne_mul_rat`,
  `AlgebraicGeometry.truncChernChar_one_mul_neg_ne_one_rat`,
  `AlgebraicGeometry.isTotalChernPoly_one_add_X_int`,
  `AlgebraicGeometry.not_isTotalChernPoly_two_add_X_int`.
-/

@[expose] public section

namespace AlgebraicGeometry

section TruncChernCharLaws

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- Step recurrence for the truncated line-bundle Chern character:
$\mathrm{ch}_{\le d + 1}(\ell) = \mathrm{ch}_{\le d}(\ell) + \frac{1}{(d + 1)!} \ell^{d + 1}$. -/
theorem truncChernChar_succ (d : ℕ) (ℓ : A) :
    truncChernChar (d + 1) ℓ = truncChernChar d ℓ + ((d + 1).factorial : ℚ)⁻¹ • ℓ ^ (d + 1) := by
  rw [truncChernChar_def, truncChernChar_def, Finset.sum_range_succ, one_div]

/-- Stabilization of the truncated Chern character under nilpotency: if $\ell^{d + 1} = 0$, then
$\mathrm{ch}_{\le d'}(\ell) = \mathrm{ch}_{\le d}(\ell)$ for every $d' \ge d$. -/
theorem truncChernChar_eq_of_pow_eq_zero {d d' : ℕ} (hdd' : d ≤ d') {ℓ : A}
    (hℓ : ℓ ^ (d + 1) = 0) :
    truncChernChar d' ℓ = truncChernChar d ℓ := by
  induction d', hdd' using Nat.le_induction with
  | base => rfl
  | succ k hdk ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right hdk 1)
    rw [truncChernChar_succ, ih, hm, pow_add, hℓ, zero_mul, smul_zero, add_zero]

/-- Orthogonal absorption for the truncated Chern character: if $a \cdot \ell = 0$, then
$\mathrm{ch}_{\le d}(\ell) \cdot a = a$. -/
theorem truncChernChar_mul_eq_of_mul_eq_zero (d : ℕ) {ℓ a : A} (haℓ : a * ℓ = 0) :
    truncChernChar d ℓ * a = a := by
  induction d with
  | zero => rw [truncChernChar_zero, one_mul]
  | succ d ih =>
    rw [truncChernChar_succ, add_mul, ih, mul_comm (_ • _) a, mul_smul_comm, pow_succ', ← mul_assoc,
      haℓ, zero_mul, smul_zero, add_zero]

/-- Functoriality of `truncChernChar` along any ring homomorphism $\varphi : A \to+* B$ between
commutative $\mathbb{Q}$-algebras. -/
theorem map_truncChernChar_ringHom (φ : A →+* B) (d : ℕ) (ℓ : A) :
    φ (truncChernChar d ℓ) = truncChernChar d (φ ℓ) := by
  rw [truncChernChar_def, truncChernChar_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.map_rat_algebraMap, map_pow]

private lemma sum_range_triangle {M : Type*} [AddCommMonoid M] (d : ℕ) (H : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1), H i (k - i) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i), H i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (d + 1),
      Finset.sum_range_succ (fun i ↦ ∑ j ∈ Finset.range (d + 2 - i), H i j) (d + 1)]
    have h1 : d + 2 - (d + 1) = 1 := by omega
    rw [h1]
    simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < d + 1 := Finset.mem_range.mp hi
    rw [show d + 2 - i = (d + 1 - i) + 1 by omega, Finset.sum_range_succ]

private lemma one_div_factorial_mul_choose {k i : ℕ} (hi : i ≤ k) :
    (1 / (k.factorial : ℚ)) * (k.choose i : ℚ) =
      (1 / (i.factorial : ℚ)) * (1 / ((k - i).factorial : ℚ)) := by
  have hnat : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp [hk0, hi0, hki0]
  linarith

private lemma truncChernChar_term_add (k : ℕ) (x y : A) :
    (1 / (k.factorial : ℚ)) • (x + y) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        ((1 / (i.factorial : ℚ)) • x ^ i) * ((1 / ((k - i).factorial : ℚ)) • y ^ (k - i)) := by
  rw [add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcast : (k.choose i : A) = algebraMap ℚ A (k.choose i : ℚ) := by simp
  rw [hcast, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  calc
    algebraMap ℚ A (1 / (k.factorial : ℚ)) *
        (x ^ i * y ^ (k - i) * algebraMap ℚ A (k.choose i : ℚ))
      = algebraMap ℚ A ((1 / (k.factorial : ℚ)) * (k.choose i : ℚ)) * (x ^ i * y ^ (k - i)) := by
          rw [map_mul]; ring
    _ = algebraMap ℚ A (1 / (i.factorial : ℚ)) * x ^ i *
          (algebraMap ℚ A (1 / ((k - i).factorial : ℚ)) * y ^ (k - i)) := by
          rw [one_div_factorial_mul_choose hi_le, map_mul]; ring

/-- **Nilpotent exponential addition law**: if $x^i y^j = 0$ whenever $i + j > d$, then
$\mathrm{ch}_{\le d}(x + y) = \mathrm{ch}_{\le d}(x) \cdot \mathrm{ch}_{\le d}(y)$. -/
theorem truncChernChar_add_of_mul_pow_eq_zero (d : ℕ) {x y : A}
    (hxy : ∀ i j : ℕ, d < i + j → x ^ i * y ^ j = 0) :
    truncChernChar d (x + y) = truncChernChar d x * truncChernChar d y := by
  simp_rw [truncChernChar_def, truncChernChar_term_add]
  rw [sum_range_triangle d
      (fun i j ↦ ((1 / (i.factorial : ℚ)) • x ^ i) * ((1 / (j.factorial : ℚ)) • y ^ j)),
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le (d + 1) i)) fun j _ hnot ↦ ?_
  have hlt : d < i + j := by
    rw [Finset.mem_range, not_lt] at hnot
    omega
  rw [smul_mul_smul_comm, hxy i j hlt, smul_zero]

/-- **Right inverse law for `truncChernChar`**: if $x^{d + 1} = 0$, then
$\mathrm{ch}_{\le d}(x) \cdot \mathrm{ch}_{\le d}(-x) = 1$. -/
theorem truncChernChar_mul_neg_of_pow_eq_zero (d : ℕ) {x : A} (hx : x ^ (d + 1) = 0) :
    truncChernChar d x * truncChernChar d (-x) = 1 := by
  rw [← truncChernChar_add_of_mul_pow_eq_zero d, add_neg_cancel, truncChernChar_at_zero]
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  calc
    x ^ i * (-x) ^ j = (-1 : A) ^ j * x ^ (i + j) := by
      rw [neg_eq_neg_one_mul x, mul_pow, pow_add]; ring
    _ = 0 := by rw [hk, pow_add, hx, zero_mul, mul_zero]

/-- **Left inverse law for `truncChernChar`**: if $x^{d + 1} = 0$, then
$\mathrm{ch}_{\le d}(-x) \cdot \mathrm{ch}_{\le d}(x) = 1$. -/
theorem truncChernChar_neg_mul_of_pow_eq_zero (d : ℕ) {x : A} (hx : x ^ (d + 1) = 0) :
    truncChernChar d (-x) * truncChernChar d x = 1 := by
  rw [mul_comm, truncChernChar_mul_neg_of_pow_eq_zero d hx]

/-- **Unipotent invertibility of `truncChernChar`**: if $x^{d + 1} = 0$, then
$\mathrm{ch}_{\le d}(x)$ is a unit in $A$ with inverse $\mathrm{ch}_{\le d}(-x)$. -/
theorem isUnit_truncChernChar_of_pow_eq_zero (d : ℕ) {x : A} (hx : x ^ (d + 1) = 0) :
    IsUnit (truncChernChar d x) :=
  isUnit_iff_exists_inv.mpr ⟨truncChernChar d (-x), truncChernChar_mul_neg_of_pow_eq_zero d hx⟩

/-- In a $d$-dimensional graded rational Chow structure with vanishing above codimension $d$,
every product $x^i y^j$ with $x, y \in C^1$ and $i + j > d$ vanishes. -/
theorem IsGradedRatChow.mul_pow_eq_zero_of_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) (hbdd : ∀ k > d, C k = ⊥) {x y : A}
    (hx : x ∈ C 1) (hy : y ∈ C 1) {i j : ℕ} (hij : d < i + j) :
    x ^ i * y ^ j = 0 := by
  have hmem : x ^ i * y ^ j ∈ C (i + j) :=
    h.mul_mem (h.pow_mem_of_mem_one hx i) (h.pow_mem_of_mem_one hy j)
  rwa [hbdd (i + j) hij, Submodule.mem_bot] at hmem

/-- In a $d$-dimensional graded rational Chow structure with vanishing above codimension $d$,
every codimension-$1$ class $x \in C^1$ satisfies $x^{d + 1} = 0$. -/
theorem IsGradedRatChow.pow_succ_eq_zero_of_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) (hbdd : ∀ k > d, C k = ⊥) {x : A}
    (hx : x ∈ C 1) :
    x ^ (d + 1) = 0 := by
  have hmem : x ^ (d + 1) ∈ C (d + 1) := h.pow_mem_of_mem_one hx (d + 1)
  rwa [hbdd (d + 1) (Nat.lt_succ_self d), Submodule.mem_bot] at hmem

/-- **Graded Chow multiplicativity of `truncChernChar`**: in a $d$-dimensional graded rational Chow
structure with `∀ k > d, C k = ⊥`, $\mathrm{ch}_{\le d}(x + y) = \mathrm{ch}_{\le d}(x) \cdot
\mathrm{ch}_{\le d}(y)$ for all $x, y \in C^1$. -/
theorem IsGradedRatChow.truncChernChar_add_of_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) (hbdd : ∀ k > d, C k = ⊥) {x y : A}
    (hx : x ∈ C 1) (hy : y ∈ C 1) :
    truncChernChar d (x + y) = truncChernChar d x * truncChernChar d y :=
  truncChernChar_add_of_mul_pow_eq_zero d fun _ _ hij ↦
    h.mul_pow_eq_zero_of_gt_eq_bot hbdd hx hy hij

/-- **Graded Chow inverse identity for `truncChernChar`**: in a $d$-dimensional graded rational
Chow structure with `∀ k > d, C k = ⊥`, $\mathrm{ch}_{\le d}(x) \cdot \mathrm{ch}_{\le d}(-x) = 1$
for every $x \in C^1$. -/
theorem IsGradedRatChow.truncChernChar_mul_neg_of_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) (hbdd : ∀ k > d, C k = ⊥) {x : A}
    (hx : x ∈ C 1) :
    truncChernChar d x * truncChernChar d (-x) = 1 :=
  truncChernChar_mul_neg_of_pow_eq_zero d (h.pow_succ_eq_zero_of_gt_eq_bot hbdd hx)

/-- **Graded Chow invertibility of `truncChernChar`**: in a $d$-dimensional graded rational Chow
structure with `∀ k > d, C k = ⊥`, $\mathrm{ch}_{\le d}(x)$ is a unit for every $x \in C^1$. -/
theorem IsGradedRatChow.isUnit_truncChernChar_of_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) (hbdd : ∀ k > d, C k = ⊥) {x : A}
    (hx : x ∈ C 1) :
    IsUnit (truncChernChar d x) :=
  isUnit_truncChernChar_of_pow_eq_zero d (h.pow_succ_eq_zero_of_gt_eq_bot hbdd hx)

/-- Bundled multiplicative homomorphism `Multiplicative Pic →* A` sending a line-bundle class $L$
to $\mathrm{ch}_{\le d}(c_1(L))$ when products of $c_1$-classes vanish above degree $d$. -/
def truncChernCharMonoidHom {Pic : Type*} [AddMonoid Pic] (d : ℕ) (c1 : Pic →+ A)
    (hc1 : ∀ (L₁ L₂ : Pic) (i j : ℕ), d < i + j → c1 L₁ ^ i * c1 L₂ ^ j = 0) :
    Multiplicative Pic →* A where
  toFun L := truncChernChar d (c1 (Multiplicative.toAdd L))
  map_one' := by rw [toAdd_one, map_zero, truncChernChar_at_zero]
  map_mul' L₁ L₂ := by
    rw [toAdd_mul, map_add]
    exact truncChernChar_add_of_mul_pow_eq_zero d (hc1 _ _)

/-- Definitional unfolding of `truncChernCharMonoidHom` as a function. -/
theorem truncChernCharMonoidHom_def {Pic : Type*} [AddMonoid Pic] (d : ℕ) (c1 : Pic →+ A)
    (hc1 : ∀ (L₁ L₂ : Pic) (i j : ℕ), d < i + j → c1 L₁ ^ i * c1 L₂ ^ j = 0) :
    (truncChernCharMonoidHom d c1 hc1 : Multiplicative Pic → A) =
      fun L ↦ truncChernChar d (c1 (Multiplicative.toAdd L)) := rfl

/-- Evaluation of `truncChernCharMonoidHom` on a multiplicative Picard class. -/
@[simp, grind =] theorem truncChernCharMonoidHom_apply {Pic : Type*} [AddMonoid Pic] (d : ℕ)
    (c1 : Pic →+ A)
    (hc1 : ∀ (L₁ L₂ : Pic) (i j : ℕ), d < i + j → c1 L₁ ^ i * c1 L₂ ^ j = 0)
    (L : Multiplicative Pic) :
    truncChernCharMonoidHom d c1 hc1 L = truncChernChar d (c1 (Multiplicative.toAdd L)) := rfl

/-- Bundled multiplicative line-bundle Chern character homomorphism `Multiplicative Pic →* A` in
a $d$-dimensional graded rational Chow structure with vanishing above codimension $d$. -/
def IsGradedRatChow.truncChernCharMonoidHom {Pic : Type*} [AddMonoid Pic] {d : ℕ}
    {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg)
    (hbdd : ∀ k > d, C k = ⊥) (c1 : Pic →+ A) (hc1 : ∀ L : Pic, c1 L ∈ C 1) :
    Multiplicative Pic →* A :=
  AlgebraicGeometry.truncChernCharMonoidHom d c1 fun L₁ L₂ _ _ hij ↦
    h.mul_pow_eq_zero_of_gt_eq_bot hbdd (hc1 L₁) (hc1 L₂) hij

/-- Definitional unfolding of `IsGradedRatChow.truncChernCharMonoidHom`. -/
theorem IsGradedRatChow.truncChernCharMonoidHom_def {Pic : Type*} [AddMonoid Pic] {d : ℕ}
    {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg)
    (hbdd : ∀ k > d, C k = ⊥) (c1 : Pic →+ A) (hc1 : ∀ L : Pic, c1 L ∈ C 1) :
    h.truncChernCharMonoidHom hbdd c1 hc1 =
      AlgebraicGeometry.truncChernCharMonoidHom d c1 (fun L₁ L₂ _ _ hij ↦
        h.mul_pow_eq_zero_of_gt_eq_bot hbdd (hc1 L₁) (hc1 L₂) hij) := rfl

/-- Evaluation of `IsGradedRatChow.truncChernCharMonoidHom` on a multiplicative Picard class. -/
@[simp, grind =] theorem IsGradedRatChow.truncChernCharMonoidHom_apply {Pic : Type*} [AddMonoid Pic]
    {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg)
    (hbdd : ∀ k > d, C k = ⊥) (c1 : Pic →+ A) (hc1 : ∀ L : Pic, c1 L ∈ C 1)
    (L : Multiplicative Pic) :
    h.truncChernCharMonoidHom hbdd c1 hc1 L = truncChernChar d (c1 (Multiplicative.toAdd L)) := rfl

end TruncChernCharLaws

section TruncatedChernCharAndNewtonBridge

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- The degree-$2$ truncated Chern character
$\mathrm{ch}_{\le 2}(r, c_1, c_2) = r + c_1 + \frac{1}{2}(c_1^2 - 2 c_2)$ in a commutative
$\mathbb{Q}$-algebra $A$. -/
def truncatedChernChar (r c₁ c₂ : A) : A :=
  r + c₁ + (1 / 2 : ℚ) • (c₁ ^ 2 - 2 * c₂)

/-- Definitional unfolding of `truncatedChernChar`. -/
theorem truncatedChernChar_def (r c₁ c₂ : A) :
    truncatedChernChar r c₁ c₂ = r + c₁ + (1 / 2 : ℚ) • (c₁ ^ 2 - 2 * c₂) := rfl

/-- When both Chern classes $c_1, c_2$ vanish, `truncatedChernChar r 0 0` reduces to $r$. -/
@[simp, grind =] theorem truncatedChernChar_zero_classes (r : A) :
    truncatedChernChar r 0 0 = r := by
  simp [truncatedChernChar_def]

/-- Functoriality of `truncatedChernChar` under $\mathbb{Q}$-algebra homomorphisms. -/
@[simp, grind =] theorem map_truncatedChernChar (φ : A →ₐ[ℚ] B) (r c₁ c₂ : A) :
    φ (truncatedChernChar r c₁ c₂) = truncatedChernChar (φ r) (φ c₁) (φ c₂) := by
  simp [truncatedChernChar_def, map_ofNat]

/-- Functoriality of `truncatedChernChar` under arbitrary ring homomorphisms between
$\mathbb{Q}$-algebras. -/
theorem map_truncatedChernChar_ringHom (φ : A →+* B) (r c₁ c₂ : A) :
    φ (truncatedChernChar r c₁ c₂) = truncatedChernChar (φ r) (φ c₁) (φ c₂) := by
  simp [truncatedChernChar_def, Algebra.smul_def, φ.map_rat_algebraMap, map_ofNat]

/-- For a line bundle ($r = 1$, $c_2 = 0$), `truncatedChernChar 1 c₁ 0` coincides with the
degree-$2$ truncated exponential Chern character `truncChernChar 2 c₁`. -/
theorem truncatedChernChar_lineBundle (c₁ : A) :
    truncatedChernChar 1 c₁ 0 = truncChernChar 2 c₁ := by
  rw [truncatedChernChar_def, truncChernChar_two, mul_zero, sub_zero, one_div]

/-- Expansion of the degree-$3$ truncated exponential Chern character as the degree-$2$ line-bundle
Chern character plus the cubic term $\frac{1}{6} c_1^3$. -/
theorem truncChernChar_three_eq_truncatedChernChar_add (c₁ : A) :
    truncChernChar 3 c₁ = truncatedChernChar 1 c₁ 0 + (1 / 6 : ℚ) • c₁ ^ 3 := by
  rw [truncChernChar_three, truncatedChernChar_lineBundle, truncChernChar_two, one_div]

/-- **Whitney-sum additivity of `truncatedChernChar`**:
$\mathrm{ch}_{\le 2}(r_1 + r_2, c_1 + c_1', c_2 + c_1 c_1' + c_2') =
\mathrm{ch}_{\le 2}(r_1, c_1, c_2) + \mathrm{ch}_{\le 2}(r_2, c_1', c_2')$. -/
theorem truncatedChernChar_whitney_add (r₁ r₂ c₁ c₁' c₂ c₂' : A) :
    truncatedChernChar (r₁ + r₂) (c₁ + c₁') (c₂ + c₁ * c₁' + c₂') =
      truncatedChernChar r₁ c₁ c₂ + truncatedChernChar r₂ c₁' c₂' := by
  simp only [truncatedChernChar_def, Algebra.smul_def]
  ring

/-- **Dual-bundle transformation of `truncatedChernChar`**: negating $c_1$ negates the linear term
while preserving the rank and degree-$2$ terms. -/
theorem truncatedChernChar_dual (r c₁ c₂ : A) :
    truncatedChernChar r (-c₁) c₂ = r - c₁ + (1 / 2 : ℚ) • (c₁ ^ 2 - 2 * c₂) := by
  simp only [truncatedChernChar_def, neg_sq]
  ring

/-- **Degree-$2$ split-bundle Chern character bridge**: summing $\mathrm{ch}_{\le 2}(\alpha_i)$
over a finite family of Chern roots $\alpha : \iota \to A$ equals
$\mathrm{ch}_{\le 2}(\lvert \iota \rvert, c_1(\alpha), c_2(\alpha))$. -/
theorem sum_truncChernChar_two_eq_truncatedChernChar {ι : Type*} [Fintype ι] (α : ι → A) :
    ∑ i : ι, truncChernChar 2 (α i) =
      truncatedChernChar (Fintype.card ι : A)
        (AlgebraicTopology.chernClass α 1) (AlgebraicTopology.chernClass α 2) := by
  have hsq : AlgebraicTopology.chernCharPow α 2 =
      AlgebraicTopology.chernClass α 1 ^ 2 - 2 * AlgebraicTopology.chernClass α 2 := by
    have h := AlgebraicTopology.firstChernClass_sq_eq_chernCharPow_two_add_two_mul_chernClass_two α
    rw [AlgebraicTopology.chernClass_one]
    exact eq_sub_of_add_eq h.symm
  simp_rw [truncChernChar_two, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.smul_sum]
  rw [← AlgebraicTopology.chernClass_one_eq_sum α, ← AlgebraicTopology.chernCharPow_def α 2,
    hsq, truncatedChernChar_def, one_div]

/-- **Dual degree-$2$ split-bundle Chern character bridge**: summing
$\mathrm{ch}_{\le 2}(-\alpha_i)$ evaluates `truncatedChernChar` at
$(\lvert \iota \rvert, -c_1(\alpha), c_2(\alpha))$. -/
theorem sum_truncChernChar_two_neg_eq_truncatedChernChar {ι : Type*} [Fintype ι] (α : ι → A) :
    ∑ i : ι, truncChernChar 2 (-α i) =
      truncatedChernChar (Fintype.card ι : A)
        (-AlgebraicTopology.chernClass α 1) (AlgebraicTopology.chernClass α 2) := by
  have h := sum_truncChernChar_two_eq_truncatedChernChar (-α)
  rw [AlgebraicTopology.chernClass_neg, AlgebraicTopology.chernClass_neg] at h
  simpa [Pi.neg_apply] using h

/-- **Cubic Girard–Newton identity for formal Chern roots**: over any commutative ring $R$,
$\sum_{i \in \iota} \alpha_i^3 = c_1(\alpha)^3 - 3 c_1(\alpha) c_2(\alpha) + 3 c_3(\alpha)$. -/
theorem chernCharPow_three_eq_chernClass {ι R : Type*} [Fintype ι] [CommRing R] (α : ι → R) :
    AlgebraicTopology.chernCharPow α 3 =
      AlgebraicTopology.chernClass α 1 ^ 3 -
        3 * AlgebraicTopology.chernClass α 1 * AlgebraicTopology.chernClass α 2 +
        3 * AlgebraicTopology.chernClass α 3 := by
  have h2 := AlgebraicTopology.firstChernClass_sq_eq_chernCharPow_two_add_two_mul_chernClass_two α
  have h3 := AlgebraicTopology.sum_chernClass_mul_chernCharPow_eq α 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
  simp only [Nat.reduceSub, Nat.sub_self, pow_zero, pow_one, even_two, Even.neg_one_pow,
    AlgebraicTopology.chernClass_zero, AlgebraicTopology.chernClass_one,
    AlgebraicTopology.chernCharPow_one, one_mul, neg_mul, Nat.cast_ofNat] at h3
  rw [AlgebraicTopology.chernClass_one]
  linear_combination h3 - AlgebraicTopology.firstChernClass α * h2

/-- **Degree-$3$ split-bundle Chern character bridge**: summing $\mathrm{ch}_{\le 3}(\alpha_i)$
over a finite family of Chern roots $\alpha : \iota \to A$ equals
$\mathrm{ch}_{\le 2}(\lvert \iota \rvert, c_1(\alpha), c_2(\alpha)) +
\frac{1}{6}(c_1(\alpha)^3 - 3 c_1(\alpha) c_2(\alpha) + 3 c_3(\alpha))$. -/
theorem sum_truncChernChar_three_eq {ι : Type*} [Fintype ι] (α : ι → A) :
    ∑ i : ι, truncChernChar 3 (α i) =
      truncatedChernChar (Fintype.card ι : A)
        (AlgebraicTopology.chernClass α 1) (AlgebraicTopology.chernClass α 2) +
        (1 / 6 : ℚ) • (AlgebraicTopology.chernClass α 1 ^ 3 -
          3 * AlgebraicTopology.chernClass α 1 * AlgebraicTopology.chernClass α 2 +
          3 * AlgebraicTopology.chernClass α 3) := by
  have hterm (i : ι) : truncChernChar 3 (α i) = truncChernChar 2 (α i) + (1 / 6 : ℚ) • α i ^ 3 := by
    rw [truncChernChar_three_eq_truncatedChernChar_add, truncatedChernChar_lineBundle]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_truncChernChar_two_eq_truncatedChernChar,
    ← AlgebraicTopology.chernCharPow_def α 3, chernCharPow_three_eq_chernClass]

end TruncatedChernCharAndNewtonBridge

section TotalChernPolyAndSegreInversion

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- A polynomial $p \in R[X]$ is a normalized total Chern polynomial if its constant coefficient
equals $1$. -/
def IsTotalChernPoly (p : Polynomial R) : Prop :=
  p.coeff 0 = 1

/-- Definitional unfolding of `IsTotalChernPoly`. -/
theorem isTotalChernPoly_def (p : Polynomial R) :
    IsTotalChernPoly p = (p.coeff 0 = 1) := rfl

/-- Characterization of `IsTotalChernPoly` by constant coefficient $1$. -/
@[simp, grind =] theorem isTotalChernPoly_iff {p : Polynomial R} :
    IsTotalChernPoly p ↔ p.coeff 0 = 1 := Iff.rfl

/-- Constant coefficient extraction from `IsTotalChernPoly`. -/
theorem IsTotalChernPoly.coeff_zero {p : Polynomial R} (hp : IsTotalChernPoly p) :
    p.coeff 0 = 1 := hp

/-- The constant polynomial $1 \in R[X]$ is a normalized total Chern polynomial. -/
theorem isTotalChernPoly_one : IsTotalChernPoly (1 : Polynomial R) := by simp

/-- Every line-bundle factor $1 + \mathrm{C}(\alpha) X \in R[X]$ is a normalized total Chern
polynomial. -/
theorem isTotalChernPoly_one_add_C_mul_X (α : R) :
    IsTotalChernPoly (1 + Polynomial.C α * Polynomial.X) := by simp

/-- Any semiring homomorphism $f : R \to+* S$ preserves normalized total Chern polynomials. -/
theorem IsTotalChernPoly.map (f : R →+* S) {p : Polynomial R} (hp : IsTotalChernPoly p) :
    IsTotalChernPoly (p.map f) := by
  rw [isTotalChernPoly_iff, Polynomial.coeff_map, hp.coeff_zero, map_one]

/-- Any semiring equivalence $e : R \simeq+* S$ preserves and reflects normalized total Chern
polynomials. -/
theorem isTotalChernPoly_map_equiv_iff (e : R ≃+* S) {p : Polynomial R} :
    IsTotalChernPoly (p.map (e : R →+* S)) ↔ IsTotalChernPoly p := by
  simp [Polynomial.coeff_map]

/-- **Whitney-sum closure**: the product of two normalized total Chern polynomials is a normalized
total Chern polynomial. -/
theorem IsTotalChernPoly.mul {p q : Polynomial R} (hp : IsTotalChernPoly p)
    (hq : IsTotalChernPoly q) : IsTotalChernPoly (p * q) := by
  rw [isTotalChernPoly_iff, Polynomial.mul_coeff_zero, hp.coeff_zero, hq.coeff_zero, mul_one]

/-- **Whitney-sum degree-$1$ coefficient formula**: for normalized total Chern polynomials $p, q$,
$(p \cdot q).\mathrm{coeff}\,1 = p.\mathrm{coeff}\,1 + q.\mathrm{coeff}\,1$. -/
theorem IsTotalChernPoly.coeff_mul_one {p q : Polynomial R} (hp : IsTotalChernPoly p)
    (hq : IsTotalChernPoly q) :
    (p * q).coeff 1 = p.coeff 1 + q.coeff 1 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, hp.coeff_zero, hq.coeff_zero, one_mul, mul_one, add_comm]

/-- **Whitney-sum degree-$2$ coefficient formula**: for normalized total Chern polynomials $p, q$,
$(p \cdot q).\mathrm{coeff}\,2 =
p.\mathrm{coeff}\,2 + p.\mathrm{coeff}\,1 \cdot q.\mathrm{coeff}\,1 + q.\mathrm{coeff}\,2$. -/
theorem IsTotalChernPoly.coeff_mul_two {p q : Polynomial R} (hp : IsTotalChernPoly p)
    (hq : IsTotalChernPoly q) :
    (p * q).coeff 2 = p.coeff 2 + p.coeff 1 * q.coeff 1 + q.coeff 2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  rw [hp.coeff_zero, hq.coeff_zero, one_mul, mul_one]
  abel

/-- **Whitney-sum degree-$3$ coefficient formula**: for normalized total Chern polynomials $p, q$,
$(p \cdot q).\mathrm{coeff}\,3 =
p.\mathrm{coeff}\,3 + p.\mathrm{coeff}\,2 \cdot q.\mathrm{coeff}\,1 +
p.\mathrm{coeff}\,1 \cdot q.\mathrm{coeff}\,2 + q.\mathrm{coeff}\,3$. -/
theorem IsTotalChernPoly.coeff_mul_three {p q : Polynomial R} (hp : IsTotalChernPoly p)
    (hq : IsTotalChernPoly q) :
    (p * q).coeff 3 =
      p.coeff 3 + p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2 + q.coeff 3 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  rw [hp.coeff_zero, hq.coeff_zero, one_mul, mul_one]
  abel

end Semiring

/-- Any finite product of normalized total Chern polynomials over a commutative semiring is a
normalized total Chern polynomial. -/
theorem IsTotalChernPoly.prod {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (hf : ∀ i ∈ s, IsTotalChernPoly (f i)) :
    IsTotalChernPoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every split total Chern polynomial `AlgebraicTopology.totalChernPoly α` is a normalized total
Chern polynomial. -/
theorem isTotalChernPoly_totalChernPoly {ι R : Type*} [Fintype ι] [CommSemiring R] (α : ι → R) :
    IsTotalChernPoly (AlgebraicTopology.totalChernPoly α) := by
  rw [isTotalChernPoly_iff, ← AlgebraicTopology.chernClass_def, AlgebraicTopology.chernClass_zero]

section SegreClass3

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The third universal Segre polynomial $s_3(c_1, c_2, c_3) = -c_1^3 + 2 c_1 c_2 - c_3$ solving
the degree-$3$ Chern–Segre inversion relation $c_3 + c_2 s_1 + c_1 s_2 + s_3 = 0$. -/
def segreClass3 (c₁ c₂ c₃ : R) : R :=
  -c₁ ^ 3 + 2 * c₁ * c₂ - c₃

/-- Definitional unfolding of `segreClass3`. -/
theorem segreClass3_def (c₁ c₂ c₃ : R) :
    segreClass3 c₁ c₂ c₃ = -c₁ ^ 3 + 2 * c₁ * c₂ - c₃ := rfl

/-- **Degree-$3$ Chern–Segre inversion identity**:
$c_3 + c_2 (-c_1) + c_1 (c_1^2 - c_2) + s_3(c_1, c_2, c_3) = 0$. -/
theorem segreClass3_inversion (c₁ c₂ c₃ : R) :
    c₃ + c₂ * (-c₁) + c₁ * (c₁ ^ 2 - c₂) + segreClass3 c₁ c₂ c₃ = 0 := by
  rw [segreClass3_def]; ring

/-- **Dual-bundle sign law for `segreClass3`**:
$s_3(-c_1, c_2, -c_3) = -s_3(c_1, c_2, c_3)$. -/
theorem segreClass3_dual (c₁ c₂ c₃ : R) :
    segreClass3 (-c₁) c₂ (-c₃) = -segreClass3 c₁ c₂ c₃ := by
  rw [segreClass3_def, segreClass3_def]; ring

/-- Vanishing of `segreClass3` on zero Chern classes. -/
@[simp, grind =] theorem segreClass3_zero : segreClass3 (0 : R) 0 0 = 0 := by
  simp [segreClass3_def]

/-- Functoriality of `segreClass3` under ring homomorphisms. -/
@[simp, grind =] theorem map_segreClass3 (f : R →+* S) (c₁ c₂ c₃ : R) :
    f (segreClass3 c₁ c₂ c₃) = segreClass3 (f c₁) (f c₂) (f c₃) := by
  simp [segreClass3_def, map_ofNat]

end SegreClass3

end TotalChernPolyAndSegreInversion

section Uniqueness

/-- **Ring-homomorphism uniqueness on line-bundle-generated Grothendieck rings**: if the subring of
$K_0$ generated by the range of `lineClass : Pic → K0` is $\top$, then any two ring homomorphisms
$f, g : K_0 \to+* A$ agreeing on every line-bundle class are equal. -/
theorem chernChar_ringHom_unique_of_subring_closure_eq_top {K0 A Pic : Type*} [Ring K0] [Ring A]
    (lineClass : Pic → K0) (hgen : Subring.closure (Set.range lineClass) = ⊤) {f g : K0 →+* A}
    (hfg : ∀ L : Pic, f (lineClass L) = g (lineClass L)) :
    f = g := by
  ext x
  have hx : x ∈ Subring.closure (Set.range lineClass) := hgen.symm ▸ Subring.mem_top x
  refine Subring.closure_induction ?_ (by rw [map_zero, map_zero]) (by rw [map_one, map_one])
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun a _ ha ↦ by rw [map_neg, map_neg, ha])
    (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb]) hx
  rintro _ ⟨L, rfl⟩
  exact hfg L

/-- **Additive-homomorphism uniqueness on line-bundle-generated Grothendieck groups**: if the
additive subgroup of $K_0$ generated by the range of `lineClass : Pic → K0` is $\top$, then any two
additive group homomorphisms $f, g : K_0 \to+ A$ agreeing on every line-bundle class are equal. -/
theorem chernChar_addMonoidHom_unique_of_addSubgroup_closure_eq_top {K0 A Pic : Type*}
    [AddGroup K0] [AddGroup A] (lineClass : Pic → K0)
    (hgen : AddSubgroup.closure (Set.range lineClass) = ⊤) {f g : K0 →+ A}
    (hfg : ∀ L : Pic, f (lineClass L) = g (lineClass L)) :
    f = g := by
  ext x
  have hx : x ∈ AddSubgroup.closure (Set.range lineClass) := hgen.symm ▸ AddSubgroup.mem_top x
  refine AddSubgroup.closure_induction ?_ (by rw [map_zero, map_zero])
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun a _ ha ↦ by rw [map_neg, map_neg, ha]) hx
  rintro _ ⟨L, rfl⟩
  exact hfg L

/-- Uniqueness specialization for Chern character ring homomorphisms matching
`truncChernChar d ∘ c1` on a generating family of line-bundle classes. -/
theorem chernChar_ringHom_unique_of_eq_truncChernChar {K0 A Pic : Type*} [Ring K0] [CommRing A]
    [Algebra ℚ A] (d : ℕ) (lineClass : Pic → K0) (c1 : Pic → A)
    (hgen : Subring.closure (Set.range lineClass) = ⊤) {f g : K0 →+* A}
    (hf : ∀ L : Pic, f (lineClass L) = truncChernChar d (c1 L))
    (hg : ∀ L : Pic, g (lineClass L) = truncChernChar d (c1 L)) :
    f = g :=
  chernChar_ringHom_unique_of_subring_closure_eq_top lineClass hgen fun L ↦
    (hf L).trans (hg L).symm

end Uniqueness

section WitnessesAndSharpness

/-- Codimension submodules on the dual-number rational Chow model
$\mathbb{Q}[\varepsilon]/(\varepsilon^2)$: $C^0 = \mathbb{Q} \cdot 1$,
$C^1 = \mathbb{Q} \cdot \varepsilon$, and $C^k = \bot$ for $k \ge 2$. -/
def dualNumCodim : ℕ → Submodule ℚ (TrivSqZeroExt ℚ ℚ)
  | 0 => Submodule.span ℚ {(1 : TrivSqZeroExt ℚ ℚ)}
  | 1 => Submodule.span ℚ {(TrivSqZeroExt.inr 1 : TrivSqZeroExt ℚ ℚ)}
  | _ + 2 => ⊥

/-- Codimension-$0$ submodule of `dualNumCodim`. -/
@[simp, grind =] theorem dualNumCodim_zero :
    dualNumCodim 0 = Submodule.span ℚ {(1 : TrivSqZeroExt ℚ ℚ)} := rfl

/-- Codimension-$1$ submodule of `dualNumCodim`. -/
@[simp, grind =] theorem dualNumCodim_one :
    dualNumCodim 1 = Submodule.span ℚ {(TrivSqZeroExt.inr 1 : TrivSqZeroExt ℚ ℚ)} := rfl

/-- Vanishing of `dualNumCodim` in every codimension $k > 1$. -/
theorem dualNumCodim_eq_bot_of_one_lt {k : ℕ} (hk : 1 < k) : dualNumCodim k = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m]
  rfl

/-- Every pure dual element $q\varepsilon \in \mathbb{Q}[\varepsilon]/(\varepsilon^2)$ belongs to
`dualNumCodim 1`. -/
theorem inr_mem_dualNumCodim_one (q : ℚ) :
    (TrivSqZeroExt.inr q : TrivSqZeroExt ℚ ℚ) ∈ dualNumCodim 1 := by
  rw [dualNumCodim_one, Submodule.mem_span_singleton]
  exact ⟨q, by ext <;> simp⟩

/-- The dual-number algebra $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$ equipped with `dualNumCodim`
and `TrivSqZeroExt.sndHom ℚ ℚ` is a $1$-dimensional graded rational Chow structure with vanishing
above codimension $1$. -/
theorem isGradedRatChow_dualNum :
    IsGradedRatChow 1 dualNumCodim (TrivSqZeroExt.sndHom ℚ ℚ) := by
  refine ⟨Submodule.mem_span_singleton_self _, fun {p q x y} hx hy ↦ ?_, fun {k x} hk hx ↦ ?_⟩
  · match p, q with
    | 0, 0 =>
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by rw [smul_mul_smul_comm, mul_one]⟩
    | 0, 1 =>
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by rw [smul_mul_smul_comm, one_mul]⟩
    | 1, 0 =>
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by rw [smul_mul_smul_comm, mul_one]⟩
    | 1, 1 =>
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      rw [dualNumCodim_eq_bot_of_one_lt (by decide), Submodule.mem_bot, smul_mul_smul_comm,
        TrivSqZeroExt.inr_mul_inr, smul_zero]
    | p + 2, _ =>
      rw [dualNumCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hx
      rw [hx, zero_mul]; exact zero_mem _
    | _, q + 2 =>
      rw [dualNumCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hy
      rw [hy, mul_zero]; exact zero_mem _
  · match k with
    | 0 =>
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      simp
    | 1 => exact absurd rfl hk
    | k + 2 =>
      rw [dualNumCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hx
      rw [hx, map_zero]

/-- Concrete dual-number witness for `truncChernChar_add_of_mul_pow_eq_zero`: in
$\mathbb{Q}[\varepsilon]/(\varepsilon^2)$, $\mathrm{ch}_{\le 1}((q_1 + q_2)\varepsilon) =
\mathrm{ch}_{\le 1}(q_1\varepsilon) \cdot \mathrm{ch}_{\le 1}(q_2\varepsilon)$. -/
theorem truncChernChar_one_add_dualNum (q₁ q₂ : ℚ) :
    truncChernChar 1 ((TrivSqZeroExt.inr q₁ : TrivSqZeroExt ℚ ℚ) + TrivSqZeroExt.inr q₂) =
      truncChernChar 1 (TrivSqZeroExt.inr q₁ : TrivSqZeroExt ℚ ℚ) *
        truncChernChar 1 (TrivSqZeroExt.inr q₂ : TrivSqZeroExt ℚ ℚ) :=
  isGradedRatChow_dualNum.truncChernChar_add_of_gt_eq_bot
    (fun _ hk ↦ dualNumCodim_eq_bot_of_one_lt hk)
    (inr_mem_dualNumCodim_one q₁) (inr_mem_dualNumCodim_one q₂)

/-- Concrete dual-number witness for `truncChernChar_mul_neg_of_pow_eq_zero`: in
$\mathbb{Q}[\varepsilon]/(\varepsilon^2)$, $\mathrm{ch}_{\le 1}(q\varepsilon) \cdot
\mathrm{ch}_{\le 1}(-q\varepsilon) = 1$. -/
theorem truncChernChar_one_mul_neg_dualNum (q : ℚ) :
    truncChernChar 1 (TrivSqZeroExt.inr q : TrivSqZeroExt ℚ ℚ) *
      truncChernChar 1 (-(TrivSqZeroExt.inr q : TrivSqZeroExt ℚ ℚ)) = 1 :=
  isGradedRatChow_dualNum.truncChernChar_mul_neg_of_gt_eq_bot
    (fun _ hk ↦ dualNumCodim_eq_bot_of_one_lt hk) (inr_mem_dualNumCodim_one q)

/-- Canonical scalar-extension Chern character ring homomorphism
$\mathbb{Z}[\varepsilon]/(\varepsilon^2) \to+* \mathbb{Q}[\varepsilon]/(\varepsilon^2)$ modelling
the Chern character of a smooth curve. -/
def dualNumChHom : TrivSqZeroExt ℤ ℤ →+* TrivSqZeroExt ℚ ℚ where
  toFun x := TrivSqZeroExt.inl (x.fst : ℚ) + TrivSqZeroExt.inr (x.snd : ℚ)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Definitional unfolding of `dualNumChHom` as a function. -/
theorem dualNumChHom_def :
    (dualNumChHom : TrivSqZeroExt ℤ ℤ → TrivSqZeroExt ℚ ℚ) =
      fun x ↦ TrivSqZeroExt.inl (x.fst : ℚ) + TrivSqZeroExt.inr (x.snd : ℚ) := rfl

/-- Evaluation of `dualNumChHom` on an element of $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$. -/
@[simp, grind =] theorem dualNumChHom_apply (x : TrivSqZeroExt ℤ ℤ) :
    dualNumChHom x = TrivSqZeroExt.inl (x.fst : ℚ) + TrivSqZeroExt.inr (x.snd : ℚ) := rfl

/-- Line-bundle class $d \mapsto 1 + d\varepsilon$ in the curve Grothendieck ring model
$\mathbb{Z}[\varepsilon]/(\varepsilon^2)$. -/
def dualNumLineClass (d : ℤ) : TrivSqZeroExt ℤ ℤ :=
  TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr d

/-- Definitional unfolding of `dualNumLineClass`. -/
theorem dualNumLineClass_def (d : ℤ) :
    dualNumLineClass d = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr d := rfl

/-- Evaluation of `dualNumLineClass` at $d = 0$. -/
@[simp, grind =] theorem dualNumLineClass_zero :
    dualNumLineClass 0 = (1 : TrivSqZeroExt ℤ ℤ) := by ext <;> simp [dualNumLineClass_def]

/-- The line-bundle classes `dualNumLineClass` generate $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$
as an additive subgroup. -/
theorem addSubgroup_closure_range_dualNumLineClass :
    AddSubgroup.closure (Set.range dualNumLineClass) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have h0 : (1 : TrivSqZeroExt ℤ ℤ) ∈ AddSubgroup.closure (Set.range dualNumLineClass) := by
    simpa [dualNumLineClass_zero] using
      (AddSubgroup.subset_closure ⟨0, rfl⟩ :
        dualNumLineClass 0 ∈ AddSubgroup.closure (Set.range dualNumLineClass))
  have h1 : dualNumLineClass 1 ∈ AddSubgroup.closure (Set.range dualNumLineClass) :=
    AddSubgroup.subset_closure ⟨1, rfl⟩
  have heps : (TrivSqZeroExt.inr 1 : TrivSqZeroExt ℤ ℤ) ∈
      AddSubgroup.closure (Set.range dualNumLineClass) := by
    have heq : (TrivSqZeroExt.inr 1 : TrivSqZeroExt ℤ ℤ) = dualNumLineClass 1 - 1 := by
      ext <;> simp [dualNumLineClass_def]
    rw [heq]; exact AddSubgroup.sub_mem _ h1 h0
  have hx : x = x.fst • (1 : TrivSqZeroExt ℤ ℤ) +
      x.snd • (TrivSqZeroExt.inr 1 : TrivSqZeroExt ℤ ℤ) := by ext <;> simp
  rw [hx]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h0 x.fst)
    (AddSubgroup.zsmul_mem _ heps x.snd)

/-- The line-bundle classes `dualNumLineClass` generate $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$
as a subring. -/
theorem subring_closure_range_dualNumLineClass :
    Subring.closure (Set.range dualNumLineClass) = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x ∈ AddSubgroup.closure (Set.range dualNumLineClass) :=
    addSubgroup_closure_range_dualNumLineClass.symm ▸ AddSubgroup.mem_top x
  exact AddSubgroup.closure_induction (fun _ hy ↦ Subring.subset_closure hy)
    (Subring.zero_mem _) (fun _ _ _ _ ha hb ↦ Subring.add_mem _ ha hb)
    (fun _ _ ha ↦ Subring.neg_mem _ ha) hx

/-- Concrete non-vacuity witness for `chernChar_ringHom_unique_of_subring_closure_eq_top`:
`dualNumChHom` is the unique ring homomorphism
$\mathbb{Z}[\varepsilon]/(\varepsilon^2) \to+* \mathbb{Q}[\varepsilon]/(\varepsilon^2)$ mapping
every `dualNumLineClass d` to $\mathrm{ch}_{\le 1}(d\varepsilon)$. -/
theorem dualNumChHom_unique (φ : TrivSqZeroExt ℤ ℤ →+* TrivSqZeroExt ℚ ℚ)
    (hφ : ∀ d : ℤ, φ (dualNumLineClass d) =
      truncChernChar 1 (TrivSqZeroExt.inr (d : ℚ) : TrivSqZeroExt ℚ ℚ)) :
    φ = dualNumChHom :=
  chernChar_ringHom_unique_of_eq_truncChernChar 1 dualNumLineClass
    (fun d : ℤ ↦ (TrivSqZeroExt.inr (d : ℚ) : TrivSqZeroExt ℚ ℚ))
    subring_closure_range_dualNumLineClass hφ
    fun d ↦ by rw [dualNumChHom_apply, dualNumLineClass_def, truncChernChar_one]; ext <;> simp

/-- **Sharpness counterexample for the nilpotency hypothesis in
`truncChernChar_add_of_mul_pow_eq_zero`**: over $\mathbb{Q}$,
$\mathrm{ch}_{\le 1}(1 + 1) = 3 \ne 4 = \mathrm{ch}_{\le 1}(1) \cdot \mathrm{ch}_{\le 1}(1)$. -/
theorem truncChernChar_one_add_ne_mul_rat :
    truncChernChar 1 (1 + 1 : ℚ) ≠ truncChernChar 1 (1 : ℚ) * truncChernChar 1 (1 : ℚ) := by
  simp only [truncChernChar_one]; norm_num

/-- **Sharpness counterexample for the nilpotency hypothesis in
`truncChernChar_mul_neg_of_pow_eq_zero`**: over $\mathbb{Q}$,
$\mathrm{ch}_{\le 1}(1) \cdot \mathrm{ch}_{\le 1}(-1) = 0 \ne 1$. -/
theorem truncChernChar_one_mul_neg_ne_one_rat :
    truncChernChar 1 (1 : ℚ) * truncChernChar 1 (-1 : ℚ) ≠ 1 := by
  simp only [truncChernChar_one]; norm_num

/-- Positive concrete witness for `IsTotalChernPoly`: $1 + X \in \mathbb{Z}[X]$ is a normalized
total Chern polynomial. -/
theorem isTotalChernPoly_one_add_X_int : IsTotalChernPoly (1 + Polynomial.X : Polynomial ℤ) := by
  simp

/-- Negative concrete witness for `IsTotalChernPoly`: $2 + X \in \mathbb{Z}[X]$ has constant
coefficient $2 \ne 1$ and is not a normalized total Chern polynomial. -/
theorem not_isTotalChernPoly_two_add_X_int :
    ¬ IsTotalChernPoly (Polynomial.C 2 + Polynomial.X : Polynomial ℤ) := by simp

/-- Non-vacuity witness for `IsTotalChernPoly` over $\mathbb{Z}[X]$. -/
theorem exists_isTotalChernPoly_int : ∃ p : Polynomial ℤ, IsTotalChernPoly p :=
  ⟨1 + Polynomial.X, isTotalChernPoly_one_add_X_int⟩

/-- Non-tautology witness for `IsTotalChernPoly` over $\mathbb{Z}[X]$. -/
theorem exists_not_isTotalChernPoly_int : ∃ p : Polynomial ℤ, ¬ IsTotalChernPoly p :=
  ⟨Polynomial.C 2 + Polynomial.X, not_isTotalChernPoly_two_add_X_int⟩

end WitnessesAndSharpness

end AlgebraicGeometry
