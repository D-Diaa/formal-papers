module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed

/-!
# Centered Noncommutative Product Approximations

Reverse-ordered noncommutative products `revOrderedProd a k = a (k - 1) * ... * a 0` over monoids,
rings, and real seminormed rings with `‖(1 : R)‖ ≤ 1`, culminating in second-order centered product
bounds comparing `revOrderedProd (fun i ↦ 1 - β • A i) n` against `(1 - β • A_bar) ^ n` when
`∑ i ∈ Finset.range n, A i = (n : ℝ) • A_bar`. Using `h1 : ‖(1 : R)‖ ≤ 1` instead of
`[NormOneClass R]` enables direct specialization to `E →L[ℝ] E` on arbitrary real seminormed spaces
`E` (including trivial ones).

## Main declarations

- `TauCeti.revOrderedProd` (`_zero`, `_succ`, `_one`, `_const`, `_const_one`, `_congr`, `_split`,
  `map_revOrderedProd`), `TauCeti.permExtend` (`_def`, `_of_lt`, `_of_le`, `sum_range_permExtend`).
- `TauCeti.affineRecursion_smul_eq`, `TauCeti.affineRecursion_clm_eq`,
  `TauCeti.revOrderedProd_sub_revOrderedProd`.
- `TauCeti.revOrderedProd_one_sub_sub_one_ring`, `TauCeti.revOrderedProd_one_sub_sub_sum`,
  `TauCeti.revOrderedProd_one_sub_sub_one`, `TauCeti.revOrderedProd_one_sub_sub_linear`.
- `TauCeti.norm_revOrderedProd_le`, `TauCeti.norm_revOrderedProd_le_pow`,
  `TauCeti.norm_revOrderedProd_one_sub_le`, `TauCeti.norm_revOrderedProd_one_sub_sub_one_le`,
  `TauCeti.norm_revOrderedProd_one_sub_sub_linear_le`.
- `TauCeti.norm_le_of_sum_range_eq_nsmul`, `TauCeti.norm_revOrderedProd_one_sub_sub_pow_le`,
  `..._exp`, `..._sq`, `..._four_sq`, plus `Equiv.Perm (Fin n)` and `E →L[ℝ] E` specializations.
- `TauCeti.noncommuting_matrix_centered_product_witness`,
  `TauCeti.noncentered_real_product_linear_mismatch`.
-/

public section

namespace TauCeti

/-! ### Reverse-Ordered Noncommutative Products and Permuted Extensions -/

section Monoid
variable {R : Type*} [Monoid R]

/-- Reverse-ordered noncommutative product `a (k - 1) * ... * a 0` in a monoid `R`. -/
def revOrderedProd (a : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => a k * revOrderedProd a k

@[simp, grind =] theorem revOrderedProd_zero (a : ℕ → R) : revOrderedProd a 0 = 1 := by rfl

@[simp, grind =] theorem revOrderedProd_succ (a : ℕ → R) (k : ℕ) :
    revOrderedProd a (k + 1) = a k * revOrderedProd a k := by rfl

@[grind =] theorem revOrderedProd_one (a : ℕ → R) : revOrderedProd a 1 = a 0 := by
  rw [revOrderedProd_succ, revOrderedProd_zero, mul_one]

@[simp] theorem revOrderedProd_const (x : R) (k : ℕ) : revOrderedProd (fun _ ↦ x) k = x ^ k := by
  induction k with | zero => simp | succ k ih => rw [revOrderedProd_succ, ih, pow_succ']

/-- The reverse-ordered product of the constant `1` sequence equals `1`. -/
theorem revOrderedProd_const_one (k : ℕ) : revOrderedProd (fun _ ↦ (1 : R)) k = 1 := by
  rw [revOrderedProd_const, one_pow]

/-- Congruence for `revOrderedProd`: equality depends only on indices strictly below `k`. -/
theorem revOrderedProd_congr {a b : ℕ → R} {k : ℕ} (h : ∀ i < k, a i = b i) :
    revOrderedProd a k = revOrderedProd b k := by
  induction k with | zero => simp | succ k ih =>
    rw [revOrderedProd_succ, revOrderedProd_succ, h k (Nat.lt_succ_self k),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

/-- Multiplicative splitting of `revOrderedProd` at index `m`. -/
theorem revOrderedProd_split (a : ℕ → R) (m k : ℕ) :
    revOrderedProd a (m + k) = revOrderedProd (fun i ↦ a (m + i)) k * revOrderedProd a m := by
  induction k with | zero => simp | succ k ih =>
    rw [← Nat.add_assoc, revOrderedProd_succ, revOrderedProd_succ, ih, mul_assoc]

/-- Any monoid homomorphism preserves `revOrderedProd`. -/
theorem map_revOrderedProd {S F : Type*} [Monoid S] [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (a : ℕ → R) (k : ℕ) : f (revOrderedProd a k) = revOrderedProd (fun i ↦ f (a i)) k := by
  induction k with | zero => simp | succ k ih =>
    rw [revOrderedProd_succ, map_mul, ih, revOrderedProd_succ]

private lemma revOrderedProd_shift_succ (a : ℕ → R) {i k : ℕ} (hi : i < k) :
    a k * revOrderedProd (fun j ↦ a (i + 1 + j)) (k - 1 - i) =
      revOrderedProd (fun j ↦ a (i + 1 + j)) (k - i) := by
  conv_rhs => rw [← show k - 1 - i + 1 = k - i by omega, revOrderedProd_succ,
    show i + 1 + (k - 1 - i) = k by omega]
end Monoid

section PermExtend
variable {α : Type*} {n : ℕ} (a : Fin n → α) (π : Equiv.Perm (Fin n)) (default : α)

/-- Extension of `a : Fin n → α` reordered by `π : Equiv.Perm (Fin n)` to `ℕ → α`. -/
def permExtend (i : ℕ) : α := if h : i < n then a (π ⟨i, h⟩) else default

theorem permExtend_def (i : ℕ) :
    permExtend a π default i = if h : i < n then a (π ⟨i, h⟩) else default := by rfl

@[simp, grind =] theorem permExtend_of_lt {i : ℕ} (h : i < n) :
    permExtend a π default i = a (π ⟨i, h⟩) := by rw [permExtend_def, dite_eq_left]

@[simp, grind =] theorem permExtend_of_le {i : ℕ} (h : n ≤ i) :
    permExtend a π default i = default := by
  rw [permExtend_def, dite_eq_right]; exact fun hlt ↦ absurd hlt (Nat.not_lt.mpr h)

/-- Summing `permExtend a π default` over `Finset.range n` recovers `∑ i : Fin n, a i`. -/
theorem sum_range_permExtend {M : Type*} [AddCommMonoid M] {n : ℕ}
    (a : Fin n → M) (π : Equiv.Perm (Fin n)) (default : M) :
    ∑ i ∈ Finset.range n, permExtend a π default i = ∑ i : Fin n, a i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ permExtend a π default i) n]
  simp only [permExtend_of_lt a π default (Fin.is_lt _)]
  exact Equiv.sum_comp π a
end PermExtend

/-! ### Variation of Constants and Telescoping Product Differences -/

section VariationOfConstants
/-- Discrete variation-of-constants formula for `u (i + 1) = A i • u i + b i`. -/
theorem affineRecursion_smul_eq {R M : Type*} [Monoid R] [AddCommMonoid M]
    [DistribMulAction R M] (A : ℕ → R) (b u : ℕ → M) (k : ℕ)
    (hrec : ∀ i < k, u (i + 1) = A i • u i + b i) :
    u k = revOrderedProd A k • u 0 +
      ∑ i ∈ Finset.range k, revOrderedProd (fun j ↦ A (i + 1 + j)) (k - 1 - i) • b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k (Nat.lt_succ_self k), ih fun i hi ↦ hrec i (Nat.lt_succ_of_lt hi), smul_add,
      Finset.smul_sum, ← mul_smul, ← revOrderedProd_succ, Finset.sum_range_succ, add_assoc]
    congr 1; simp only [Nat.add_sub_cancel, Nat.sub_self, revOrderedProd_zero, one_smul]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← mul_smul, revOrderedProd_shift_succ A (Finset.mem_range.mp hi)]

/-- Variation-of-constants formula for `u (i + 1) = A i (u i) + b i` with `A i : E →L[𝕜] E`. -/
theorem affineRecursion_clm_eq {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [TopologicalSpace E] [Module 𝕜 E] [ContinuousAdd E]
    (A : ℕ → E →L[𝕜] E) (b u : ℕ → E) (k : ℕ)
    (hrec : ∀ i < k, u (i + 1) = A i (u i) + b i) :
    u k = revOrderedProd A k (u 0) +
      ∑ i ∈ Finset.range k, revOrderedProd (fun j ↦ A (i + 1 + j)) (k - 1 - i) (b i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k (Nat.lt_succ_self k), ih fun i hi ↦ hrec i (Nat.lt_succ_of_lt hi),
      map_add, map_sum, Finset.sum_range_succ, add_assoc]
    congr 1; simp only [Nat.add_sub_cancel, Nat.sub_self, revOrderedProd_zero]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    change (A k * revOrderedProd (fun j ↦ A (i + 1 + j)) (k - 1 - i)) (b i) = _
    rw [revOrderedProd_shift_succ A (Finset.mem_range.mp hi)]

/-- Telescoping difference identity for two reverse-ordered products in any unital ring. -/
theorem revOrderedProd_sub_revOrderedProd {R : Type*} [Ring R] (a b : ℕ → R) (k : ℕ) :
    revOrderedProd a k - revOrderedProd b k =
      ∑ i ∈ Finset.range k,
        revOrderedProd (fun j ↦ a (i + 1 + j)) (k - 1 - i) * (a i - b i) * revOrderedProd b i := by
  have hrec : ∀ i < k, revOrderedProd a (i + 1) - revOrderedProd b (i + 1) =
      a i • (revOrderedProd a i - revOrderedProd b i) + (a i - b i) * revOrderedProd b i :=
    fun i _ ↦ by simp only [revOrderedProd_succ, smul_eq_mul, mul_sub, sub_mul]; abel
  have h := affineRecursion_smul_eq a (fun i ↦ (a i - b i) * revOrderedProd b i)
    (fun i ↦ revOrderedProd a i - revOrderedProd b i) k hrec
  simp only [revOrderedProd_zero, sub_self, smul_eq_mul, mul_zero, zero_add] at h
  rw [h]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
end VariationOfConstants

/-! ### Exact First- and Second-Order Expansions -/

section SecondOrderExpansion
variable {R : Type*} [Ring R]

/-- Exact first-order expansion of `revOrderedProd (fun i ↦ 1 - B i) k - 1` in any ring. -/
theorem revOrderedProd_one_sub_sub_one_ring (B : ℕ → R) (k : ℕ) :
    revOrderedProd (fun i ↦ 1 - B i) k - 1 =
      - ∑ i ∈ Finset.range k, B i * revOrderedProd (fun j ↦ 1 - B j) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [revOrderedProd_succ, sub_mul, one_mul, Finset.sum_range_succ, neg_add, ← ih]; abel

/-- Exact second-order expansion isolating first-order linear cancellation in any ring. -/
theorem revOrderedProd_one_sub_sub_sum (B : ℕ → R) (k : ℕ) :
    revOrderedProd (fun i ↦ 1 - B i) k - (1 - ∑ i ∈ Finset.range k, B i) =
      - ∑ i ∈ Finset.range k, B i * (revOrderedProd (fun j ↦ 1 - B j) i - 1) := by
  have hsum : ∑ i ∈ Finset.range k, B i * (revOrderedProd (fun j ↦ 1 - B j) i - 1) =
      (∑ i ∈ Finset.range k, B i * revOrderedProd (fun j ↦ 1 - B j) i) -
        ∑ i ∈ Finset.range k, B i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_sub, mul_one]
  rw [hsum, neg_sub, show revOrderedProd (fun i ↦ 1 - B i) k - (1 - ∑ i ∈ Finset.range k, B i) =
    (revOrderedProd (fun i ↦ 1 - B i) k - 1) + ∑ i ∈ Finset.range k, B i by abel,
    revOrderedProd_one_sub_sub_one_ring]; abel

/-- Exact first-order expansion for scaled factors `1 - β • A i`. -/
theorem revOrderedProd_one_sub_sub_one {𝕜 : Type*} [SMul 𝕜 R] (β : 𝕜) (A : ℕ → R) (k : ℕ) :
    revOrderedProd (fun i ↦ 1 - β • A i) k - 1 =
      - ∑ i ∈ Finset.range k, (β • A i) * revOrderedProd (fun j ↦ 1 - β • A j) i :=
  revOrderedProd_one_sub_sub_one_ring (fun i ↦ β • A i) k

/-- Exact second-order expansion for scaled factors `1 - β • A i`, pulling `β` outside the sum. -/
theorem revOrderedProd_one_sub_sub_linear {𝕜 : Type*} [DistribSMul 𝕜 R]
    (β : 𝕜) (A : ℕ → R) (k : ℕ) :
    revOrderedProd (fun i ↦ 1 - β • A i) k - (1 - β • ∑ i ∈ Finset.range k, A i) =
      - ∑ i ∈ Finset.range k, (β • A i) * (revOrderedProd (fun j ↦ 1 - β • A j) i - 1) := by
  rw [Finset.smul_sum]; exact revOrderedProd_one_sub_sub_sum (fun i ↦ β • A i) k
end SecondOrderExpansion

/-! ### Quantitative Norm Bounds -/

section NormBounds
variable {R : Type*} [SeminormedRing R]

/-- Product norm bound for `revOrderedProd` under `‖(1 : R)‖ ≤ 1` (`0 ≤ c i` is automatic). -/
theorem norm_revOrderedProd_le {a : ℕ → R} {c : ℕ → ℝ} {k : ℕ}
    (h1 : ‖(1 : R)‖ ≤ 1) (ha : ∀ i < k, ‖a i‖ ≤ c i) :
    ‖revOrderedProd a k‖ ≤ ∏ i ∈ Finset.range k, c i := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    rw [revOrderedProd_succ, Finset.prod_range_succ, mul_comm]
    have hk : ‖a k‖ ≤ c k := ha k (Nat.lt_succ_self k)
    exact (norm_mul_le _ _).trans (mul_le_mul hk
      (ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) (norm_nonneg _) ((norm_nonneg _).trans hk))

/-- Constant-bound specialization `‖revOrderedProd a k‖ ≤ c ^ k` when `‖(1 : R)‖ ≤ 1`. -/
theorem norm_revOrderedProd_le_pow {a : ℕ → R} {c : ℝ} {k : ℕ}
    (h1 : ‖(1 : R)‖ ≤ 1) (ha : ∀ i < k, ‖a i‖ ≤ c) : ‖revOrderedProd a k‖ ≤ c ^ k := by
  simpa [Finset.prod_const, Finset.card_range] using norm_revOrderedProd_le h1 ha

private lemma sum_range_mul_one_add_pow (r : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, r * (1 + r) ^ i = (1 + r) ^ k - 1 := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

variable [NormedSpace ℝ R]

private lemma norm_smul_mul_le {a b : R} {β M C : ℝ}
    (hβ : 0 ≤ β) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ C) : ‖(β • a) * b‖ ≤ (β * M) * C := by
  have hβa : ‖β • a‖ ≤ β * M := by
    rw [norm_smul, Real.norm_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left ha hβ
  exact (norm_mul_le _ _).trans
    (mul_le_mul hβa hb (norm_nonneg b) (mul_nonneg hβ ((norm_nonneg a).trans ha)))

section ScaledNorms
variable {A : ℕ → R} {β M : ℝ} {k : ℕ}
/-- Norm bound `‖revOrderedProd (fun i ↦ 1 - β • A i) k‖ ≤ (1 + β * M) ^ k`. -/
theorem norm_revOrderedProd_one_sub_le (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ i < k, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) k‖ ≤ (1 + β * M) ^ k := by
  refine norm_revOrderedProd_le_pow h1 fun i hi ↦ ?_
  calc ‖1 - β • A i‖ ≤ ‖(1 : R)‖ + ‖β • A i‖ := norm_sub_le _ _
    _ ≤ 1 + β * ‖A i‖ := by rw [norm_smul, Real.norm_of_nonneg hβ]; linarith
    _ ≤ 1 + β * M := by gcongr; exact hA i hi

/-- First-order remainder norm bound `‖P k - 1‖ ≤ (1 + β * M) ^ k - 1`. -/
theorem norm_revOrderedProd_one_sub_sub_one_le (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ i < k, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) k - 1‖ ≤ (1 + β * M) ^ k - 1 := by
  rw [revOrderedProd_one_sub_sub_one, norm_neg]; refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range k, ‖(β • A i) * revOrderedProd (fun j ↦ 1 - β • A j) i‖
      ≤ ∑ i ∈ Finset.range k, (β * M) * (1 + β * M) ^ i := Finset.sum_le_sum fun i hi ↦
        norm_smul_mul_le hβ (hA i (Finset.mem_range.mp hi))
          (norm_revOrderedProd_one_sub_le h1 hβ fun j hj ↦ hA j (hj.trans (Finset.mem_range.mp hi)))
    _ = (1 + β * M) ^ k - 1 := sum_range_mul_one_add_pow (β * M) k

/-- Second-order remainder norm bound after subtracting `1 - β • ∑ i ∈ Finset.range k, A i`. -/
theorem norm_revOrderedProd_one_sub_sub_linear_le (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ i < k, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) k - (1 - β • ∑ i ∈ Finset.range k, A i)‖ ≤
      (1 + β * M) ^ k - 1 - (k : ℝ) * β * M := by
  rw [revOrderedProd_one_sub_sub_linear, norm_neg]; refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range k, ‖(β • A i) * (revOrderedProd (fun j ↦ 1 - β • A j) i - 1)‖
      ≤ ∑ i ∈ Finset.range k, (β * M) * ((1 + β * M) ^ i - 1) := Finset.sum_le_sum fun i hi ↦
        norm_smul_mul_le hβ (hA i (Finset.mem_range.mp hi))
          (norm_revOrderedProd_one_sub_sub_one_le h1 hβ
            fun j hj ↦ hA j (hj.trans (Finset.mem_range.mp hi)))
    _ = (1 + β * M) ^ k - 1 - (k : ℝ) * β * M := by
        have hrew : ∑ i ∈ Finset.range k, (β * M) * ((1 + β * M) ^ i - 1) =
            (∑ i ∈ Finset.range k, (β * M) * (1 + β * M) ^ i) - ∑ _i ∈ Finset.range k, (β * M) :=
          by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew, sum_range_mul_one_add_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
end ScaledNorms
end NormBounds

/-! ### Centered Product Approximations -/

section CenteredProduct
/-- The average `A_bar` of `n ≥ 1` elements satisfying `‖A i‖ ≤ M` obeys `‖A_bar‖ ≤ M`. -/
theorem norm_le_of_sum_range_eq_nsmul {R : Type*} [SeminormedAddCommGroup R] [NormedSpace ℝ R]
    {A : ℕ → R} {A_bar : R} {M : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hsum : ∑ i ∈ Finset.range n, A i = (n : ℝ) • A_bar) (hA : ∀ i < n, ‖A i‖ ≤ M) :
    ‖A_bar‖ ≤ M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc (n : ℝ) * ‖A_bar‖ = ‖(n : ℝ) • A_bar‖ := by rw [norm_smul, Real.norm_of_nonneg hn_pos.le]
    _ = ‖∑ i ∈ Finset.range n, A i‖ := by rw [hsum]
    _ ≤ ∑ i ∈ Finset.range n, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, M := Finset.sum_le_sum fun i hi ↦ hA i (Finset.mem_range.mp hi)
    _ = (n : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma norm_permExtend_le {R : Type*} [SeminormedAddCommGroup R] {n : ℕ}
    {A : Fin n → R} {M : ℝ} (π : Equiv.Perm (Fin n)) (default : R)
    (hA : ∀ i : Fin n, ‖A i‖ ≤ M) : ∀ i < n, ‖permExtend A π default i‖ ≤ M :=
  fun i hi ↦ by rw [permExtend_of_lt A π default hi]; exact hA (π ⟨i, hi⟩)

section RingBounds
variable {R : Type*} [SeminormedRing R] [NormedSpace ℝ R]
variable {A : ℕ → R} {A_bar : R} {β M : ℝ} {n : ℕ}

/-- Exact centered product approximation bound (`‖A_bar‖ ≤ M` holds automatically for `1 ≤ n`). -/
theorem norm_revOrderedProd_one_sub_sub_pow_le (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, A i = (n : ℝ) • A_bar) (hA : ∀ i < n, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) n - (1 - β • A_bar) ^ n‖ ≤
      2 * ((1 + β * M) ^ n - 1 - (n : ℝ) * β * M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hbar : ‖A_bar‖ ≤ M := norm_le_of_sum_range_eq_nsmul hn hsum hA
  have hsum_bar : ∑ _i ∈ Finset.range n, A_bar = (n : ℝ) • A_bar := by
    rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  let L : R := 1 - β • ((n : ℝ) • A_bar)
  have h1_b : ‖revOrderedProd (fun i ↦ 1 - β • A i) n - L‖ ≤
      (1 + β * M) ^ n - 1 - (n : ℝ) * β * M := by
    dsimp only [L]; rw [← hsum]; exact norm_revOrderedProd_one_sub_sub_linear_le h1 hβ hA
  have h2_b : ‖(1 - β • A_bar) ^ n - L‖ ≤ (1 + β * M) ^ n - 1 - (n : ℝ) * β * M := by
    dsimp only [L]; rw [← revOrderedProd_const (1 - β • A_bar) n, ← hsum_bar]
    exact norm_revOrderedProd_one_sub_sub_linear_le h1 hβ fun _ _ ↦ hbar
  rw [show revOrderedProd (fun i ↦ 1 - β • A i) n - (1 - β • A_bar) ^ n =
    (revOrderedProd (fun i ↦ 1 - β • A i) n - L) - ((1 - β • A_bar) ^ n - L) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Exponential centered product approximation bound derived from `1 + x ≤ exp x`. -/
theorem norm_revOrderedProd_one_sub_sub_pow_le_exp (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, A i = (n : ℝ) • A_bar) (hA : ∀ i < n, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) n - (1 - β • A_bar) ^ n‖ ≤
      2 * (Real.exp (β * (n : ℝ) * M) - 1 - β * (n : ℝ) * M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (hA 0 hn)
  have hexp : 1 + β * M ≤ Real.exp (β * M) := by simpa [add_comm] using Real.add_one_le_exp (β * M)
  have hpow : (1 + β * M) ^ n ≤ Real.exp (β * (n : ℝ) * M) := by
    calc (1 + β * M) ^ n ≤ (Real.exp (β * M)) ^ n := pow_le_pow_left₀ (by nlinarith) hexp n
      _ = Real.exp ((n : ℝ) * (β * M)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (β * (n : ℝ) * M) := by ring_nf
  exact (norm_revOrderedProd_one_sub_sub_pow_le h1 hβ hsum hA).trans (by linarith)

/-- Quadratic centered product approximation bound under `β * (n : ℝ) * M ≤ 1`. -/
theorem norm_revOrderedProd_one_sub_sub_pow_le_sq (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, A i = (n : ℝ) • A_bar) (hA : ∀ i < n, ‖A i‖ ≤ M)
    (hsmall : β * (n : ℝ) * M ≤ 1) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) n - (1 - β • A_bar) ^ n‖ ≤
      2 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (hA 0 hn)
  set t : ℝ := β * (n : ℝ) * M
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg n)) hM
  have hexp : Real.exp t - 1 - t ≤ t ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg ht0]))
  refine (norm_revOrderedProd_one_sub_sub_pow_le_exp h1 hβ hsum hA).trans ?_
  calc 2 * (Real.exp t - 1 - t) ≤ 2 * t ^ 2 := by linarith
    _ = 2 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 := by dsimp only [t]; ring

/-- Relaxed quadratic centered product bound with factor `4` under `β * (n : ℝ) * M ≤ 1`. -/
theorem norm_revOrderedProd_one_sub_sub_pow_le_four_sq (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, A i = (n : ℝ) • A_bar) (hA : ∀ i < n, ‖A i‖ ≤ M)
    (hsmall : β * (n : ℝ) * M ≤ 1) :
    ‖revOrderedProd (fun i ↦ 1 - β • A i) n - (1 - β • A_bar) ^ n‖ ≤
      4 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 := by
  refine (norm_revOrderedProd_one_sub_sub_pow_le_sq h1 hβ hsum hA hsmall).trans ?_
  have : 0 ≤ β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  linarith
end RingBounds

/-! ### Permutation (`Equiv.Perm (Fin n)`) Specializations -/

section PermBounds
variable {R : Type*} [SeminormedRing R] [NormedSpace ℝ R]
variable {n : ℕ} (A : Fin n → R) (π : Equiv.Perm (Fin n)) (default : R) {β M : ℝ}

private lemma sum_range_permExtend_eq_nsmul_avg :
    ∑ i ∈ Finset.range n, permExtend A π default i =
      (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, A i) := by
  rw [sum_range_permExtend]; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Exact centered product bound for a permutation `π : Equiv.Perm (Fin n)`. -/
theorem norm_revOrderedProd_permExtend_one_sub_sub_pow_le (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ i : Fin n, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • permExtend A π default i) n -
        (1 - β • ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)) ^ n‖ ≤
      2 * ((1 + β * M) ^ n - 1 - (n : ℝ) * β * M) :=
  norm_revOrderedProd_one_sub_sub_pow_le h1 hβ
    (sum_range_permExtend_eq_nsmul_avg A π default) (norm_permExtend_le π default hA)

/-- Exponential centered product bound for a permutation `π : Equiv.Perm (Fin n)`. -/
theorem norm_revOrderedProd_permExtend_one_sub_sub_pow_le_exp (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ i : Fin n, ‖A i‖ ≤ M) :
    ‖revOrderedProd (fun i ↦ 1 - β • permExtend A π default i) n -
        (1 - β • ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)) ^ n‖ ≤
      2 * (Real.exp (β * (n : ℝ) * M) - 1 - β * (n : ℝ) * M) :=
  norm_revOrderedProd_one_sub_sub_pow_le_exp h1 hβ
    (sum_range_permExtend_eq_nsmul_avg A π default) (norm_permExtend_le π default hA)

/-- Quadratic centered product bound for a permutation `π : Equiv.Perm (Fin n)`. -/
theorem norm_revOrderedProd_permExtend_one_sub_sub_pow_le_sq (h1 : ‖(1 : R)‖ ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ i : Fin n, ‖A i‖ ≤ M) (hsmall : β * (n : ℝ) * M ≤ 1) :
    ‖revOrderedProd (fun i ↦ 1 - β • permExtend A π default i) n -
        (1 - β • ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)) ^ n‖ ≤
      2 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 :=
  norm_revOrderedProd_one_sub_sub_pow_le_sq h1 hβ
    (sum_range_permExtend_eq_nsmul_avg A π default) (norm_permExtend_le π default hA) hsmall

/-- Relaxed quadratic centered product bound with factor `4` for a permutation `π`. -/
theorem norm_revOrderedProd_permExtend_one_sub_sub_pow_le_four_sq (h1 : ‖(1 : R)‖ ≤ 1)
    (hβ : 0 ≤ β) (hA : ∀ i : Fin n, ‖A i‖ ≤ M) (hsmall : β * (n : ℝ) * M ≤ 1) :
    ‖revOrderedProd (fun i ↦ 1 - β • permExtend A π default i) n -
        (1 - β • ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)) ^ n‖ ≤
      4 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 :=
  norm_revOrderedProd_one_sub_sub_pow_le_four_sq h1 hβ
    (sum_range_permExtend_eq_nsmul_avg A π default) (norm_permExtend_le π default hA) hsmall
end PermBounds
end CenteredProduct

/-! ### Continuous Linear Operator Specializations -/

section OperatorSpecialization
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
private lemma norm_one_clm_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

private lemma norm_sub_apply_le_of_opNorm {T S : E →L[ℝ] E} {c : ℝ} (h : ‖T - S‖ ≤ c) (v : E) :
    ‖T v - S v‖ ≤ c * ‖v‖ := by
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))

section SeqOp
variable {H : ℕ → E →L[ℝ] E} {H_bar : E →L[ℝ] E} {β M : ℝ} {n : ℕ}
/-- Exact operator-application centered product bound on any real seminormed space `E`. -/
theorem norm_revOrderedProd_one_sub_sub_pow_apply_le (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, H i = (n : ℝ) • H_bar) (hH : ∀ i < n, ‖H i‖ ≤ M) (v : E) :
    ‖revOrderedProd (fun i ↦ 1 - β • H i) n v - ((1 - β • H_bar) ^ n) v‖ ≤
      2 * ((1 + β * M) ^ n - 1 - (n : ℝ) * β * M) * ‖v‖ :=
  norm_sub_apply_le_of_opNorm
    (norm_revOrderedProd_one_sub_sub_pow_le norm_one_clm_le hβ hsum hH) v

/-- Exponential operator-application centered product bound on any real seminormed space `E`. -/
theorem norm_revOrderedProd_one_sub_sub_pow_apply_le_exp (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, H i = (n : ℝ) • H_bar) (hH : ∀ i < n, ‖H i‖ ≤ M) (v : E) :
    ‖revOrderedProd (fun i ↦ 1 - β • H i) n v - ((1 - β • H_bar) ^ n) v‖ ≤
      2 * (Real.exp (β * (n : ℝ) * M) - 1 - β * (n : ℝ) * M) * ‖v‖ :=
  norm_sub_apply_le_of_opNorm
    (norm_revOrderedProd_one_sub_sub_pow_le_exp norm_one_clm_le hβ hsum hH) v

/-- Quadratic operator-application centered product bound under `β * (n : ℝ) * M ≤ 1`. -/
theorem norm_revOrderedProd_one_sub_sub_pow_apply_le_sq (hβ : 0 ≤ β)
    (hsum : ∑ i ∈ Finset.range n, H i = (n : ℝ) • H_bar) (hH : ∀ i < n, ‖H i‖ ≤ M)
    (hsmall : β * (n : ℝ) * M ≤ 1) (v : E) :
    ‖revOrderedProd (fun i ↦ 1 - β • H i) n v - ((1 - β • H_bar) ^ n) v‖ ≤
      2 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 * ‖v‖ :=
  norm_sub_apply_le_of_opNorm
    (norm_revOrderedProd_one_sub_sub_pow_le_sq norm_one_clm_le hβ hsum hH hsmall) v
end SeqOp
/-- Quadratic operator-application bound for a permutation-ordered family on `E →L[ℝ] E`. -/
theorem norm_revOrderedProd_permExtend_one_sub_sub_pow_apply_le_sq {n : ℕ}
    (H : Fin n → E →L[ℝ] E) (π : Equiv.Perm (Fin n)) (default : E →L[ℝ] E) {β M : ℝ}
    (hβ : 0 ≤ β) (hH : ∀ i : Fin n, ‖H i‖ ≤ M) (hsmall : β * (n : ℝ) * M ≤ 1) (v : E) :
    ‖revOrderedProd (fun i ↦ 1 - β • permExtend H π default i) n v -
        ((1 - β • ((n : ℝ)⁻¹ • ∑ i : Fin n, H i)) ^ n) v‖ ≤
      2 * β ^ 2 * (n : ℝ) ^ 2 * M ^ 2 * ‖v‖ :=
  norm_sub_apply_le_of_opNorm (norm_revOrderedProd_permExtend_one_sub_sub_pow_le_sq H π default
    norm_one_clm_le hβ hH hsmall) v
end OperatorSpecialization

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses
open scoped Matrix.Norms.Operator

private lemma finTwo_sup {α : Type*} [SemilatticeSup α] [OrderBot α] (f : Fin 2 → α) :
    Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sup_insert,
    Finset.sup_singleton]

/-- Concrete non-commuting `2 × 2` real matrix witness (`ℓ^∞` operator norm):
`A₀ = [[1, 0], [0, 0]]`, `A₁ = [[0, 1], [0, 0]]`, `A_bar = (1/2) • (A₀ + A₁)` do not commute,
satisfy `A₀ + A₁ = 2 • A_bar`, `‖A₀‖ = ‖A₁‖ = ‖A_bar‖ = 1`, exact remainder `-(β^2 • A_bar^2)` of
norm `β^2 / 2` (nonzero for `β ≠ 0`), and the quadratic bound. -/
theorem noncommuting_matrix_centered_product_witness :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then A0 else A1
    let A_bar : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • (A0 + A1)
    A0 * A1 ≠ A1 * A0 ∧ ∑ i ∈ Finset.range 2, A i = (2 : ℝ) • A_bar ∧
      ‖A0‖ = 1 ∧ ‖A1‖ = 1 ∧ ‖A_bar‖ = 1 ∧
      (∀ β : ℝ, revOrderedProd (fun i ↦ 1 - β • A i) 2 - (1 - β • A_bar) ^ 2 =
        -(β ^ 2 • (A_bar ^ 2))) ∧
      (∀ β : ℝ, ‖revOrderedProd (fun i ↦ 1 - β • A i) 2 - (1 - β • A_bar) ^ 2‖ = β ^ 2 / 2) ∧
      (∀ β : ℝ, β ≠ 0 → revOrderedProd (fun i ↦ 1 - β • A i) 2 - (1 - β • A_bar) ^ 2 ≠ 0) ∧
      (∀ β : ℝ, 0 ≤ β → β * (2 : ℝ) * 1 ≤ 1 →
        ‖revOrderedProd (fun i ↦ 1 - β • A i) 2 - (1 - β • A_bar) ^ 2‖ ≤
          2 * β ^ 2 * (2 : ℝ) ^ 2 * 1 ^ 2) := by
  intro A0 A1 A A_bar
  have h10 : A1 * A0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A0, A1, Matrix.mul_apply]
  have h01 : A0 * A1 = A1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A0, A1, Matrix.mul_apply]
  have hne : A0 * A1 ≠ A1 * A0 := by
    rw [h01, h10]; intro h; have h' := congr_fun (congr_fun h 0) 1; simp [A1] at h'
  have hsum : ∑ i ∈ Finset.range 2, A i = (2 : ℝ) • A_bar := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [A, ↓reduceIte, Nat.one_ne_zero, A_bar, smul_smul]; norm_num
  have hn0 : ‖A0‖ = 1 := by rw [Matrix.linfty_opNorm_def, finTwo_sup]; simp [A0, Fin.sum_univ_two]
  have hn1 : ‖A1‖ = 1 := by rw [Matrix.linfty_opNorm_def, finTwo_sup]; simp [A1, Fin.sum_univ_two]
  have hnb : ‖A_bar‖ = 1 := by
    rw [Matrix.linfty_opNorm_def, finTwo_sup]; norm_num [A_bar, A0, A1, Fin.sum_univ_two]
  have hdiff : ∀ β : ℝ, revOrderedProd (fun i ↦ 1 - β • A i) 2 - (1 - β • A_bar) ^ 2 =
      -(β ^ 2 • (A_bar ^ 2)) := fun β ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, A0, A1, A_bar, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdn : ∀ β : ℝ,
      ‖revOrderedProd (fun i ↦ 1 - β • A i) 2 - (1 - β • A_bar) ^ 2‖ = β ^ 2 / 2 := fun β ↦ by
    rw [hdiff β, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg β)]
    have hsq : ‖A_bar ^ 2‖ = 1 / 2 := by
      rw [Matrix.linfty_opNorm_def, finTwo_sup]
      norm_num [A_bar, A0, A1, sq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hsq]; ring
  refine ⟨hne, hsum, hn0, hn1, hnb, hdiff, hdn, fun β hβ heq ↦ ?_, fun β hβ hs ↦ ?_⟩
  · have h := hdn β; rw [heq, norm_zero] at h; exact hβ (sq_eq_zero_iff.mp (by linarith))
  · exact norm_revOrderedProd_one_sub_sub_pow_le_sq (by rw [norm_one]) hβ hsum
      (fun i _ ↦ by by_cases h0 : i = 0 <;> simp [A, h0, hn0, hn1]) hs

/-- Sharpness counterexample on `ℝ`: dropping centering (`A i = 1`, `A_bar = 0`, `n = 2`) yields
`(1 - β) ^ 2 - 1 = β ^ 2 - 2 * β`, refuting every uniform `O(β ^ 2)` bound under `β * 2 ≤ 1`. -/
theorem noncentered_real_product_linear_mismatch :
    ∑ _i ∈ Finset.range 2, (1 : ℝ) ≠ (2 : ℝ) • (0 : ℝ) ∧
      (∀ β : ℝ, revOrderedProd (fun _ ↦ 1 - β • (1 : ℝ)) 2 - (1 - β • (0 : ℝ)) ^ 2 =
        β ^ 2 - 2 * β) ∧
      (∀ C : ℝ, ∃ β : ℝ, 0 < β ∧ β * (2 : ℝ) * 1 ≤ 1 ∧
        C * β ^ 2 < ‖revOrderedProd (fun _ ↦ 1 - β • (1 : ℝ)) 2 - (1 - β • (0 : ℝ)) ^ 2‖) := by
  have hf : ∀ β : ℝ, revOrderedProd (fun _ ↦ 1 - β • (1 : ℝ)) 2 -
      (1 - β • (0 : ℝ)) ^ 2 = β ^ 2 - 2 * β := fun β ↦ by rw [revOrderedProd_const]; ring
  refine ⟨by norm_num, hf, fun C ↦ ?_⟩
  set D : ℝ := max C 0 + 1
  have hD : 0 < D := by have : 0 ≤ max C 0 := le_max_right C 0; linarith
  set β : ℝ := min (1 / 2) (1 / D)
  have hβ0 : 0 < β := lt_min (by norm_num) (one_div_pos.mpr hD)
  have hβh : β ≤ 1 / 2 := min_le_left _ _
  refine ⟨β, hβ0, by linarith, ?_⟩
  rw [hf β, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
  have hCβ : C * β < 1 := by
    have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)) hβ0
    have h2 : D * β ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans_eq (by field_simp)
    linarith
  have := mul_lt_mul_of_pos_right hCβ hβ0; nlinarith
end Witnesses

end TauCeti
