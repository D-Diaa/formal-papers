module

public import PaperLib.Analysis.TorusSobolev.Fractional

import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Fourier.Monomial

/-!
# Split Frequency Brackets and Tame Sequence Convolution Algebra

Develops the split $\ell^1$-max bracket `torusSplitBracket` on product lattices
`ι₁ ⊕ ι₂ → ℤ`, its equivalence with the Euclidean bracket `torusBracketSq`,
lattice summability, and the tame weighted sequence convolution algebra (`seqConv`,
`nnSeqConv`) on arbitrary additive commutative groups.

## Main declarations

* `UnitAddTorus.torusSplitBracket`, `UnitAddTorus.torusSplitBracket_add_le`,
  `UnitAddTorus.torusSplitBracket_add_rpow_le`,
  `UnitAddTorus.summable_torusSplitBracket_rpow_neg`.
* `UnitAddTorus.seqConv`, `UnitAddTorus.nnSeqConv`, `UnitAddTorus.tsum_nnSeqConv_sq_le`,
  `UnitAddTorus.tsum_weight_mul_nnSeqConv_sq_le`.
* `UnitAddTorus.tsum_rpow_interp_le`.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace UnitAddTorus

/-! ### 1. Elementary Real Interpolation & Split Frequency Bracket -/

private theorem sum_abs_add_le {α : Type*} [Fintype α] (a b : α → ℤ) :
    ∑ i, |((a + b) i : ℝ)| ≤ ∑ i, |(a i : ℝ)| + ∑ i, |(b i : ℝ)| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by simpa using abs_add_le (a i : ℝ) (b i : ℝ)

private theorem sum_sq_le_sq_sum {α : Type*} [Fintype α] (f : α → ℤ) :
    ∑ a, (f a : ℝ) ^ 2 ≤ (∑ a, |(f a : ℝ)|) ^ 2 := by
  rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_; rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b : α ↦ |(f b : ℝ)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _)

private theorem sum_abs_le_sqrt_card_sum_sq {α : Type*} [Fintype α] (f : α → ℤ) :
    ∑ a, |(f a : ℝ)| ≤ Real.sqrt (Fintype.card α) * Real.sqrt (∑ a, (f a : ℝ) ^ 2) := by
  simpa [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : α ↦ (1 : ℝ))
    fun a ↦ |(f a : ℝ)|

private theorem subadd_rpow_le {z x y r : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : z ≤ x + y) (hr : 0 ≤ r) : z ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  calc z ^ r ≤ (2 * max x y) ^ r := Real.rpow_le_rpow hz
        (hxy.trans (by linarith [le_max_left x y, le_max_right x y])) hr
    _ = 2 ^ r * max x y ^ r := Real.mul_rpow zero_le_two (le_max_of_le_left hx)
    _ ≤ 2 ^ r * (x ^ r + y ^ r) := mul_le_mul_of_nonneg_left (by
        rcases le_total x y with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
          [exact le_add_of_nonneg_left (Real.rpow_nonneg hx r);
            exact le_add_of_nonneg_right (Real.rpow_nonneg hy r)]) (by positivity)

/-- Finite weighted geometric-mean interpolation inequality for nonnegative sums. -/
theorem sum_rpow_interp_le {ι : Type*} (S : Finset ι) {a b c : ι → ℝ} {θ : ℝ}
    (ha0 : ∀ i ∈ S, 0 ≤ a i) (hb0 : ∀ i ∈ S, 0 ≤ b i) (hc0 : ∀ i ∈ S, 0 ≤ c i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hpt : ∀ i ∈ S, c i ≤ a i ^ θ * b i ^ (1 - θ)) :
    ∑ i ∈ S, c i ≤ (∑ i ∈ S, a i) ^ θ * (∑ i ∈ S, b i) ^ (1 - θ) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos; · simpa using Finset.sum_le_sum hpt
  rcases eq_or_lt_of_le hθ1 with rfl | hθlt1; · simpa using Finset.sum_le_sum hpt
  let A := ∑ i ∈ S, a i; let B := ∑ i ∈ S, b i
  have hA0 : 0 ≤ A := Finset.sum_nonneg ha0; have hB0 : 0 ≤ B := Finset.sum_nonneg hb0
  rcases eq_or_lt_of_le hA0 with hA | hApos
  · simp only [Finset.sum_eq_zero fun i hi ↦ le_antisymm ((hpt i hi).trans (by
      rw [(Finset.sum_eq_zero_iff_of_nonneg ha0).1 hA.symm i hi,
        Real.zero_rpow hθpos.ne', zero_mul])) (hc0 i hi)]; positivity
  rcases eq_or_lt_of_le hB0 with hB | hBpos
  · simp only [Finset.sum_eq_zero fun i hi ↦ le_antisymm ((hpt i hi).trans (by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hb0).1 hB.symm i hi,
        Real.zero_rpow (sub_pos.2 hθlt1).ne', mul_zero])) (hc0 i hi)]; positivity
  have hdiv : ∑ i ∈ S, c i / (A ^ θ * B ^ (1 - θ)) ≤
      ∑ i ∈ S, (θ * (a i / A) + (1 - θ) * (b i / B)) := Finset.sum_le_sum fun i hi ↦ by
    refine (div_le_div_of_nonneg_right (hpt i hi) (by positivity)).trans ?_
    rw [show a i ^ θ * b i ^ (1 - θ) / (A ^ θ * B ^ (1 - θ)) =
      (a i / A) ^ θ * (b i / B) ^ (1 - θ) by
      rw [Real.div_rpow (ha0 i hi) hA0, Real.div_rpow (hb0 i hi) hB0]; ring]
    exact Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.2 hθ1)
      (div_nonneg (ha0 i hi) hA0) (div_nonneg (hb0 i hi) hB0) (by ring)
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_div, ← Finset.sum_div, div_self hApos.ne', div_self hBpos.ne'] at hdiv
  exact (div_le_one (by positivity)).1 (by linarith)

/-- Series weighted geometric-mean interpolation inequality for nonnegative summable series. -/
theorem tsum_rpow_interp_le {κ : Type*} {a b c : κ → ℝ} {θ : ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) (hc0 : ∀ k, 0 ≤ c k)
    (ha : Summable a) (hb : Summable b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpt : ∀ k, c k ≤ a k ^ θ * b k ^ (1 - θ)) :
    ∑' k, c k ≤ (∑' k, a k) ^ θ * (∑' k, b k) ^ (1 - θ) :=
  Real.tsum_le_of_sum_le hc0 fun S ↦ (sum_rpow_interp_le S (fun k _ ↦ ha0 k) (fun k _ ↦ hb0 k)
    (fun k _ ↦ hc0 k) hθ0 hθ1 fun k _ ↦ hpt k).trans (mul_le_mul
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ ha0 _)
      (ha.sum_le_tsum S fun _ _ ↦ ha0 _) hθ0)
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hb0 _)
      (hb.sum_le_tsum S fun _ _ ↦ hb0 _) (sub_nonneg.2 hθ1))
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hb0 _) _)
    (Real.rpow_nonneg (tsum_nonneg ha0) _))

section SplitBracket

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- **Split $\ell^1$-max frequency bracket** on `ι₁ ⊕ ι₂ → ℤ`. -/
def torusSplitBracket (k : ι₁ ⊕ ι₂ → ℤ) : ℝ :=
  max 1 (max (∑ i : ι₁, |(k (Sum.inl i) : ℝ)|) (∑ j : ι₂, |(k (Sum.inr j) : ℝ)|))

theorem torusSplitBracket_def :
    (torusSplitBracket : (ι₁ ⊕ ι₂ → ℤ) → ℝ) = fun k ↦ max 1
      (max (∑ i : ι₁, |(k (Sum.inl i) : ℝ)|) (∑ j : ι₂, |(k (Sum.inr j) : ℝ)|)) := by rfl

@[simp, grind =] theorem torusSplitBracket_apply (k : ι₁ ⊕ ι₂ → ℤ) : torusSplitBracket k =
    max 1 (max (∑ i : ι₁, |(k (Sum.inl i) : ℝ)|) (∑ j : ι₂, |(k (Sum.inr j) : ℝ)|)) := by rfl

theorem torusSplitBracket_zero : torusSplitBracket (0 : ι₁ ⊕ ι₂ → ℤ) = 1 := by simp

theorem torusSplitBracket_neg (k : ι₁ ⊕ ι₂ → ℤ) :
    torusSplitBracket (-k) = torusSplitBracket k := by simp

theorem one_le_torusSplitBracket (k : ι₁ ⊕ ι₂ → ℤ) : 1 ≤ torusSplitBracket k := le_max_left _ _

theorem torusSplitBracket_pos (k : ι₁ ⊕ ι₂ → ℤ) : 0 < torusSplitBracket k :=
  zero_lt_one.trans_le (one_le_torusSplitBracket k)

theorem torusSplitBracket_rpow_pos (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) : 0 < torusSplitBracket k ^ s :=
  Real.rpow_pos_of_pos (torusSplitBracket_pos k) s

theorem torusSplitBracket_rpow_nonneg (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    0 ≤ torusSplitBracket k ^ s :=
  (torusSplitBracket_rpow_pos s k).le

theorem one_le_torusSplitBracket_rpow {s : ℝ} (hs : 0 ≤ s) (k : ι₁ ⊕ ι₂ → ℤ) :
    1 ≤ torusSplitBracket k ^ s := Real.one_le_rpow (one_le_torusSplitBracket k) hs

theorem torusSplitBracket_rpow_le_rpow {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (k : ι₁ ⊕ ι₂ → ℤ) :
    torusSplitBracket k ^ s₁ ≤ torusSplitBracket k ^ s₂ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_torusSplitBracket k) h

theorem torusSplitBracket_rpow_add (s₁ s₂ : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    torusSplitBracket k ^ (s₁ + s₂) =
      torusSplitBracket k ^ s₁ * torusSplitBracket k ^ s₂ :=
  Real.rpow_add (torusSplitBracket_pos k) s₁ s₂

theorem torusSplitBracket_rpow_neg (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    torusSplitBracket k ^ (-s) = (torusSplitBracket k ^ s)⁻¹ :=
  Real.rpow_neg (torusSplitBracket_pos k).le s

/-- Subadditivity `torusSplitBracket (k₁ + k₂) ≤ torusSplitBracket k₁ + torusSplitBracket k₂`. -/
theorem torusSplitBracket_add_le (k₁ k₂ : ι₁ ⊕ ι₂ → ℤ) :
    torusSplitBracket (k₁ + k₂) ≤ torusSplitBracket k₁ + torusSplitBracket k₂ := by
  have h1 := one_le_torusSplitBracket k₁; have h2 := one_le_torusSplitBracket k₂
  refine max_le (by linarith) (max_le ?_ ?_)
  · exact (sum_abs_add_le (k₁ ∘ Sum.inl) (k₂ ∘ Sum.inl)).trans (add_le_add
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (sum_abs_add_le (k₁ ∘ Sum.inr) (k₂ ∘ Sum.inr)).trans (add_le_add
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Peetre power inequality** for `torusSplitBracket`. -/
theorem torusSplitBracket_add_rpow_le {r : ℝ} (hr : 0 ≤ r) (k₁ k₂ : ι₁ ⊕ ι₂ → ℤ) :
    torusSplitBracket (k₁ + k₂) ^ r ≤
      2 ^ r * (torusSplitBracket k₁ ^ r + torusSplitBracket k₂ ^ r) :=
  subadd_rpow_le (torusSplitBracket_pos _).le (torusSplitBracket_pos _).le
    (torusSplitBracket_pos _).le (torusSplitBracket_add_le k₁ k₂) hr

/-- Comparison `torusBracketSq k ≤ 3 * torusSplitBracket k ^ 2`. -/
theorem torusBracketSq_le_three_mul_torusSplitBracket_sq (k : ι₁ ⊕ ι₂ → ℤ) :
    torusBracketSq k ≤ 3 * torusSplitBracket k ^ 2 := by
  rw [torusBracketSq_apply, Fintype.sum_sum_type]
  have h1 : (1 : ℝ) ≤ torusSplitBracket k ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one (one_le_torusSplitBracket k) 2
  have hL : ∑ i : ι₁, (k (Sum.inl i) : ℝ) ^ 2 ≤ torusSplitBracket k ^ 2 :=
    (sum_sq_le_sq_sum (k ∘ Sum.inl)).trans (pow_le_pow_left₀ (Finset.sum_nonneg
      fun _ _ ↦ abs_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) 2)
  have hR : ∑ j : ι₂, (k (Sum.inr j) : ℝ) ^ 2 ≤ torusSplitBracket k ^ 2 :=
    (sum_sq_le_sq_sum (k ∘ Sum.inr)).trans (pow_le_pow_left₀ (Finset.sum_nonneg
      fun _ _ ↦ abs_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2)
  linarith

/-- Comparison `torusSplitBracket k ≤ max 1 (max √(card ι₁) √(card ι₂)) * √(torusBracketSq k)`. -/
theorem torusSplitBracket_le_mul_sqrt_torusBracketSq (k : ι₁ ⊕ ι₂ → ℤ) : torusSplitBracket k ≤
    max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂))) *
      Real.sqrt (torusBracketSq k) := by
  have hLs : ∑ i : ι₁, (k (Sum.inl i) : ℝ) ^ 2 ≤ torusBracketSq k := by
    rw [torusBracketSq_apply, Fintype.sum_sum_type]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (j : ι₂) _ ↦ sq_nonneg (k (Sum.inr j) : ℝ)]
  have hRs : ∑ j : ι₂, (k (Sum.inr j) : ℝ) ^ 2 ≤ torusBracketSq k := by
    rw [torusBracketSq_apply, Fintype.sum_sum_type]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (i : ι₁) _ ↦ sq_nonneg (k (Sum.inl i) : ℝ)]
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (by simpa using Real.sqrt_le_sqrt (one_le_torusBracketSq k))) (max_le ?_ ?_)
  · exact (sum_abs_le_sqrt_card_sum_sq (k ∘ Sum.inl)).trans (mul_le_mul
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_le_sqrt hLs)
      (Real.sqrt_nonneg _) (by positivity))
  · exact (sum_abs_le_sqrt_card_sum_sq (k ∘ Sum.inr)).trans (mul_le_mul
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_le_sqrt hRs)
      (Real.sqrt_nonneg _) (by positivity))

/-- Lattice summability of `torusSplitBracket k ^ (-r)` when `card ι₁ + card ι₂ < r`. -/
theorem summable_torusSplitBracket_rpow_neg {r : ℝ}
    (hr : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) < r) :
    Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ torusSplitBracket k ^ (-r) := by
  have hr0 : 0 ≤ r / 2 := by
    have : (0 : ℝ) ≤ Fintype.card ι₁ + Fintype.card ι₂ := by positivity
    linarith
  refine Summable.of_nonneg_of_le (fun k ↦ torusSplitBracket_rpow_nonneg _ k) (fun k ↦ ?_)
    ((summable_torusBracketSq_rpow_neg (d := ι₁ ⊕ ι₂) (r := r / 2)
      (by rw [Fintype.card_sum, Nat.cast_add]; linarith)).mul_left ((3 : ℝ) ^ (r / 2)))
  have hle := Real.rpow_le_rpow_of_nonpos (torusBracketSq_pos k)
    (torusBracketSq_le_three_mul_torusSplitBracket_sq k) (neg_nonpos.2 hr0)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (torusSplitBracket k) 2,
    ← Real.rpow_mul (torusSplitBracket_pos k).le,
    show ((2 : ℕ) : ℝ) * -(r / 2) = -r by ring] at hle
  have h3 : (3 : ℝ) ^ (r / 2) * (3 : ℝ) ^ (-(r / 2)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc torusSplitBracket k ^ (-r)
      = (3 : ℝ) ^ (r / 2) * ((3 : ℝ) ^ (-(r / 2)) * torusSplitBracket k ^ (-r)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ (3 : ℝ) ^ (r / 2) * torusBracketSq k ^ (-(r / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)

/-- Lattice summability of `torusSplitBracket k ^ (-2 * s₀)` for `(card ι₁ + card ι₂) / 2 < s₀`. -/
theorem summable_torusSplitBracket_rpow_neg_two_mul {s₀ : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) :
    Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ torusSplitBracket k ^ (-2 * s₀) := by
  simpa only [neg_mul] using summable_torusSplitBracket_rpow_neg (ι₁ := ι₁) (ι₂ := ι₂)
    (r := 2 * s₀) (by linarith)

end SplitBracket

/-! ### 2. Tame Sequence Convolution Algebra -/

section SequenceConvolution

private theorem rpow_two_mul_sq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]; ring_nf

private theorem summable_weighted_sq_iff {κ : Type*} {w a : κ → ℝ} (hw : ∀ k, 0 < w k)
    (r : ℝ) :
    Summable (fun k ↦ (w k ^ r * a k) ^ 2) ↔ Summable (fun k ↦ w k ^ (2 * r) * a k ^ 2) := by
  simp_rw [mul_pow, fun k ↦ rpow_two_mul_sq (hw k).le r]

private theorem l1_sq_le_of_weighted_l2 {κ : Type*} {w a : κ → ℝ} {s₀ : ℝ}
    (hw1 : ∀ k, 1 ≤ w k) (ha0 : ∀ k, 0 ≤ a k)
    (hw : Summable fun k ↦ w k ^ (-2 * s₀)) (ha : Summable fun k ↦ w k ^ (2 * s₀) * a k ^ 2) :
    Summable a ∧
      (∑' k, a k) ^ 2 ≤ (∑' k, w k ^ (-2 * s₀)) * ∑' k, w k ^ (2 * s₀) * a k ^ 2 := by
  have hwpos (k : κ) : 0 < w k := zero_lt_one.trans_le (hw1 k)
  have hu2 : Summable fun k ↦ (w k ^ (-s₀)) ^ 2 :=
    hw.congr fun k ↦ by rw [rpow_two_mul_sq (hwpos k).le]; ring_nf
  have hv2 := (summable_weighted_sq_iff hwpos s₀).2 ha
  have hbound (S : Finset κ) : ∑ k ∈ S, a k ≤
      Real.sqrt (∑' k, w k ^ (-2 * s₀)) * Real.sqrt (∑' k, w k ^ (2 * s₀) * a k ^ 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun k ↦ w k ^ (-s₀)) fun k ↦ w k ^ s₀ * a k
    simp_rw [fun k ↦ show w k ^ (-s₀) * (w k ^ s₀ * a k) = a k by
      rw [← mul_assoc, ← Real.rpow_add (hwpos k), neg_add_cancel, Real.rpow_zero, one_mul]] at hcs
    exact hcs.trans (mul_le_mul
      (Real.sqrt_le_sqrt ((hu2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (tsum_congr fun k ↦
        by rw [rpow_two_mul_sq (hwpos k).le]; ring_nf)))
      (Real.sqrt_le_sqrt ((hv2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (tsum_congr fun k ↦
        by rw [mul_pow, rpow_two_mul_sq (hwpos k).le]))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨summable_of_sum_le ha0 hbound, ?_⟩
  have hsq := pow_le_pow_left₀ (tsum_nonneg ha0) (Real.tsum_le_of_sum_le ha0 hbound) 2
  rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun k ↦ Real.rpow_nonneg (hwpos k).le _),
    Real.sq_sqrt (tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _)
      (sq_nonneg _))] at hsq

variable {κ : Type*} [AddCommGroup κ]

/-- Discrete convolution `(a * b)(k) = ∑' m, a m * b (k - m)` on `κ → ℂ`. -/
def seqConv (a b : κ → ℂ) (k : κ) : ℂ := ∑' m : κ, a m * b (k - m)

theorem seqConv_def (a b : κ → ℂ) : seqConv a b = fun k ↦ ∑' m : κ, a m * b (k - m) := by rfl

@[simp, grind =] theorem seqConv_apply (a b : κ → ℂ) (k : κ) :
    seqConv a b k = ∑' m : κ, a m * b (k - m) := by rfl

/-- Nonnegative real discrete convolution `(a * b)(k) = ∑' m, a m * b (k - m)` on `κ → ℝ`. -/
def nnSeqConv (a b : κ → ℝ) (k : κ) : ℝ := ∑' m : κ, a m * b (k - m)

theorem nnSeqConv_def (a b : κ → ℝ) :
    nnSeqConv a b = fun k ↦ ∑' m : κ, a m * b (k - m) := by rfl

@[simp, grind =] theorem nnSeqConv_apply (a b : κ → ℝ) (k : κ) :
    nnSeqConv a b k = ∑' m : κ, a m * b (k - m) := by rfl

theorem nnSeqConv_comm (a b : κ → ℝ) (k : κ) : nnSeqConv a b k = nnSeqConv b a k := by
  simp only [nnSeqConv_apply]; rw [← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [mul_comm]

theorem nnSeqConv_nonneg {a b : κ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ n, 0 ≤ b n) (k : κ) :
    0 ≤ nnSeqConv a b k := tsum_nonneg fun m ↦ mul_nonneg (ha m) (hb (k - m))

/-- Summability of convolution terms for `ℓ¹ * ℓ²`. -/
theorem summable_mul_sub_of_l1_l2 {a b : κ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable fun n ↦ b n ^ 2) (k : κ) :
    Summable fun m ↦ a m * b (k - m) := by
  have hb2 : Summable fun m ↦ b (k - m) ^ 2 := (Equiv.subLeft k).summable_iff.2 hb
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha0 m) (hb0 _)) (fun m ↦ ?_)
    (ha.add (hb2.mul_left (∑' m', a m')))
  calc a m * b (k - m) ≤ a m * (1 + b (k - m) ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b (k - m) - 1)]) (ha0 m)
    _ ≤ a m + (∑' m', a m') * b (k - m) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right (ha.le_tsum m fun _ _ ↦ ha0 _)
          (sq_nonneg (b (k - m)))]

private theorem sum_nnSeqConv_sq_le {a b : κ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable fun n ↦ b n ^ 2) (S : Finset κ) :
    ∑ k ∈ S, nnSeqConv a b k ^ 2 ≤ (∑' m, a m) ^ 2 * ∑' n, b n ^ 2 := by
  classical
  have hsum_ab2 (k : κ) : Summable fun m ↦ a m * b (k - m) ^ 2 :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha0 m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right (ha.le_tsum m fun _ _ ↦ ha0 _) (sq_nonneg _))
      (((Equiv.subLeft k).summable_iff.2 hb).mul_left (∑' m', a m'))
  have hpt (k : κ) : nnSeqConv a b k ^ 2 ≤ (∑' m, a m) * ∑' m, a m * b (k - m) ^ 2 := by
    have hfin (T : Finset κ) : ∑ m ∈ T, a m * b (k - m) ≤
        Real.sqrt (∑' m, a m) * Real.sqrt (∑' m, a m * b (k - m) ^ 2) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt T (fun m ↦ Real.sqrt (a m))
        fun m ↦ Real.sqrt (a m) * b (k - m)
      simp_rw [← mul_assoc, Real.mul_self_sqrt (ha0 _), mul_pow, Real.sq_sqrt (ha0 _)] at hcs
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum T fun _ _ ↦ ha0 _))
        (Real.sqrt_le_sqrt ((hsum_ab2 k).sum_le_tsum T
          fun _ _ ↦ mul_nonneg (ha0 _) (sq_nonneg _)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (nnSeqConv_nonneg ha0 hb0 k)
      (Real.tsum_le_of_sum_le (fun m ↦ mul_nonneg (ha0 m) (hb0 _)) hfin) 2
    rwa [mul_pow, Real.sq_sqrt (tsum_nonneg ha0),
      Real.sq_sqrt (tsum_nonneg fun m ↦ mul_nonneg (ha0 m) (sq_nonneg _))] at hsq
  have hsum_in (m : κ) : ∑ k ∈ S, b (k - m) ^ 2 ≤ ∑' n, b n ^ 2 := by
    rw [← Finset.sum_image (f := fun n ↦ b n ^ 2) fun _ _ _ _ h ↦ sub_left_inj.1 h]
    exact hb.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  calc ∑ k ∈ S, nnSeqConv a b k ^ 2
      ≤ ∑ k ∈ S, (∑' m, a m) * ∑' m, a m * b (k - m) ^ 2 := Finset.sum_le_sum fun k _ ↦ hpt k
    _ = (∑' m, a m) * ∑' m, a m * ∑ k ∈ S, b (k - m) ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun k _ ↦ hsum_ab2 k]
        exact congrArg _ (tsum_congr fun m ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ (∑' m, a m) * ∑' m, a m * ∑' n, b n ^ 2 :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_left (hsum_in m) (ha0 m))
          (Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha0 m) (Finset.sum_nonneg
            fun _ _ ↦ sq_nonneg _)) (fun m ↦ mul_le_mul_of_nonneg_left (hsum_in m) (ha0 m))
            (ha.mul_right _)) (ha.mul_right _)) (tsum_nonneg ha0)
    _ = _ := by rw [tsum_mul_right]; ring

/-- **Young's $\ell^1 * \ell^2 \to \ell^2$ summability**. -/
theorem summable_nnSeqConv_sq {a b : κ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable fun n ↦ b n ^ 2) :
    Summable fun k ↦ nnSeqConv a b k ^ 2 :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_nnSeqConv_sq_le ha0 hb0 ha hb)

/-- **Young's $\ell^1 * \ell^2 \to \ell^2$ inequality**. -/
theorem tsum_nnSeqConv_sq_le {a b : κ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable fun n ↦ b n ^ 2) :
    ∑' k, nnSeqConv a b k ^ 2 ≤ (∑' m, a m) ^ 2 * ∑' n, b n ^ 2 :=
  Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (sum_nnSeqConv_sq_le ha0 hb0 ha hb)

private theorem tame_seqConv_aux {w a b : κ → ℝ} {s₀ s : ℝ}
    (hw1 : ∀ k, 1 ≤ w k) (hw_add : ∀ k₁ k₂, w (k₁ + k₂) ≤ w k₁ + w k₂)
    (hs₀ : 0 ≤ s₀) (hss : s₀ ≤ s) (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (hw : Summable fun k ↦ w k ^ (-2 * s₀)) (ha : Summable fun k ↦ w k ^ (2 * s) * a k ^ 2)
    (hb : Summable fun k ↦ w k ^ (2 * s) * b k ^ 2) :
    Summable (fun k ↦ w k ^ (2 * s) * nnSeqConv a b k ^ 2) ∧
      ∑' k, w k ^ (2 * s) * nnSeqConv a b k ^ 2 ≤ 2 * 2 ^ (2 * s) * (∑' k, w k ^ (-2 * s₀)) *
        ((∑' k, w k ^ (2 * s₀) * a k ^ 2) * (∑' k, w k ^ (2 * s) * b k ^ 2) +
          (∑' k, w k ^ (2 * s) * a k ^ 2) * (∑' k, w k ^ (2 * s₀) * b k ^ 2)) := by
  have hwpos (m : κ) : 0 < w m := zero_lt_one.trans_le (hw1 m)
  have hlow {f : κ → ℝ} (hf : Summable fun k ↦ w k ^ (2 * s) * f k ^ 2) :
      Summable fun k ↦ w k ^ (2 * s₀) * f k ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (hw1 k) (by linarith)) (sq_nonneg _)) hf
  obtain ⟨ha_l1, ha_l1_sq⟩ := l1_sq_le_of_weighted_l2 hw1 ha0 hw (hlow ha)
  obtain ⟨hb_l1, hb_l1_sq⟩ := l1_sq_le_of_weighted_l2 hw1 hb0 hw (hlow hb)
  have hwa2 := (summable_weighted_sq_iff hwpos s).2 ha
  have hwb2 := (summable_weighted_sq_iff hwpos s).2 hb
  have hb_l2 : Summable fun m ↦ b m ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun m ↦ le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (hw1 m) (by linarith))) hb
  have hpt (k : κ) : w k ^ (2 * s) * nnSeqConv a b k ^ 2 ≤ 2 * 2 ^ (2 * s) *
      (nnSeqConv b (fun m ↦ w m ^ s * a m) k ^ 2 +
        nnSeqConv a (fun m ↦ w m ^ s * b m) k ^ 2) := by
    have hs1 := summable_mul_sub_of_l1_l2 ha0 hb0 ha_l1 hb_l2 k
    have hs2 : Summable fun m ↦ (w m ^ s * a m) * b (k - m) :=
      ((Equiv.subLeft k).summable_iff.2 (summable_mul_sub_of_l1_l2 hb0
        (fun m ↦ mul_nonneg (Real.rpow_nonneg (hwpos m).le s) (ha0 m)) hb_l1 hwa2 k)).congr
        fun m ↦ by simp [mul_comm]
    have hs3 := summable_mul_sub_of_l1_l2 ha0
      (fun m ↦ mul_nonneg (Real.rpow_nonneg (hwpos m).le s) (hb0 m)) ha_l1 hwb2 k
    have hts : w k ^ s * nnSeqConv a b k ≤ 2 ^ s *
        (nnSeqConv b (fun m ↦ w m ^ s * a m) k + nnSeqConv a (fun m ↦ w m ^ s * b m) k) := by
      rw [nnSeqConv_apply, ← tsum_mul_left, nnSeqConv_comm b _ k, nnSeqConv_apply,
        nnSeqConv_apply, ← hs2.tsum_add hs3, ← tsum_mul_left]
      exact (hs1.mul_left _).tsum_le_tsum (fun m ↦ by
        have hpe := subadd_rpow_le (hwpos k).le (hwpos m).le (hwpos _).le
          (by simpa only [add_sub_cancel] using hw_add m (k - m)) (hs₀.trans hss)
        calc w k ^ s * (a m * b (k - m)) ≤
              2 ^ s * (w m ^ s + w (k - m) ^ s) * (a m * b (k - m)) :=
                mul_le_mul_of_nonneg_right hpe (mul_nonneg (ha0 m) (hb0 _))
          _ = _ := by ring) ((hs2.add hs3).mul_left _)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (hwpos k).le s)
      (nnSeqConv_nonneg ha0 hb0 k)) hts 2
    rw [mul_pow, rpow_two_mul_sq (hwpos k).le, mul_pow, rpow_two_mul_sq zero_le_two] at hsq
    have hsq2 : (nnSeqConv b (fun m ↦ w m ^ s * a m) k +
        nnSeqConv a (fun m ↦ w m ^ s * b m) k) ^ 2 ≤
        2 * (nnSeqConv b (fun m ↦ w m ^ s * a m) k ^ 2 +
          nnSeqConv a (fun m ↦ w m ^ s * b m) k ^ 2) := by
      nlinarith [sq_nonneg
        (nnSeqConv b (fun m ↦ w m ^ s * a m) k - nnSeqConv a (fun m ↦ w m ^ s * b m) k)]
    exact hsq.trans ((mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by ring))
  have h1 := summable_nnSeqConv_sq hb0 (fun m ↦ mul_nonneg (Real.rpow_nonneg (hwpos m).le s)
    (ha0 m)) hb_l1 hwa2
  have h2 := summable_nnSeqConv_sq ha0 (fun m ↦ mul_nonneg (Real.rpow_nonneg (hwpos m).le s)
    (hb0 m)) ha_l1 hwb2
  have hsum := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _)
    (sq_nonneg _)) hpt ((h1.add h2).mul_left (2 * 2 ^ (2 * s)))
  refine ⟨hsum, ?_⟩
  have hts1 := tsum_nnSeqConv_sq_le hb0 (fun m ↦ mul_nonneg (Real.rpow_nonneg (hwpos m).le s)
    (ha0 m)) hb_l1 hwa2
  have hts2 := tsum_nnSeqConv_sq_le ha0 (fun m ↦ mul_nonneg (Real.rpow_nonneg (hwpos m).le s)
    (hb0 m)) ha_l1 hwb2
  simp_rw [mul_pow, fun m ↦ rpow_two_mul_sq (hwpos m).le s] at hts1 hts2
  have hnn {f : κ → ℝ} : 0 ≤ ∑' k, w k ^ (2 * s) * f k ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (sq_nonneg _)
  calc ∑' k, w k ^ (2 * s) * nnSeqConv a b k ^ 2
      ≤ 2 * 2 ^ (2 * s) * ((∑' k, nnSeqConv b (fun m ↦ w m ^ s * a m) k ^ 2) +
          ∑' k, nnSeqConv a (fun m ↦ w m ^ s * b m) k ^ 2) := by
        rw [← h1.tsum_add h2, ← tsum_mul_left]
        exact hsum.tsum_le_tsum hpt ((h1.add h2).mul_left _)
    _ ≤ 2 * 2 ^ (2 * s) * ((∑' m, b m) ^ 2 * (∑' k, w k ^ (2 * s) * a k ^ 2) +
          (∑' m, a m) ^ 2 * ∑' k, w k ^ (2 * s) * b k ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hts1 hts2) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hb_l1_sq hnn)
          (mul_le_mul_of_nonneg_right ha_l1_sq hnn)) (by positivity)).trans_eq (by ring)

/-- **Tame weighted sequence convolution summability**. -/
theorem summable_weight_mul_nnSeqConv_sq {w a b : κ → ℝ} {s₀ s : ℝ}
    (hw1 : ∀ k, 1 ≤ w k) (hw_add : ∀ k₁ k₂, w (k₁ + k₂) ≤ w k₁ + w k₂) (hs₀ : 0 ≤ s₀)
    (hss : s₀ ≤ s) (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (hw : Summable fun k ↦ w k ^ (-2 * s₀))
    (ha : Summable fun k ↦ w k ^ (2 * s) * a k ^ 2)
    (hb : Summable fun k ↦ w k ^ (2 * s) * b k ^ 2) :
    Summable fun k ↦ w k ^ (2 * s) * nnSeqConv a b k ^ 2 :=
  (tame_seqConv_aux hw1 hw_add hs₀ hss ha0 hb0 hw ha hb).1

/-- **Tame weighted sequence convolution bound**. -/
theorem tsum_weight_mul_nnSeqConv_sq_le {w a b : κ → ℝ} {s₀ s : ℝ}
    (hw1 : ∀ k, 1 ≤ w k) (hw_add : ∀ k₁ k₂, w (k₁ + k₂) ≤ w k₁ + w k₂) (hs₀ : 0 ≤ s₀)
    (hss : s₀ ≤ s) (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (hw : Summable fun k ↦ w k ^ (-2 * s₀))
    (ha : Summable fun k ↦ w k ^ (2 * s) * a k ^ 2)
    (hb : Summable fun k ↦ w k ^ (2 * s) * b k ^ 2) :
    ∑' k, w k ^ (2 * s) * nnSeqConv a b k ^ 2 ≤ 2 * 2 ^ (2 * s) * (∑' k, w k ^ (-2 * s₀)) *
      ((∑' k, w k ^ (2 * s₀) * a k ^ 2) * (∑' k, w k ^ (2 * s) * b k ^ 2) +
        (∑' k, w k ^ (2 * s) * a k ^ 2) * (∑' k, w k ^ (2 * s₀) * b k ^ 2)) :=
  (tame_seqConv_aux hw1 hw_add hs₀ hss ha0 hb0 hw ha hb).2

end SequenceConvolution

end UnitAddTorus
