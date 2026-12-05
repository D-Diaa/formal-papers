module

public import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Positivity

/-!
# Dilation Additive Energy and Probability-Measure Convolution Bounds over Prime Fields

Discrete `L¹`/`L²` norms, additive convolution, set/measure dilations, and probability measures on
`ZMod p`, proving unconditional prime-field dilation additive energy and probability-measure
convolution bounds with explicit saving exponent `bourgainExp = 1 / 6`.

## Main declarations

- `FlatExponentialSum.zmodL1Norm`, `FlatExponentialSum.zmodL2Norm`, `FlatExponentialSum.zmodConv`,
  `FlatExponentialSum.zmodIndicator`, `FlatExponentialSum.zmodDilateSet`,
  `FlatExponentialSum.zmodDilateMeasure`, `FlatExponentialSum.IsZModProbMeasure`.
- `FlatExponentialSum.zmodL2Norm_zmodConv_le_l1_mul_l2`,
  `FlatExponentialSum.zmodL2Norm_zmodConv_le_l2_mul_l1`,
  `FlatExponentialSum.zmodL1Norm_zmodDilateMeasure`,
  `FlatExponentialSum.zmodL2Norm_zmodDilateMeasure`,
  `FlatExponentialSum.zmodL2Norm_zmodConv_zmodIndicator_sq`.
- `FlatExponentialSum.bourgainExp`, `FlatExponentialSum.bourgainExp_pos`,
  `FlatExponentialSum.exists_dilation_addEnergy_sum_bound`.
- `FlatExponentialSum.exists_probMeasure_indicator_conv_l2_bound`,
  `FlatExponentialSum.exists_probMeasure_dilation_conv_l2_bound`,
  `FlatExponentialSum.dilationMeasureEnergy_witness_zmod5`.
-/

@[expose] public section

open scoped Pointwise

namespace FlatExponentialSum

open Finset

/-! ### 1. Discrete Norms, Convolution, and Dilation on `ZMod p` -/

/-- Unnormalized discrete `L¹` norm `∑ x, |f x|` of a real-valued function on `ZMod p`. -/
noncomputable def zmodL1Norm {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := ∑ x : ZMod p, |f x|

/-- Definitional unfolding of `zmodL1Norm`. -/
lemma zmodL1Norm_def {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : zmodL1Norm f = ∑ x : ZMod p, |f x| := rfl

/-- Unnormalized discrete `L²` norm `√(∑ x, (f x) ^ 2)` of a real-valued function on `ZMod p`. -/
noncomputable def zmodL2Norm {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := √(∑ x : ZMod p, (f x) ^ 2)

/-- Definitional unfolding of `zmodL2Norm`. -/
lemma zmodL2Norm_def {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    zmodL2Norm f = √(∑ x : ZMod p, (f x) ^ 2) := rfl

/-- Discrete additive convolution `(f * g)(x) = ∑ y, f y * g (x - y)` on `ZMod p`. -/
noncomputable def zmodConv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  ∑ y : ZMod p, f y * g (x - y)

/-- Definitional unfolding of `zmodConv`. -/
lemma zmodConv_def {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) :
    zmodConv f g x = ∑ y : ZMod p, f y * g (x - y) := rfl

/-- Real-valued `{0, 1}` indicator function of a finset `A ⊆ ZMod p`. -/
def zmodIndicator {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℝ := if x ∈ A then 1 else 0

/-- Definitional unfolding of `zmodIndicator`. -/
lemma zmodIndicator_def {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) :
    zmodIndicator A x = if x ∈ A then 1 else 0 := rfl

/-- Multiplicative dilation `{b * a | a ∈ A}` of a finset `A ⊆ ZMod p` by `b : ZMod p`. -/
def zmodDilateSet {p : ℕ} (b : ZMod p) (A : Finset (ZMod p)) : Finset (ZMod p) := A.image (b * ·)

/-- Definitional unfolding of `zmodDilateSet`. -/
lemma zmodDilateSet_def {p : ℕ} (b : ZMod p) (A : Finset (ZMod p)) :
    zmodDilateSet b A = A.image (b * ·) := rfl

/-- Pushforward dilation `(ρ_b μ)(x) = ∑_{b * y = x} μ(y)` of a function `μ : ZMod p → ℝ`. -/
noncomputable def zmodDilateMeasure {p : ℕ} [NeZero p] (b : ZMod p) (μ : ZMod p → ℝ)
    (x : ZMod p) : ℝ := ∑ y : ZMod p, if b * y = x then μ y else 0

/-- Definitional unfolding of `zmodDilateMeasure`. -/
lemma zmodDilateMeasure_def {p : ℕ} [NeZero p] (b : ZMod p) (μ : ZMod p → ℝ) (x : ZMod p) :
    zmodDilateMeasure b μ x = ∑ y : ZMod p, if b * y = x then μ y else 0 := rfl

/-- A function `μ : ZMod p → ℝ` is a probability measure when it is nonnegative with sum `1`. -/
def IsZModProbMeasure {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x : ZMod p, μ x = 1

/-- Definitional unfolding of `IsZModProbMeasure`. -/
lemma isZModProbMeasure_def {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) :
    IsZModProbMeasure μ ↔ (∀ x, 0 ≤ μ x) ∧ ∑ x : ZMod p, μ x = 1 := Iff.rfl

/-- The `L¹` norm of the zero function on `ZMod p` vanishes. -/
@[simp] lemma zmodL1Norm_zero {p : ℕ} [NeZero p] : zmodL1Norm (0 : ZMod p → ℝ) = 0 := by
  simp [zmodL1Norm_def]

/-- The `L²` norm of the zero function on `ZMod p` vanishes. -/
@[simp] lemma zmodL2Norm_zero {p : ℕ} [NeZero p] : zmodL2Norm (0 : ZMod p → ℝ) = 0 := by
  simp [zmodL2Norm_def]

/-- The indicator function of the empty finset in `ZMod p` vanishes everywhere. -/
@[simp] lemma zmodIndicator_empty {p : ℕ} (x : ZMod p) :
    zmodIndicator (∅ : Finset (ZMod p)) x = 0 := by simp [zmodIndicator_def]

/-- Dilating the empty finset in `ZMod p` yields the empty finset. -/
@[simp] lemma zmodDilateSet_empty {p : ℕ} (b : ZMod p) :
    zmodDilateSet b (∅ : Finset (ZMod p)) = ∅ := by simp [zmodDilateSet_def]

/-- Membership characterization for `zmodDilateSet`. -/
@[simp] lemma mem_zmodDilateSet_iff {p : ℕ} {b : ZMod p} {A : Finset (ZMod p)} {x : ZMod p} :
    x ∈ zmodDilateSet b A ↔ ∃ a ∈ A, b * a = x := by simp [zmodDilateSet_def]

private lemma zmodL1Norm_nonneg {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : 0 ≤ zmodL1Norm f :=
  sum_nonneg fun x _ ↦ abs_nonneg (f x)

/-- Nonnegativity of `zmodL2Norm`. -/
lemma zmodL2Norm_nonneg {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : 0 ≤ zmodL2Norm f :=
  Real.sqrt_nonneg _

private lemma zmodL2Norm_sq {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (zmodL2Norm f) ^ 2 = ∑ x : ZMod p, (f x) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun x _ ↦ sq_nonneg (f x))

private lemma zmodConv_comm {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    zmodConv f g = zmodConv g f := by
  funext x; simp only [zmodConv_def]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ by simp [Equiv.subLeft_apply, mul_comm]

/-- Young's discrete `L¹ * L² → L²` convolution inequality on `ZMod p`. -/
theorem zmodL2Norm_zmodConv_le_l1_mul_l2 {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    zmodL2Norm (zmodConv f g) ≤ zmodL1Norm f * zmodL2Norm g := by
  have hpt : ∀ x : ZMod p, (zmodConv f g x) ^ 2 ≤
      (∑ y : ZMod p, |f y|) * ∑ y : ZMod p, |f y| * (g (x - y)) ^ 2 := fun x ↦ by
    have habs := (abs_sum_le_sum_abs _ _).trans_eq
      (sum_congr rfl fun y (_ : y ∈ univ) ↦ abs_mul (f y) (g (x - y)))
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun y : ZMod p ↦ √|f y|)
      (fun y : ZMod p ↦ √|f y| * |g (x - y)|)
    simp only [← mul_assoc, ← Real.sqrt_mul (abs_nonneg _),
      Real.sqrt_mul_self (abs_nonneg _)] at hcs
    exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)).trans
      (hcs.trans_eq (congrArg₂ (· * ·) (sum_congr rfl fun _ _ ↦ Real.sq_sqrt (abs_nonneg _))
        (sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs])))
  have hinner : (∑ y : ZMod p, ∑ x : ZMod p, |f y| * (g (x - y)) ^ 2) =
      (∑ y : ZMod p, |f y|) * ∑ z : ZMod p, (g z) ^ 2 := by
    rw [sum_mul]; exact sum_congr rfl fun y _ ↦ (mul_sum _ _ _).symm.trans
      (congrArg (|f y| * ·) (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl))
  have hsum : ∑ x : ZMod p, (zmodConv f g x) ^ 2 ≤ (zmodL1Norm f * zmodL2Norm g) ^ 2 :=
    (sum_le_sum fun x _ ↦ hpt x).trans_eq
      (by rw [← mul_sum, sum_comm, hinner, mul_pow, zmodL1Norm_def, zmodL2Norm_sq]; ring)
  rw [zmodL2Norm_def, ← Real.sqrt_sq (mul_nonneg (zmodL1Norm_nonneg f) (zmodL2Norm_nonneg g))]
  exact Real.sqrt_le_sqrt hsum

/-- Symmetric Young `L² * L¹ → L²` convolution inequality on `ZMod p`. -/
theorem zmodL2Norm_zmodConv_le_l2_mul_l1 {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    zmodL2Norm (zmodConv f g) ≤ zmodL2Norm f * zmodL1Norm g := by
  rw [zmodConv_comm, mul_comm]; exact zmodL2Norm_zmodConv_le_l1_mul_l2 g f

private lemma zmodDilateMeasure_apply_of_ne_zero {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ≠ 0) (μ : ZMod p → ℝ) (x : ZMod p) : zmodDilateMeasure b μ x = μ (b⁻¹ * x) := by
  have heq : ∀ y : ZMod p, (b * y = x) ↔ (y = b⁻¹ * x) := fun y ↦
    ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ hb], fun h ↦ by rw [h, mul_inv_cancel_left₀ hb]⟩
  simp [zmodDilateMeasure_def, heq]

/-- Nonzero dilation preserves `zmodL1Norm` over `ZMod p` for prime `p`. -/
theorem zmodL1Norm_zmodDilateMeasure {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0)
    (μ : ZMod p → ℝ) : zmodL1Norm (zmodDilateMeasure b μ) = zmodL1Norm μ := by
  simp only [zmodL1Norm_def, zmodDilateMeasure_apply_of_ne_zero hb]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ b⁻¹ (inv_ne_zero hb)) _ _ fun _ ↦ rfl

/-- Nonzero dilation preserves `zmodL2Norm` over `ZMod p` for prime `p`. -/
theorem zmodL2Norm_zmodDilateMeasure {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0)
    (μ : ZMod p → ℝ) : zmodL2Norm (zmodDilateMeasure b μ) = zmodL2Norm μ := by
  simp only [zmodL2Norm_def, zmodDilateMeasure_apply_of_ne_zero hb]
  exact congrArg Real.sqrt (Fintype.sum_equiv (Equiv.mulLeft₀ b⁻¹ (inv_ne_zero hb)) _ _ fun _ ↦ rfl)

/-- The squared `L²` norm of the convolution of two indicator functions on `ZMod p` equals their
additive energy `Finset.addEnergy A B`. -/
theorem zmodL2Norm_zmodConv_zmodIndicator_sq {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) :
    (zmodL2Norm (zmodConv (zmodIndicator A) (zmodIndicator B))) ^ 2 =
      (Finset.addEnergy A B : ℝ) := by
  rw [zmodL2Norm_sq, Finset.addEnergy_eq_sum_sq, Nat.cast_sum]; refine sum_congr rfl fun x _ ↦ ?_
  have hbij : #((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 = x) = #(A.filter fun a ↦ x - a ∈ B) :=
    card_bij (fun ab _ ↦ ab.1) (fun ab h ↦ mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1,
        by rw [← (mem_filter.mp h).2, add_sub_cancel_left]
           exact (mem_product.mp (mem_filter.mp h).1).2⟩)
      (fun _ hu _ hv hf ↦ Prod.ext hf ((eq_sub_of_add_eq' (mem_filter.mp hu).2).trans
        (by rw [hf, eq_sub_of_add_eq' (mem_filter.mp hv).2])))
      fun a ha ↦ ⟨(a, x - a), mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp ha),
        add_sub_cancel _ _⟩, rfl⟩
  have hconv : zmodConv (zmodIndicator A) (zmodIndicator B) x =
      (#((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 = x) : ℝ) := by
    rw [hbij, card_filter, Nat.cast_sum, zmodConv_def, ← sum_subset (subset_univ A)]
    · exact sum_congr rfl fun a ha ↦ by simp [zmodIndicator_def, ha]
    · intro y _ hyA; simp [zmodIndicator_def, hyA]
  rw [hconv, Nat.cast_pow]

/-! ### 2. Prime-Field Dilation Energy Bound with Explicit Exponent `1 / 6` -/

/-- Explicit prime-field dilation additive energy saving exponent `1 / 6`. -/
noncomputable def bourgainExp : ℝ := 1 / 6

/-- Definitional unfolding of `bourgainExp`. -/
lemma bourgainExp_def : bourgainExp = 1 / 6 := rfl

/-- The explicit saving exponent `bourgainExp` is strictly positive. -/
lemma bourgainExp_pos : 0 < bourgainExp := by rw [bourgainExp_def]; norm_num

private lemma rpow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {a b : ℝ} (c : ℝ) (hab : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, hab]

private lemma pow_mul_rpow_eq {x : ℝ} (hx : 0 < x) (n : ℕ) {b : ℝ} (c : ℝ)
    (hnb : (n : ℝ) + b = c) : x ^ n * x ^ b = x ^ c := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_add hx, hnb]

private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (a c : ℝ) (h : a * 2 = c) :
    (x ^ a) ^ 2 = x ^ c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; push_cast; rw [h]

private lemma div_rpow_neg_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : ℝ) :
    (x / y) ^ (-r) = y ^ r * x ^ (-r) := by
  rw [div_eq_mul_inv, Real.mul_rpow hx.le (inv_nonneg.mpr hy.le), Real.inv_rpow hy.le,
    ← Real.rpow_neg hy.le, neg_neg, mul_comm]

private lemma sum_le_of_subset_card_le {α : Type*} {m : ℕ} (hm : 0 < m) (f : α → ℝ) {u v : ℝ}
    (S : Finset α) (hsub : ∀ T ⊆ S, #T ≤ m → ∑ x ∈ T, f x ≤ u * (#T : ℝ) + v) :
    ∑ x ∈ S, f x ≤ u * (#S : ℝ) + ((#S / m + 1 : ℕ) : ℝ) * v := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hn; by_cases hlt : #S < m
    · rw [Nat.div_eq_of_lt hlt, zero_add, Nat.cast_one, one_mul]; exact hsub S Subset.rfl hlt.le
    · obtain ⟨T, hTS, hTm⟩ := exists_subset_card_eq (not_lt.mp hlt)
      have hcs : #(S \ T) = #S - m := by rw [card_sdiff_of_subset hTS, hTm]
      have hdiv : #S / m = #(S \ T) / m + 1 := by
        rw [show #S = #(S \ T) + m by omega, Nat.add_div_right _ hm]
      have hih := ih #(S \ T) (by omega) (S \ T)
        (fun R hR hRm ↦ hsub R (hR.trans sdiff_subset) hRm) rfl
      have hcast : (#S : ℝ) = (#(S \ T) : ℝ) + (#T : ℝ) := by
        exact_mod_cast (card_sdiff_add_card_eq_card hTS).symm
      rw [← sum_sdiff hTS, hcast, hdiv]; push_cast at hih ⊢; linarith [hsub T hTS hTm.le]

private def diffMult {p : ℕ} (A : Finset (ZMod p)) (d : ZMod p) : ℕ := #(A.filter fun y ↦ y + d ∈ A)

private lemma diffMult_def {p : ℕ} (A : Finset (ZMod p)) (d : ZMod p) :
    diffMult A d = #(A.filter fun y ↦ y + d ∈ A) := rfl

private lemma diffMult_zero {p : ℕ} (A : Finset (ZMod p)) : diffMult A 0 = #A := by
  simp [diffMult_def]

private lemma diffMult_le_card {p : ℕ} (A : Finset (ZMod p)) (d : ZMod p) : diffMult A d ≤ #A :=
  card_filter_le _ _

private lemma sum_diffMult_eq_card_sq {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ∑ d : ZMod p, diffMult A d = #A ^ 2 := by
  simp_rw [diffMult_def, card_filter]; rw [sum_comm]
  have hrow : ∀ y : ZMod p, (∑ d : ZMod p, if y + d ∈ A then 1 else 0) = #A := fun y ↦
    (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ ↦ rfl).trans
      (by rw [sum_ite_mem univ A fun _ ↦ 1, univ_inter, sum_const, smul_eq_mul, mul_one])
  rw [sum_congr rfl fun y _ ↦ hrow y, sum_const, smul_eq_mul, sq]

private lemma sum_diffMult_sq_le_card_cube {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ∑ d : ZMod p, (diffMult A d) ^ 2 ≤ #A ^ 3 :=
  (sum_congr rfl fun _ _ ↦ sq _).trans_le
    ((sum_le_sum fun d _ ↦ Nat.mul_le_mul_right _ (diffMult_le_card A d)).trans_eq
      (by rw [← mul_sum, sum_diffMult_eq_card_sq]; ring))

private lemma diffMult_zmodDilateSet {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {b : ZMod p}
    (hb : b ≠ 0) (d : ZMod p) : diffMult (zmodDilateSet b A) d = diffMult A (b⁻¹ * d) := by
  simp only [diffMult_def, card_filter, zmodDilateSet_def]
  rw [sum_image fun _ _ _ _ h ↦ mul_right_injective₀ hb h]; refine sum_congr rfl fun y _ ↦ ?_
  have hiff : b * y + d ∈ A.image (b * ·) ↔ y + b⁻¹ * d ∈ A :=
    ⟨fun h ↦ by rcases mem_image.mp h with ⟨a, ha, hba⟩
                rwa [← inv_mul_cancel_left₀ hb a, hba, mul_add, inv_mul_cancel_left₀ hb] at ha,
     fun h ↦ mem_image.mpr ⟨y + b⁻¹ * d, h, by rw [mul_add, mul_inv_cancel_left₀ hb]⟩⟩
  simp [hiff]

private lemma addEnergy_eq_sum_diffMult_mul {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) :
    Finset.addEnergy A B = ∑ d : ZMod p, diffMult A d * diffMult B d := by
  have heq_pair : ∀ (d : ZMod p) (S : Finset (ZMod p)),
      #((S ×ˢ S).filter fun xy : ZMod p × ZMod p ↦ xy.1 - xy.2 = d) = diffMult S d := fun d S ↦
    card_bij (fun xy _ ↦ xy.2) (fun xy h ↦ mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp h).1).2,
        by rw [← (mem_filter.mp h).2, add_sub_cancel]
           exact (mem_product.mp (mem_filter.mp h).1).1⟩)
      (fun _ h₁ _ h₂ hf ↦ Prod.ext
        (by linear_combination (mem_filter.mp h₁).2 - (mem_filter.mp h₂).2 + hf) hf)
      fun y hy ↦ ⟨(y + d, y), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hy).2,
        (mem_filter.mp hy).1⟩, add_sub_cancel_left y d⟩, rfl⟩
  rw [Finset.addEnergy, ← (sum_card_fiberwise_eq_card_filter
    (((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun x : (ZMod p × ZMod p) × (ZMod p × ZMod p) ↦
      x.1.1 + x.2.1 = x.1.2 + x.2.2) univ (fun x ↦ x.1.1 - x.1.2)).trans
    (congrArg card (filter_true_of_mem fun _ _ ↦ mem_univ _))]
  refine sum_congr rfl fun d _ ↦ ?_
  have hswap : #((B ×ˢ B).filter fun uv : ZMod p × ZMod p ↦ uv.2 - uv.1 = d) = diffMult B d :=
    (card_bij (fun uv _ ↦ uv.swap) (fun uv h ↦ mem_filter.mpr ⟨mem_product.mpr
        (mem_product.mp (mem_filter.mp h).1).symm, (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) fun uv h ↦ ⟨uv.swap, mem_filter.mpr ⟨mem_product.mpr
        (mem_product.mp (mem_filter.mp h).1).symm, (mem_filter.mp h).2⟩, Prod.swap_swap uv⟩).trans
      (heq_pair d B)
  rw [← hswap, ← heq_pair d A, ← card_product]; refine congrArg card (ext fun ⟨xy, uv⟩ ↦ ?_)
  simp only [mem_filter, mem_product, and_assoc]
  exact ⟨fun ⟨hx, hy, hu, hv, h1, h2⟩ ↦ ⟨hx, hy, h2, hu, hv, by linear_combination -h1 + h2⟩,
    fun ⟨hx, hy, h1, hu, hv, h2⟩ ↦ ⟨hx, hy, hu, hv, by linear_combination h1 - h2, h1⟩⟩

private def dilateQuadCount {p : ℕ} (A B : Finset (ZMod p)) (d : ZMod p) : ℕ :=
  ∑ b ∈ B, diffMult A (b⁻¹ * d)

private lemma dilateQuadCount_def {p : ℕ} (A B : Finset (ZMod p)) (d : ZMod p) :
    dilateQuadCount A B d = ∑ b ∈ B, diffMult A (b⁻¹ * d) := rfl

private lemma sum_addEnergy_dilate_eq_sum_mul {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (h0B : (0 : ZMod p) ∉ B) :
    ∑ b ∈ B, Finset.addEnergy A (zmodDilateSet b A) =
      ∑ d : ZMod p, diffMult A d * dilateQuadCount A B d := by
  have hper_b : ∀ b ∈ B, Finset.addEnergy A (zmodDilateSet b A) =
      ∑ d : ZMod p, diffMult A d * diffMult A (b⁻¹ * d) := fun b hb ↦ by
    rw [addEnergy_eq_sum_diffMult_mul]
    exact sum_congr rfl fun d _ ↦ by rw [diffMult_zmodDilateSet A (ne_of_mem_of_not_mem hb h0B)]
  rw [sum_congr rfl hper_b, sum_comm]; exact sum_congr rfl fun d _ ↦ by
    rw [← mul_sum, dilateQuadCount_def]

private lemma dilateQuadCount_zero_and_sum {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (h0B : (0 : ZMod p) ∉ B) :
    dilateQuadCount A B 0 = #B * #A ∧ ∑ d : ZMod p, dilateQuadCount A B d = #B * #A ^ 2 := by
  refine ⟨by simp [dilateQuadCount_def, diffMult_zero], ?_⟩
  simp_rw [dilateQuadCount_def]; rw [sum_comm]
  have hfib : ∀ b ∈ B, (∑ d : ZMod p, diffMult A (b⁻¹ * d)) = #A ^ 2 := fun b hb ↦
    (Fintype.sum_equiv (Equiv.mulLeft₀ b⁻¹ (inv_ne_zero (ne_of_mem_of_not_mem hb h0B)))
      _ _ fun _ ↦ rfl).trans (sum_diffMult_eq_card_sq A)
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

private def dilateLines {p : ℕ} (A B : Finset (ZMod p)) :
    Finset (FiniteFieldIncidence.AffineLine (ZMod p)) :=
  (B ×ˢ A).image fun ba ↦ FiniteFieldIncidence.AffineLine.nonVertical ba.1⁻¹ ba.2

private lemma dilateLines_def {p : ℕ} (A B : Finset (ZMod p)) : dilateLines A B =
    (B ×ˢ A).image fun ba ↦ FiniteFieldIncidence.AffineLine.nonVertical ba.1⁻¹ ba.2 := rfl

private lemma card_dilateLines {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)) :
    #(dilateLines A B) = #B * #A := by
  rw [dilateLines_def, card_image_of_injective, card_product]
  intro u v h; injection h with h1 h2; exact Prod.ext (inv_injective h1) h2

private lemma sum_dilateQuadCount_subset_eq_incidences {p : ℕ} [Fact p.Prime]
    (A B D : Finset (ZMod p)) : ∑ d ∈ D, dilateQuadCount A B d =
      FiniteFieldIncidence.pointLineIncidences (D ×ˢ A) (dilateLines A B) := by
  rw [FiniteFieldIncidence.pointLineIncidences_def, dilateLines_def, sum_image]
  · rw [sum_product]; simp_rw [dilateQuadCount_def]; rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    have hline : ∀ a₄ ∈ A, #((D ×ˢ A) ∩ FiniteFieldIncidence.lineFinset (.nonVertical b⁻¹ a₄)) =
        #(D.filter fun d ↦ a₄ + b⁻¹ * d ∈ A) := fun a₄ _ ↦
      card_bij (fun pt _ ↦ pt.1) (fun pt hpt ↦ by
          rcases mem_inter.mp hpt with ⟨hp, hm⟩
          rw [FiniteFieldIncidence.mem_lineFinset_iff,
            FiniteFieldIncidence.AffineLine.mem_nonVertical, add_comm] at hm
          exact mem_filter.mpr ⟨(mem_product.mp hp).1, hm ▸ (mem_product.mp hp).2⟩)
        (fun _ h₁ _ h₂ hf ↦ Prod.ext hf (by
          have hm₁ := (FiniteFieldIncidence.AffineLine.mem_nonVertical _ _ _).mp
            (FiniteFieldIncidence.mem_lineFinset_iff.mp (mem_inter.mp h₁).2)
          have hm₂ := (FiniteFieldIncidence.AffineLine.mem_nonVertical _ _ _).mp
            (FiniteFieldIncidence.mem_lineFinset_iff.mp (mem_inter.mp h₂).2)
          rw [hm₁, hm₂, hf]))
        fun d hd ↦ ⟨(d, b⁻¹ * d + a₄), mem_inter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hd).1,
          add_comm a₄ _ ▸ (mem_filter.mp hd).2⟩, FiniteFieldIncidence.mem_lineFinset_iff.mpr
            ((FiniteFieldIncidence.AffineLine.mem_nonVertical _ _ _).mpr rfl)⟩, rfl⟩
    rw [sum_congr rfl hline]; simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun d _ ↦ by rw [← card_filter, diffMult_def]
  · intro u _ v _ h; injection h with h1 h2; exact Prod.ext (inv_injective h1) h2

private lemma exists_dilateQuadCount_subset_bound :
    ∃ C_sdz : ℝ, 0 < C_sdz ∧ ∀ (p : ℕ) [Fact p.Prime] (A B D : Finset (ZMod p)), 0 < #A →
      (∑ d ∈ D, (dilateQuadCount A B d : ℝ)) ≤
        C_sdz * ((#D : ℝ) ^ (3 / 4 : ℝ) * ((#A : ℝ) ^ (5 / 4 : ℝ) * (#B : ℝ) ^ (3 / 4 : ℝ) +
            (#A : ℝ) ^ (7 / 4 : ℝ) * (#B : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) +
          (#D : ℝ) * ((#A : ℝ) + (#A : ℝ) ^ 3 * (#B : ℝ) * (p : ℝ) ^ (-2 : ℝ)) +
          (#A : ℝ) * (#B : ℝ)) := by
  obtain ⟨C₀, hC₀, hSdZ⟩ :=
    FiniteFieldIncidence.exists_const_pointLineIncidences_product_le_zmod_symm (C₀ := 1) zero_le_one
  have hSdZ' : ∀ (p : ℕ) [Fact p.Prime] (D A : Finset (ZMod p))
      (L : Finset (FiniteFieldIncidence.AffineLine (ZMod p))), (#A : ℝ) * (#L : ℝ) ≤ (p : ℝ) ^ 2 →
      (FiniteFieldIncidence.pointLineIncidences (D ×ˢ A) L : ℝ) ≤
        C₀ * ((#D : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (1 / 2 : ℝ) * (#L : ℝ) ^ (3 / 4 : ℝ) +
          (#D : ℝ) * (#A : ℝ) + (#L : ℝ)) := fun p _ D A L hAL ↦ by
    refine (hSdZ p D A L (by rw [one_mul]; exact (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (by positivity)).trans hAL)).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    linarith [mul_le_mul_of_nonneg_right (min_le_left
      ((#D : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (1 / 2 : ℝ))
      ((#D : ℝ) ^ (1 / 2 : ℝ) * (#A : ℝ) ^ (3 / 4 : ℝ)))
      (show 0 ≤ (#L : ℝ) ^ (3 / 4 : ℝ) by positivity)]
  refine ⟨3 * C₀, by positivity, fun p _ A B D hApos_nat ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  set a : ℝ := (#A : ℝ); set b : ℝ := (#B : ℝ); set d : ℝ := (#D : ℝ); set q : ℝ := (p : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hApos_nat; have hq : 0 < q := Nat.cast_pos.mpr hp_prime.pos
  rw [← Nat.cast_sum, sum_dilateQuadCount_subset_eq_incidences A B D]
  by_cases hsmall : a ^ 2 * b ≤ q ^ 2
  · have hLcard : (#(dilateLines A B) : ℝ) = b * a := by
      dsimp only [b, a]; exact_mod_cast card_dilateLines A B
    have h1 := (hSdZ' p D A (dilateLines A B)
      (by dsimp only [a, q] at hsmall; rw [hLcard]; linear_combination hsmall)).trans_eq (by
        rw [hLcard, Real.mul_rpow (by positivity) ha.le,
          show d ^ (3 / 4 : ℝ) * a ^ (1 / 2 : ℝ) * (b ^ (3 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) =
            d ^ (3 / 4 : ℝ) * (a ^ (1 / 2 : ℝ) * a ^ (3 / 4 : ℝ)) * b ^ (3 / 4 : ℝ) by ring,
          rpow_mul_rpow_eq ha (5 / 4) (by norm_num)])
    nlinarith [show 0 ≤ d ^ (3 / 4 : ℝ) * a ^ (5 / 4 : ℝ) * b ^ (3 / 4 : ℝ) + d * a + b * a by
        positivity,
      show 0 ≤ d ^ (3 / 4 : ℝ) * (a ^ (7 / 4 : ℝ) * b * q ^ (-(1 / 2 : ℝ))) by positivity,
      show 0 ≤ d * (a ^ 3 * b * q ^ (-2 : ℝ)) by positivity]
  · push Not at hsmall; let m : ℕ := p ^ 2 / #A
    have hA_le_p : #A ≤ p := (card_le_univ A).trans_eq (ZMod.card p)
    have hm_pos : 0 < m := lt_of_lt_of_le hp_prime.pos
      ((Nat.le_div_iff_mul_le hApos_nat).mpr (by nlinarith))
    have hp2_lt_2mA : p ^ 2 < 2 * m * #A := by
      have hdiv : m * #A + p ^ 2 % #A = p ^ 2 := by rw [mul_comm]; exact Nat.div_add_mod (p ^ 2) #A
      linarith [Nat.mod_lt (p ^ 2) hApos_nat, Nat.le_mul_of_pos_left #A hm_pos]
    have hmR_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmR_le : (m : ℝ) ≤ q ^ 2 * a⁻¹ := (le_mul_inv_iff₀ ha).mpr
      (by dsimp only [a, q]; exact_mod_cast Nat.div_mul_le_self (p ^ 2) #A)
    rw [FiniteFieldIncidence.pointLineIncidences_def, Nat.cast_sum]
    let perChunk : ℝ := C₀ * (d ^ (3 / 4 : ℝ) * a ^ (-(1 / 4 : ℝ)) * q ^ (3 / 2 : ℝ) +
      d * a + q ^ 2 * a⁻¹)
    have hchunk_bd : ∀ T ⊆ dilateLines A B, #T ≤ m →
        (∑ x ∈ T, (#((D ×ˢ A) ∩ FiniteFieldIncidence.lineFinset x) : ℝ)) ≤
          0 * (#T : ℝ) + perChunk := fun T _ hTm ↦ by
      rw [zero_mul, zero_add, ← Nat.cast_sum, ← FiniteFieldIncidence.pointLineIncidences_def]
      have hkc : (#T : ℝ) ≤ q ^ 2 * a⁻¹ := (Nat.cast_le.mpr hTm).trans hmR_le
      have hpow : (#T : ℝ) ^ (3 / 4 : ℝ) ≤ q ^ (3 / 2 : ℝ) * a ^ (-(3 / 4 : ℝ)) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hkc (by norm_num)).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast q 2,
            ← Real.rpow_mul hq.le, ← Real.rpow_neg_one a, ← Real.rpow_mul ha.le]; norm_num)
      refine (hSdZ' p D A T ((mul_le_mul_of_nonneg_left hkc ha.le).trans_eq
        (by dsimp only [a, q]; field_simp [ha.ne']))).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      linarith [(mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ d ^ (3 / 4 : ℝ) * a ^ (1 / 2 : ℝ) by positivity)).trans_eq (by
          rw [show d ^ (3 / 4 : ℝ) * a ^ (1 / 2 : ℝ) * (q ^ (3 / 2 : ℝ) * a ^ (-(3 / 4 : ℝ))) =
            d ^ (3 / 4 : ℝ) * (a ^ (1 / 2 : ℝ) * a ^ (-(3 / 4 : ℝ))) * q ^ (3 / 2 : ℝ) by ring,
            rpow_mul_rpow_eq ha (-(1 / 4)) (by norm_num)])]
    have hR_le : ((#(dilateLines A B) / m + 1 : ℕ) : ℝ) ≤ 3 * a ^ 2 * b * q ^ (-2 : ℝ) := by
      have hdiv : ((#(dilateLines A B) / m : ℕ) : ℝ) ≤ (b * a) / (m : ℝ) :=
        (Nat.cast_div_le (α := ℝ)).trans_eq (by rw [card_dilateLines, Nat.cast_mul])
      have hp2_lt : q ^ 2 < 2 * (m : ℝ) * a := by dsimp only [q, a]; exact_mod_cast hp2_lt_2mA
      have hp2_inv : q ^ (-2 : ℝ) = (q ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le, Real.rpow_natCast]
      have hquot : (b * a) / (m : ℝ) ≤ 2 * a ^ 2 * b * q ^ (-2 : ℝ) := by
        rw [hp2_inv, ← div_eq_mul_inv, div_le_div_iff₀ hmR_pos (by positivity)]
        nlinarith [show 0 ≤ b * a by positivity]
      have hone : 1 ≤ a ^ 2 * b * q ^ (-2 : ℝ) := by
        rw [hp2_inv, le_mul_inv_iff₀ (by positivity), one_mul]; exact hsmall.le
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hprod := ((sum_le_of_subset_card_le hm_pos _ (u := 0) (v := perChunk)
      (dilateLines A B) hchunk_bd).trans_eq (by rw [zero_mul, zero_add])).trans
      ((mul_le_mul_of_nonneg_right hR_le (by positivity)).trans_eq (by
        have hp2_c : q ^ (-2 : ℝ) * q ^ 2 = 1 := by
          rw [← Real.rpow_natCast q 2, rpow_mul_rpow_eq hq 0 (by norm_num), Real.rpow_zero]
        have ha2 : a ^ 2 * a⁻¹ = a := by field_simp [ha.ne']
        calc (3 * a ^ 2 * b * q ^ (-2 : ℝ)) * perChunk
          _ = 3 * C₀ * (d ^ (3 / 4 : ℝ) * (a ^ 2 * a ^ (-(1 / 4 : ℝ))) * b *
                (q ^ (-2 : ℝ) * q ^ (3 / 2 : ℝ)) + d * a ^ 3 * b * q ^ (-2 : ℝ) +
              (a ^ 2 * a⁻¹) * b * (q ^ (-2 : ℝ) * q ^ 2)) := by dsimp only [perChunk]; ring
          _ = 3 * C₀ * (d ^ (3 / 4 : ℝ) * a ^ (7 / 4 : ℝ) * b * q ^ (-(1 / 2 : ℝ)) +
                d * a ^ 3 * b * q ^ (-2 : ℝ) + a * b) := by
              rw [pow_mul_rpow_eq ha 2 (7 / 4) (by norm_num),
                rpow_mul_rpow_eq hq (-(1 / 2)) (by norm_num), hp2_c, ha2, mul_one]))
    nlinarith [show 0 ≤ d ^ (3 / 4 : ℝ) * (a ^ (5 / 4 : ℝ) * b ^ (3 / 4 : ℝ)) by positivity,
      show 0 ≤ d * a by positivity]

private lemma dyadic_geom_bounds {T aR : ℝ} (N : ℕ) (hT : 0 < T) (haR : 0 ≤ aR) :
    (∑ j ∈ (range N).filter (fun j ↦ (2 : ℝ) ^ j * T < aR), (2 : ℝ) ^ (j + 1) * T ≤ 4 * aR) ∧
      (∑ j ∈ range N, ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) ≤ 4) := by
  refine ⟨?_, ?_⟩
  · set Jset := (range N).filter fun j ↦ (2 : ℝ) ^ j * T < aR
    rcases Jset.eq_empty_or_nonempty with hempty | hne
    · rw [hempty, sum_empty]; positivity
    · let km := Jset.max' hne
      have hkm_lt : (2 : ℝ) ^ km * T < aR := (mem_filter.mp (max'_mem Jset hne)).2
      have hsub : Jset ⊆ range (km + 1) :=
        fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' Jset j hj))
      have hgeom : ∀ k : ℕ, ∑ j ∈ range (k + 1), (2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ (k + 1) - 1) :=
        fun k ↦ by induction k with | zero => norm_num | succ m ih => rw [sum_range_succ, ih]; ring
      linarith [(sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
        ((sum_mul (range (km + 1)) (fun j ↦ (2 : ℝ) ^ (j + 1)) T).symm.trans
          (by rw [hgeom]; ring : _ = 4 * ((2 : ℝ) ^ km * T) - 2 * T))]
  · have hbase : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [rpow_sq_eq zero_le_two _ (-1) (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg zero_le_two (-(1 / 2 : ℝ))]
    have hgeom : ∀ k : ℕ, ∑ j ∈ range k, (3 / 4 : ℝ) ^ j = 4 * (1 - (3 / 4 : ℝ) ^ k) :=
      fun k ↦ by induction k with | zero => norm_num | succ m ih => rw [sum_range_succ, ih]; ring
    have hle : ∑ j ∈ range N, ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) ≤ 4 * (1 - (3 / 4 : ℝ) ^ N) :=
      (sum_congr rfl fun j (_ : j ∈ range N) ↦ by
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, mul_comm,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]).trans_le
        ((sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hbase j).trans_eq (hgeom N))
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) N]

private noncomputable def dyadicShell {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (T₀ : ℝ) (j : ℕ) :
    Finset (ZMod p) := (univ.erase 0).filter fun d ↦
  (2 : ℝ) ^ j * T₀ < (diffMult A d : ℝ) ∧ (diffMult A d : ℝ) ≤ (2 : ℝ) ^ (j + 1) * T₀

private lemma dyadicShell_def {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (T₀ : ℝ) (j : ℕ) :
    dyadicShell A T₀ j = (univ.erase 0).filter fun d ↦
      (2 : ℝ) ^ j * T₀ < (diffMult A d : ℝ) ∧ (diffMult A d : ℝ) ≤ (2 : ℝ) ^ (j + 1) * T₀ := rfl

private lemma dyadicShell_high_sum_le {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p))
    {T₀ K u34 u1 u0 : ℝ} (hT₀_pos : 0 < T₀) (hApos_nat : 0 < #A)
    (hpow_p : ∀ d : ZMod p, (diffMult A d : ℝ) ≤ (2 : ℝ) ^ p * T₀)
    (hK : 0 ≤ K) (hu34 : 0 ≤ u34) (hu1 : 0 ≤ u1) (hu0 : 0 ≤ u0)
    (hD_bd : ∀ D : Finset (ZMod p), (∑ d ∈ D, (dilateQuadCount A B d : ℝ)) ≤
      K * ((#D : ℝ) ^ (3 / 4 : ℝ) * u34 + (#D : ℝ) * u1 + u0)) :
    (∑ d ∈ (univ.erase 0).filter (fun d ↦ T₀ < (diffMult A d : ℝ)),
      (diffMult A d : ℝ) * (dilateQuadCount A B d : ℝ)) ≤
      K * ((8 * (#A : ℝ) ^ (9 / 4 : ℝ) * T₀ ^ (-(1 / 2 : ℝ))) * u34 +
        (2 * (#A : ℝ) ^ 2) * u1 + (4 * (#A : ℝ)) * u0) := by
  set a : ℝ := (#A : ℝ); have ha : 0 < a := Nat.cast_pos.mpr hApos_nat
  let Jset := (range p).filter fun j ↦ (2 : ℝ) ^ j * T₀ < a
  obtain ⟨hS0, hgeom_neg⟩ := dyadic_geom_bounds p hT₀_pos ha.le
  have hex_shell : ∀ {x : ℝ} (N : ℕ), T₀ < x → x ≤ (2 : ℝ) ^ N * T₀ →
      ∃ j < N, (2 : ℝ) ^ j * T₀ < x ∧ x ≤ (2 : ℝ) ^ (j + 1) * T₀ := by
    intro x N hx1 hx2; induction N with
    | zero => norm_num at hx2; linarith
    | succ n ih =>
      by_cases hle : x ≤ (2 : ℝ) ^ n * T₀
      · obtain ⟨j, hj, h1, h2⟩ := ih hle; exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · push Not at hle; exact ⟨n, Nat.lt_succ_self n, hle, hx2⟩
  have hcover : ((univ.erase 0).filter fun d ↦ T₀ < (diffMult A d : ℝ)) ⊆
      Jset.biUnion (dyadicShell A T₀) := fun d hd ↦ by
    rcases mem_filter.mp hd with ⟨hd0, hd_gt⟩
    obtain ⟨j, hjp, hj1, hj2⟩ := hex_shell p hd_gt (hpow_p d)
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hjp,
      hj1.trans_le (Nat.cast_le.mpr (diffMult_le_card A d))⟩,
      by rw [dyadicShell_def]; exact mem_filter.mpr ⟨hd0, hj1, hj2⟩⟩
  have hdisj : (Jset : Set ℕ).PairwiseDisjoint (dyadicShell A T₀) := by
    have hlt_disj : ∀ i k : ℕ, i < k → ∀ d, d ∈ dyadicShell A T₀ i → d ∈ dyadicShell A T₀ k →
        False := fun i k hik d hdi hdk ↦ by
      rw [dyadicShell_def] at hdi hdk
      rcases (mem_filter.mp hdi).2 with ⟨_, h1_hi⟩; rcases (mem_filter.mp hdk).2 with ⟨h2_lo, _⟩
      linarith [mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i + 1 ≤ k by omega)) hT₀_pos.le]
    exact fun j₁ _ j₂ _ hne ↦ disjoint_left.mpr fun d hd1 hd2 ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ hlt_disj j₁ j₂ h d hd1 hd2)
        (fun h ↦ hlt_disj j₂ j₁ h d hd2 hd1)
  let w : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j + 1) * T₀
  let sj : ℕ → ℝ := fun j ↦ (#(dyadicShell A T₀ j) : ℝ)
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by dsimp only [w]; positivity
  have hS1 : ∑ j ∈ Jset, w j * sj j ≤ 2 * a ^ 2 := by
    have hstep : ∀ j ∈ Jset, (2 : ℝ) ^ j * T₀ * sj j ≤
        ∑ d ∈ dyadicShell A T₀ j, (diffMult A d : ℝ) := fun j _ ↦
      (by dsimp only [sj]; rw [sum_const, nsmul_eq_mul, mul_comm] :
        (2 : ℝ) ^ j * T₀ * sj j = ∑ _ ∈ dyadicShell A T₀ j, (2 : ℝ) ^ j * T₀).trans_le
        (sum_le_sum fun d hd ↦ by rw [dyadicShell_def] at hd; exact (mem_filter.mp hd).2.1.le)
    calc ∑ j ∈ Jset, w j * sj j
      _ = 2 * ∑ j ∈ Jset, (2 : ℝ) ^ j * T₀ * sj j := by
          dsimp only [w]; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * ∑ d ∈ Jset.biUnion (dyadicShell A T₀), (diffMult A d : ℝ) := by
          rw [sum_biUnion hdisj]; exact mul_le_mul_of_nonneg_left (sum_le_sum hstep) zero_le_two
      _ ≤ 2 * ∑ d : ZMod p, (diffMult A d : ℝ) := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _) zero_le_two
      _ = 2 * a ^ 2 := congrArg (2 * ·) (by
          dsimp only [a]; exact_mod_cast sum_diffMult_eq_card_sq A)
  have hS34 : ∑ j ∈ Jset, w j * (sj j) ^ (3 / 4 : ℝ) ≤
      8 * a ^ (9 / 4 : ℝ) * T₀ ^ (-(1 / 2 : ℝ)) := by
    have hdj_bd : ∀ j ∈ Jset, w j * (sj j) ^ (3 / 4 : ℝ) ≤
        2 * a ^ (9 / 4 : ℝ) * T₀ ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) := fun j _ ↦ by
      let tj : ℝ := (2 : ℝ) ^ j * T₀; have htj_pos : 0 < tj := by positivity
      have hsq_sum : sj j * tj ^ 2 ≤ a ^ 3 :=
        (by dsimp only [sj]; rw [sum_const, nsmul_eq_mul] :
          sj j * tj ^ 2 = ∑ _ ∈ dyadicShell A T₀ j, tj ^ 2).trans_le
          ((sum_le_sum (g := fun d ↦ (diffMult A d : ℝ) ^ 2) fun d hd ↦ by
            rw [dyadicShell_def] at hd
            exact pow_le_pow_left₀ htj_pos.le (mem_filter.mp hd).2.1.le 2).trans
            ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity).trans
              (by dsimp only [a]; exact_mod_cast sum_diffMult_sq_le_card_cube A)))
      have hcard_le : sj j ≤ a ^ 3 * tj ^ (-2 : ℝ) := by
        rw [Real.rpow_neg htj_pos.le, Real.rpow_two, le_mul_inv_iff₀ (by positivity)]; exact hsq_sum
      have hrpow : (sj j) ^ (3 / 4 : ℝ) ≤ a ^ (9 / 4 : ℝ) * tj ^ (-(3 / 2 : ℝ)) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by norm_num)).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast a 3,
            ← Real.rpow_mul ha.le, ← Real.rpow_mul htj_pos.le]; norm_num)
      calc w j * (sj j) ^ (3 / 4 : ℝ) = 2 * tj * (sj j) ^ (3 / 4 : ℝ) := by dsimp only [w, tj]; ring
        _ ≤ 2 * tj * (a ^ (9 / 4 : ℝ) * tj ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = 2 * a ^ (9 / 4 : ℝ) * tj ^ (-(1 / 2 : ℝ)) := by
            rw [← rpow_mul_rpow_eq htj_pos (-(1 / 2))
              (show (1 : ℝ) + -(3 / 2) = -(1 / 2) by norm_num), Real.rpow_one]; ring
        _ = _ := by dsimp only [tj]; rw [Real.mul_rpow (by positivity) hT₀_pos.le]; ring
    exact ((sum_le_sum hdj_bd).trans ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
        hgeom_neg) (by positivity)))).trans_eq (by ring)
  calc ∑ d ∈ (univ.erase 0).filter (fun d ↦ T₀ < (diffMult A d : ℝ)),
        (diffMult A d : ℝ) * (dilateQuadCount A B d : ℝ)
    _ ≤ ∑ j ∈ Jset, w j * (K * ((sj j) ^ (3 / 4 : ℝ) * u34 + sj j * u1 + u0)) :=
        (sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans
          ((sum_biUnion hdisj).trans_le (sum_le_sum fun j _ ↦
            ((sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right
              (by rw [dyadicShell_def] at hd; exact (mem_filter.mp hd).2.2)
              (Nat.cast_nonneg _)).trans_eq (mul_sum _ _ _).symm).trans
              (mul_le_mul_of_nonneg_left (hD_bd _) (hw_nn j))))
    _ = K * ((∑ j ∈ Jset, w j * (sj j) ^ (3 / 4 : ℝ)) * u34 +
          (∑ j ∈ Jset, w j * sj j) * u1 + (∑ j ∈ Jset, w j) * u0) := by
        simp_rw [show ∀ j, w j * (K * ((sj j) ^ (3 / 4 : ℝ) * u34 + sj j * u1 + u0)) =
          K * ((w j * (sj j) ^ (3 / 4 : ℝ)) * u34 + (w j * sj j) * u1 + w j * u0)
          from fun _ ↦ by ring]
        rw [← mul_sum]; congr 1; simp_rw [sum_add_distrib, ← sum_mul]
    _ ≤ _ := by dsimp only [w] at hS0 ⊢; gcongr

/-- Unconditional prime-field dilation additive energy bound with explicit saving exponent
`bourgainExp = 1 / 6`. -/
theorem exists_dilation_addEnergy_sum_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
      (0 : ZMod p) ∉ B → B.Nonempty → B.card ≤ A.card →
        (∑ b ∈ B, (Finset.addEnergy A (zmodDilateSet b A) : ℝ)) ≤
          C₀ * (min ((p : ℝ) / (A.card : ℝ)) (B.card : ℝ)) ^ (-bourgainExp) *
            (A.card : ℝ) ^ 3 * (B.card : ℝ) := by
  obtain ⟨C_sdz, hCsdz, hSub_q⟩ := exists_dilateQuadCount_subset_bound
  refine ⟨2 + 24 * C_sdz, by positivity, fun p _ A B h0B hBne hBA ↦ ?_⟩
  have hBpos_nat : 0 < #B := hBne.card_pos; have hApos_nat : 0 < #A := lt_of_lt_of_le hBpos_nat hBA
  set a : ℝ := (#A : ℝ); set b : ℝ := (#B : ℝ); set q : ℝ := (p : ℝ)
  have hb_le_a : b ≤ a := Nat.cast_le.mpr hBA
  have ha_le_q : a ≤ q := Nat.cast_le.mpr ((card_le_univ A).trans_eq (ZMod.card p))
  have hb : 0 < b := Nat.cast_pos.mpr hBpos_nat; have ha : 0 < a := lt_of_lt_of_le hb hb_le_a
  have hq : 0 < q := lt_of_lt_of_le ha ha_le_q; let M : ℝ := min (q / a) b
  have hM1 : 1 ≤ M := le_min ((one_le_div ha).mpr ha_le_q) (Nat.one_le_cast.mpr hBpos_nat)
  have hM_le_a : M ≤ a := (min_le_right _ _).trans hb_le_a
  have hM_pos : 0 < M := by linarith
  have hM_exp_le : M ^ bourgainExp ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le (y := bourgainExp) (z := 1) hM1
      (by rw [bourgainExp_def]; norm_num)).trans_eq (Real.rpow_one M)
  have h1_cancel : (1 : ℝ) = M ^ (-bourgainExp) * M ^ bourgainExp := by
    rw [rpow_mul_rpow_eq hM_pos 0 (neg_add_cancel _), Real.rpow_zero]
  have h1_le_Ma : 1 ≤ M ^ (-bourgainExp) * a :=
    h1_cancel.trans_le (mul_le_mul_of_nonneg_left (hM_exp_le.trans hM_le_a) (by positivity))
  have h1_le_Mb : 1 ≤ M ^ (-bourgainExp) * b := h1_cancel.trans_le
    (mul_le_mul_of_nonneg_left (hM_exp_le.trans (min_le_right _ _)) (by positivity))
  let T₀ : ℝ := a * M ^ (-bourgainExp); have hT₀_pos : 0 < T₀ := by positivity
  let D_low : Finset (ZMod p) := (univ.erase 0).filter fun d ↦ (diffMult A d : ℝ) ≤ T₀
  let D_high : Finset (ZMod p) := (univ.erase 0).filter fun d ↦ T₀ < (diffMult A d : ℝ)
  obtain ⟨hq0_nat, hq_sum_nat⟩ := dilateQuadCount_zero_and_sum A B h0B
  have hzero_term : (diffMult A 0 : ℝ) * (dilateQuadCount A B 0 : ℝ) ≤
      M ^ (-bourgainExp) * a ^ 3 * b := by
    have hq0 : (dilateQuadCount A B 0 : ℝ) = b * a := by dsimp only [b, a]; exact_mod_cast hq0_nat
    have hd0 : (diffMult A 0 : ℝ) ≤ a := Nat.cast_le.mpr (diffMult_le_card A 0)
    rw [hq0]; nlinarith [mul_le_mul_of_nonneg_right h1_le_Ma (show 0 ≤ a ^ 2 * b by positivity)]
  have hlow_term : (∑ d ∈ D_low, (diffMult A d : ℝ) * (dilateQuadCount A B d : ℝ)) ≤
      M ^ (-bourgainExp) * a ^ 3 * b := by
    have hq_sum : (∑ d : ZMod p, (dilateQuadCount A B d : ℝ)) = b * a ^ 2 := by
      rw [← Nat.cast_sum]; dsimp only [b, a]; exact_mod_cast hq_sum_nat
    exact ((sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right (mem_filter.mp hd).2
      (Nat.cast_nonneg _)).trans_eq (mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ ↦ Nat.cast_nonneg _) hT₀_pos.le).trans_eq (by rw [hq_sum]; dsimp only [T₀]; ring))
  have hpow_p : ∀ d : ZMod p, (diffMult A d : ℝ) ≤ (2 : ℝ) ^ p * T₀ := fun d ↦ by
    have hp_lt_pow : q ≤ (2 : ℝ) ^ p := by dsimp only [q]; exact_mod_cast Nat.lt_two_pow_self.le
    refine (Nat.cast_le.mpr (diffMult_le_card A d)).trans ((show a = M ^ bourgainExp * T₀ by
      dsimp only [T₀]; rw [mul_comm a, ← mul_assoc, mul_comm (M ^ bourgainExp), ← h1_cancel,
        one_mul]).trans_le (mul_le_mul_of_nonneg_right
          ((hM_exp_le.trans (hM_le_a.trans ha_le_q)).trans hp_lt_pow) hT₀_pos.le))
  have hu34_le : a ^ (5 / 4 : ℝ) * b ^ (3 / 4 : ℝ) + a ^ (7 / 4 : ℝ) * b * q ^ (-(1 / 2 : ℝ)) ≤
      2 * (a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ))) := by
    have hb34 : b ^ (3 / 4 : ℝ) ≤ b * M ^ (-(1 / 4 : ℝ)) := by
      rw [← rpow_mul_rpow_eq hb (3 / 4) (show 1 + -(1 / 4 : ℝ) = 3 / 4 by norm_num), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM_pos (min_le_right _ _) (by norm_num)) hb.le
    have hpa : a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ)) ≤ M ^ (-(1 / 4 : ℝ)) := by
      rw [← div_rpow_neg_eq hq ha (1 / 2)]
      exact (Real.rpow_le_rpow_of_nonpos hM_pos (min_le_left _ _) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
    have hqa : a ^ (7 / 4 : ℝ) * b * q ^ (-(1 / 2 : ℝ)) ≤
        a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ)) := by
      rw [show a ^ (7 / 4 : ℝ) = a ^ (5 / 4 : ℝ) * a ^ (1 / 2 : ℝ) from
        (rpow_mul_rpow_eq ha (7 / 4) (by norm_num)).symm]
      nlinarith [mul_le_mul_of_nonneg_left hpa (show 0 ≤ a ^ (5 / 4 : ℝ) * b by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb34 (show 0 ≤ a ^ (5 / 4 : ℝ) by positivity)]
  have hu1_le : a + a ^ 3 * b * q ^ (-2 : ℝ) ≤ 2 * (a * b * M ^ (-bourgainExp)) := by
    have hpa2 : a ^ 2 * q ^ (-2 : ℝ) ≤ M ^ (-bourgainExp) := by
      rw [← Real.rpow_natCast a 2, show ((2 : ℕ) : ℝ) = 2 by norm_num,
        ← div_rpow_neg_eq hq ha 2, bourgainExp_def]
      exact (Real.rpow_le_rpow_of_nonpos hM_pos (min_le_left _ _) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_left h1_le_Mb ha.le,
      mul_le_mul_of_nonneg_left hpa2 (show 0 ≤ a * b by positivity)]
  have hhigh_term : (∑ d ∈ D_high, (diffMult A d : ℝ) * (dilateQuadCount A B d : ℝ)) ≤
      24 * C_sdz * (M ^ (-bourgainExp) * a ^ 3 * b) := by
    have hshell := dyadicShell_high_sum_le (K := C_sdz)
      (u34 := 2 * (a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ))))
      (u1 := 2 * (a * b * M ^ (-bourgainExp))) (u0 := a * b)
      A B hT₀_pos hApos_nat hpow_p hCsdz.le (by positivity) (by positivity) (by positivity)
      fun D ↦ (hSub_q p A B D hApos_nat).trans (mul_le_mul_of_nonneg_left (by gcongr) hCsdz.le)
    change _ ≤ C_sdz * ((8 * a ^ (9 / 4 : ℝ) * T₀ ^ (-(1 / 2 : ℝ))) *
      (2 * (a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ)))) +
      (2 * a ^ 2) * (2 * (a * b * M ^ (-bourgainExp))) + (4 * a) * (a * b)) at hshell
    have ht1 : (8 * a ^ (9 / 4 : ℝ) * T₀ ^ (-(1 / 2 : ℝ))) *
        (2 * (a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ)))) =
        16 * (M ^ (-bourgainExp) * a ^ 3 * b) := by
      dsimp only [T₀]; rw [bourgainExp_def, Real.mul_rpow ha.le (by positivity),
        ← Real.rpow_mul hM_pos.le, show -(1 / 6 : ℝ) * -(1 / 2) = 1 / 12 by norm_num,
        show (8 * a ^ (9 / 4 : ℝ) * (a ^ (-(1 / 2 : ℝ)) * M ^ (1 / 12 : ℝ))) *
            (2 * (a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ)))) =
          16 * ((M ^ (1 / 12 : ℝ) * M ^ (-(1 / 4 : ℝ))) *
            ((a ^ (9 / 4 : ℝ) * a ^ (-(1 / 2 : ℝ))) * a ^ (5 / 4 : ℝ)) * b) by ring,
        rpow_mul_rpow_eq hM_pos (-(1 / 6)) (by norm_num), rpow_mul_rpow_eq ha (7 / 4) (by norm_num),
        (rpow_mul_rpow_eq ha ((3 : ℕ) : ℝ) (by norm_num)).trans (Real.rpow_natCast a 3)]
    have ht3 : (4 * a) * (a * b) ≤ 4 * (M ^ (-bourgainExp) * a ^ 3 * b) := by
      nlinarith [mul_le_mul_of_nonneg_right h1_le_Ma (show 0 ≤ a ^ 2 * b by positivity)]
    have hsum24 : (8 * a ^ (9 / 4 : ℝ) * T₀ ^ (-(1 / 2 : ℝ))) *
          (2 * (a ^ (5 / 4 : ℝ) * b * M ^ (-(1 / 4 : ℝ)))) +
        (2 * a ^ 2) * (2 * (a * b * M ^ (-bourgainExp))) + (4 * a) * (a * b) ≤
        24 * (M ^ (-bourgainExp) * a ^ 3 * b) := by rw [ht1]; linarith
    exact (hshell.trans (mul_le_mul_of_nonneg_left hsum24 hCsdz.le)).trans_eq (by ring)
  have htot_eq : (∑ x ∈ B, (Finset.addEnergy A (zmodDilateSet x A) : ℝ)) =
      (diffMult A 0 : ℝ) * (dilateQuadCount A B 0 : ℝ) +
        (∑ d ∈ D_low, (diffMult A d : ℝ) * (dilateQuadCount A B d : ℝ)) +
        (∑ d ∈ D_high, (diffMult A d : ℝ) * (dilateQuadCount A B d : ℝ)) := by
    rw [← Nat.cast_sum, sum_addEnergy_dilate_eq_sum_mul A B h0B, Nat.cast_sum]
    simp_rw [Nat.cast_mul]; rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), add_assoc]; congr 1
    exact (sum_filter_add_sum_filter_not (univ.erase 0)
      (fun d ↦ (diffMult A d : ℝ) ≤ T₀) _).symm.trans
      (congrArg (_ + ·) (sum_congr (by ext d; simp [D_high, not_le]) fun _ _ ↦ rfl))
  rw [htot_eq]; linarith

/-! ### 3. Summation-by-Parts Probability-Measure Indicator Convolution Bound -/
private lemma zmodL1Norm_of_isZModProbMeasure {p : ℕ} [NeZero p] {μ : ZMod p → ℝ}
    (hμ : IsZModProbMeasure μ) : zmodL1Norm μ = 1 :=
  (sum_congr rfl fun x _ ↦ abs_of_nonneg (hμ.1 x)).trans hμ.2

private lemma zmodL2Norm_pos_and_le_one {p : ℕ} [NeZero p] {μ : ZMod p → ℝ}
    (hμ : IsZModProbMeasure μ) : 0 < zmodL2Norm μ ∧ zmodL2Norm μ ≤ 1 := by
  have hsq_le : ∑ x : ZMod p, (μ x) ^ 2 ≤ 1 :=
    (sum_le_sum fun x _ ↦ (sq (μ x)).trans_le (mul_le_of_le_one_right (hμ.1 x)
      ((single_le_sum (fun y _ ↦ hμ.1 y) (mem_univ x)).trans_eq hμ.2))).trans_eq hμ.2
  refine ⟨lt_of_le_of_ne (zmodL2Norm_nonneg μ) fun h0 ↦ ?_,
    by rw [zmodL2Norm_def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsq_le⟩
  have hall0 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg (μ x)).mp
    (by rw [← zmodL2Norm_sq, ← h0, zero_pow two_ne_zero])
  linarith [hμ.2, sum_eq_zero fun x hx ↦ sq_eq_zero_iff.mp (hall0 x hx)]

private lemma self_le_rpow_of_mem_unit {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : t ≤ t ^ r := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.zero_rpow hr0.ne']
  · exact (Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr1)

private lemma rpow_three_sum_le {u v w r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : 0 ≤ r) : u ^ r + v ^ r + w ^ r ≤ 3 * (u + v + w) ^ r := by
  linarith [Real.rpow_le_rpow hu (by linarith : u ≤ u + v + w) hr,
    Real.rpow_le_rpow hv (by linarith : v ≤ u + v + w) hr,
    Real.rpow_le_rpow hw (by linarith : w ≤ u + v + w) hr]

private lemma rpow_succ_sub_le {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (k + 1 : ℝ) ^ α - (k : ℝ) ^ α ≤ (k + 1 : ℝ) ^ (α - 1) := by
  let m : ℝ := (k : ℝ) + 1; have hm_pos : 0 < m := by positivity
  have h1 : 1 - ((k : ℝ) / m) ^ α ≤ 1 - (k : ℝ) / m := by
    linarith [self_le_rpow_of_mem_unit (div_nonneg (Nat.cast_nonneg k) hm_pos.le)
      ((div_le_one hm_pos).mpr (by dsimp only [m]; linarith)) hα0 hα1]
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm_pos.le α)
  rwa [Real.div_rpow (Nat.cast_nonneg k) hm_pos.le, mul_sub, mul_one,
    mul_div_cancel₀ _ (by positivity), show 1 - (k : ℝ) / m = m⁻¹ by
      field_simp [hm_pos.ne']; dsimp only [m]; ring,
    ← Real.rpow_neg_one m, ← Real.rpow_add hm_pos, sub_eq_add_neg] at hmul

private lemma rpow_neg_bourgainExp_le_diff (k : ℕ) : (k + 1 : ℝ) ^ (-bourgainExp) ≤
      (6 / 5 : ℝ) * ((k + 1 : ℝ) ^ (1 - bourgainExp) - (k : ℝ) ^ (1 - bourgainExp)) := by
  rw [bourgainExp_def]; let m : ℝ := (k : ℝ) + 1; have hm_pos : 0 < m := by positivity
  let t : ℝ := (k : ℝ) / m; let u : ℝ := t ^ (1 / 6 : ℝ); have ht0 : 0 ≤ t := by positivity
  have hu6 : u ^ 6 = t := by dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have hu5 : u ^ 5 = t ^ (5 / 6 : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have hpoly : (5 / 6 : ℝ) * (1 - t) ≤ 1 - t ^ (5 / 6 : ℝ) := by
    rw [← hu5, ← hu6]; have hu_nn : 0 ≤ u := Real.rpow_nonneg ht0 _
    linarith [show 0 ≤ (1 - u) ^ 2 * (1 + 2 * u + 3 * u ^ 2 + 4 * u ^ 3 + 5 * u ^ 4) / 6 by
      positivity, show (1 - u ^ 5) - (5 / 6 : ℝ) * (1 - u ^ 6) =
        (1 - u) ^ 2 * (1 + 2 * u + 3 * u ^ 2 + 4 * u ^ 3 + 5 * u ^ 4) / 6 by ring]
  have hmul := mul_le_mul_of_nonneg_left hpoly
    (show (0 : ℝ) ≤ (6 / 5 : ℝ) * m ^ (5 / 6 : ℝ) by positivity)
  have hlhs : (6 / 5 : ℝ) * m ^ (5 / 6 : ℝ) * ((5 / 6 : ℝ) * (1 - t)) = m ^ (-(1 / 6 : ℝ)) := by
    rw [show 1 - t = m⁻¹ by dsimp only [t]; field_simp [hm_pos.ne']; dsimp only [m]; ring,
      show (6 / 5 : ℝ) * m ^ (5 / 6 : ℝ) * ((5 / 6 : ℝ) * m⁻¹) = m ^ (5 / 6 : ℝ) * m ^ (-1 : ℝ) by
        rw [Real.rpow_neg_one]; ring, rpow_mul_rpow_eq hm_pos (-(1 / 6)) (by norm_num)]
  have hrhs : (6 / 5 : ℝ) * m ^ (5 / 6 : ℝ) * (1 - t ^ (5 / 6 : ℝ)) =
      (6 / 5 : ℝ) * (m ^ (1 - 1 / 6 : ℝ) - (k : ℝ) ^ (1 - 1 / 6 : ℝ)) := by
    rw [show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num, mul_assoc]; congr 1; dsimp only [t]
    rw [Real.div_rpow (Nat.cast_nonneg k) hm_pos.le, mul_sub, mul_one,
      mul_div_cancel₀ _ (by positivity)]
  dsimp only [m] at hlhs hrhs hmul; linarith

private lemma sum_antitone_mul_le_of_prefix_le (n : ℕ) (W F G : ℕ → ℝ) (hWn : W n = 0)
    (hW_anti : ∀ k < n, W (k + 1) ≤ W k) (hG0 : G 0 = 0)
    (hpref : ∀ k < n, ∑ i ∈ range (k + 1), F i ≤ G (k + 1)) :
    ∑ k ∈ range n, W k * F k ≤ ∑ k ∈ range n, W k * (G (k + 1) - G k) := by
  have habel : ∀ m : ℕ, ∀ H : ℕ → ℝ, H 0 = 0 → ∑ k ∈ range m, W k * (H (k + 1) - H k) =
      ∑ k ∈ range m, (W k - W (k + 1)) * H (k + 1) + W m * H m := fun m H hH0 ↦ by
    induction m with
    | zero => simp [hH0]
    | succ j ih => rw [sum_range_succ, sum_range_succ, ih]; ring
  let S : ℕ → ℝ := fun j ↦ ∑ i ∈ range j, F i
  have hS_diff : ∀ k, S (k + 1) - S k = F k := fun k ↦ by dsimp only [S]; rw [sum_range_succ]; ring
  rw [show ∑ k ∈ range n, W k * F k = ∑ k ∈ range n, (W k - W (k + 1)) * S (k + 1) + W n * S n by
    simp_rw [← hS_diff]; exact habel n S (sum_range_zero F), habel n G hG0, hWn, zero_mul,
    zero_mul, add_zero, add_zero]
  exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hpref k (mem_range.mp hk))
    (sub_nonneg.mpr (hW_anti k (mem_range.mp hk)))

private lemma exists_subset_indicator_conv_l2_sum_bound :
    ∃ C_sub : ℝ, 0 < C_sub ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
      A.Nonempty → (0 : ZMod p) ∉ B →
        (∑ b ∈ B, zmodL2Norm (zmodConv (zmodIndicator A) (zmodIndicator (zmodDilateSet b A)))) ≤
          C_sub * (#A : ℝ) ^ (3 / 2 : ℝ) * (((#A : ℝ) ^ (-(bourgainExp / 2)) +
              (#A : ℝ) ^ (bourgainExp / 2) * (p : ℝ) ^ (-(bourgainExp / 2))) * (#B : ℝ) +
            (#B : ℝ) ^ (1 - bourgainExp / 2)) := by
  obtain ⟨C₀, hC₀, hE⟩ := exists_dilation_addEnergy_sum_bound
  refine ⟨2 * √C₀, by positivity, fun p _ A B hAne h0B ↦ ?_⟩
  have hApos_nat : 0 < #A := hAne.card_pos; set a : ℝ := (#A : ℝ); set q : ℝ := (p : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hApos_nat
  have hq : 0 < q := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let f : ZMod p → ℝ := fun x ↦
    zmodL2Norm (zmodConv (zmodIndicator A) (zmodIndicator (zmodDilateSet x A)))
  have hsmall : ∀ D : Finset (ZMod p), (0 : ZMod p) ∉ D → #D ≤ #A →
      ∑ x ∈ D, f x ≤ √C₀ * a ^ (3 / 2 : ℝ) *
        (a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)) * (#D : ℝ) +
          (#D : ℝ) ^ (1 - bourgainExp / 2)) := fun D h0D hDA ↦ by
    rcases D.eq_empty_or_nonempty with rfl | hDne
    · rw [card_empty, Nat.cast_zero, Real.zero_rpow (by rw [bourgainExp_def]; norm_num)]; simp
    · have hd : 0 < (#D : ℝ) := Nat.cast_pos.mpr hDne.card_pos
      let M := min (q / a) (#D : ℝ); have hM : 0 < M := lt_min (by positivity) hd
      have hcs : (∑ x ∈ D, f x) ^ 2 ≤
          (√C₀ * M ^ (-(bourgainExp / 2)) * a ^ (3 / 2 : ℝ) * (#D : ℝ)) ^ 2 := by
        have h1 := sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1 : ℝ)) f
        simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
        have hsq := sum_congr rfl fun x (_ : x ∈ D) ↦
          zmodL2Norm_zmodConv_zmodIndicator_sq A (zmodDilateSet x A)
        refine (h1.trans_eq (congrArg ((#D : ℝ) * ·) hsq)).trans
          ((mul_le_mul_of_nonneg_left (hE p A D h0D hDne hDA) hd.le).trans_eq ?_)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₀.le,
          rpow_sq_eq hM.le _ (-bourgainExp) (by ring),
          (rpow_sq_eq ha.le _ ((3 : ℕ) : ℝ) (by norm_num)).trans (Real.rpow_natCast a 3)]; ring
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (sum_nonneg fun _ _ ↦ zmodL2Norm_nonneg _),
        Real.sqrt_sq (by positivity)] at hsqrt
      have hmin : M ^ (-(bourgainExp / 2)) ≤
          (q / a) ^ (-(bourgainExp / 2)) + (#D : ℝ) ^ (-(bourgainExp / 2)) := by
        rcases min_cases (q / a) (#D : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> dsimp only [M] <;> rw [heq]
        · linarith [Real.rpow_nonneg hd.le (-(bourgainExp / 2))]
        · linarith [Real.rpow_nonneg (show 0 ≤ q / a by positivity) (-(bourgainExp / 2))]
      refine hsqrt.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin (by positivity)) (by positivity)) hd.le).trans_eq ?_)
      rw [div_rpow_neg_eq hq ha (bourgainExp / 2), show √C₀ *
          (a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)) + (#D : ℝ) ^ (-(bourgainExp / 2))) *
          a ^ (3 / 2 : ℝ) * (#D : ℝ) = √C₀ * a ^ (3 / 2 : ℝ) *
          (a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)) * (#D : ℝ) +
            (#D : ℝ) ^ (-(bourgainExp / 2)) * (#D : ℝ) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        rpow_mul_rpow_eq hd (1 - bourgainExp / 2) (by ring)]
  by_cases hBA : #B ≤ #A
  · linarith [hsmall B h0B hBA,
      show 0 ≤ √C₀ * a ^ (3 / 2 : ℝ) * (a ^ (-(bourgainExp / 2)) * (#B : ℝ)) by positivity,
      show 0 ≤ √C₀ * a ^ (3 / 2 : ℝ) * (a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)) *
        (#B : ℝ) + (#B : ℝ) ^ (1 - bourgainExp / 2)) by positivity]
  · push Not at hBA
    have hchunk := sum_le_of_subset_card_le hApos_nat f
      (u := √C₀ * a ^ (3 / 2 : ℝ) * a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)))
      (v := √C₀ * a ^ (3 / 2 : ℝ) * a ^ (1 - bourgainExp / 2)) B fun T hTB hTA ↦ by
        have hTp := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hTA)
          (by rw [bourgainExp_def]; norm_num : 0 ≤ 1 - bourgainExp / 2)
        refine (hsmall T (fun h0 ↦ h0B (hTB h0)) hTA).trans ?_
        nlinarith [show 0 ≤ √C₀ * a ^ (3 / 2 : ℝ) by positivity]
    have hR_le : ((#B / #A + 1 : ℕ) : ℝ) ≤ 2 * ((#B : ℝ) * a ^ (-1 : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv]
      linarith [Nat.cast_div_le (m := #B) (n := #A) (α := ℝ),
        (one_le_div ha).mpr (Nat.cast_le.mpr hBA.le)]
    refine hchunk.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right hR_le (by positivity)) _).trans ?_)
    rw [show (2 * ((#B : ℝ) * a ^ (-1 : ℝ))) *
        (√C₀ * a ^ (3 / 2 : ℝ) * a ^ (1 - bourgainExp / 2)) =
      2 * √C₀ * a ^ (3 / 2 : ℝ) * (a ^ (-1 : ℝ) * a ^ (1 - bourgainExp / 2)) * (#B : ℝ) by ring,
      rpow_mul_rpow_eq ha (-(bourgainExp / 2)) (by ring)]
    nlinarith [show 0 ≤ √C₀ * a ^ (3 / 2 : ℝ) * a ^ (bourgainExp / 2) *
        q ^ (-(bourgainExp / 2)) * (#B : ℝ) by positivity,
      show 0 ≤ √C₀ * a ^ (3 / 2 : ℝ) * (#B : ℝ) ^ (1 - bourgainExp / 2) by positivity]

private lemma sum_weighted_rpow_neg_half_le (n : ℕ) (W : ℕ → ℝ) {L2 : ℝ} (hL2_pos : 0 < L2)
    (hW_nn : ∀ k, 0 ≤ W k) (hW_sum : ∑ k ∈ range n, W k ≤ 1)
    (hW_sq : ∑ k ∈ range n, (W k) ^ 2 ≤ L2 ^ 2) :
    ∑ k ∈ range n, W k * ((k : ℝ) + 1) ^ (-(bourgainExp / 2)) ≤ 3 * L2 ^ bourgainExp := by
  let u₀ : ℝ := L2 ^ (-2 : ℝ); have hu₀_pos : 0 < u₀ := by positivity
  let Hset : Finset ℕ := (range n).filter fun k : ℕ ↦ (k : ℝ) + 1 ≤ u₀
  let Tset : Finset ℕ := (range n).filter fun k : ℕ ↦ ¬ ((k : ℝ) + 1 ≤ u₀)
  have hsplit := (sum_filter_add_sum_filter_not (range n) (fun k : ℕ ↦ (k : ℝ) + 1 ≤ u₀)
    (fun k : ℕ ↦ W k * ((k : ℝ) + 1) ^ (-(bourgainExp / 2)))).symm
  have htail : ∑ k ∈ Tset, W k * ((k : ℝ) + 1) ^ (-(bourgainExp / 2)) ≤ L2 ^ bourgainExp := by
    have hpt : ∀ k ∈ Tset, ((k : ℝ) + 1) ^ (-(bourgainExp / 2)) ≤ L2 ^ bourgainExp := fun k hk ↦
      (Real.rpow_le_rpow_of_nonpos hu₀_pos (not_le.mp (mem_filter.mp hk).2).le
        (by rw [bourgainExp_def]; norm_num)).trans_eq
        (by dsimp only [u₀]; rw [← Real.rpow_mul hL2_pos.le]; congr 1; ring)
    exact ((sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hpt k hk) (hW_nn k)).trans_eq
      (sum_mul _ _ _).symm).trans ((mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ hW_nn k).trans hW_sum)
        (by positivity)).trans_eq (one_mul _))
  have hH_sub : Hset ⊆ range ⌊u₀⌋₊ := fun k hk ↦
    mem_range.mpr ((Nat.le_floor_iff hu₀_pos.le).mpr (by push_cast; exact (mem_filter.mp hk).2))
  have htel : ∀ m : ℕ, ∑ k ∈ range m,
      (((k + 1 : ℕ) : ℝ) ^ (1 - bourgainExp) - (k : ℝ) ^ (1 - bourgainExp)) =
        (m : ℝ) ^ (1 - bourgainExp) := fun m ↦ by
    induction m with
    | zero => simp [Real.zero_rpow (by rw [bourgainExp_def]; norm_num : (1 - bourgainExp) ≠ 0)]
    | succ j ih => rw [sum_range_succ, ih]; ring
  have hharm : ∑ k ∈ Hset, (((k : ℝ) + 1) ^ (-(bourgainExp / 2))) ^ 2 ≤
      2 * u₀ ^ (1 - bourgainExp) := by
    simp_rw [show ∀ k : ℕ, (((k : ℝ) + 1) ^ (-(bourgainExp / 2))) ^ 2 =
        ((k : ℝ) + 1) ^ (-bourgainExp) from
      fun _ ↦ rpow_sq_eq (by positivity) _ (-bourgainExp) (by ring)]
    have h1 : ∑ k ∈ Hset, ((k : ℝ) + 1) ^ (-bourgainExp) ≤
        (6 / 5 : ℝ) * (⌊u₀⌋₊ : ℝ) ^ (1 - bourgainExp) :=
      ((sum_le_sum_of_subset_of_nonneg hH_sub fun _ _ _ ↦ by positivity).trans
        (sum_le_sum fun k _ ↦ by
          simpa [Nat.cast_add, Nat.cast_one] using rpow_neg_bourgainExp_le_diff k)).trans_eq
        ((mul_sum _ _ _).symm.trans (congrArg _ (htel ⌊u₀⌋₊)))
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hu₀_pos.le)
      (by rw [bourgainExp_def]; norm_num : 0 ≤ 1 - bourgainExp)
    linarith [Real.rpow_nonneg hu₀_pos.le (1 - bourgainExp)]
  have hcs := sum_mul_sq_le_sq_mul_sq Hset W (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(bourgainExp / 2)))
  have hW_H : ∑ k ∈ Hset, (W k) ^ 2 ≤ L2 ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _).trans hW_sq
  have hprod_le : (∑ k ∈ Hset, W k * ((k : ℝ) + 1) ^ (-(bourgainExp / 2))) ^ 2 ≤
      (2 * L2 ^ bourgainExp) ^ 2 := by
    refine (hcs.trans (mul_le_mul hW_H hharm (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity))).trans ?_
    rw [show L2 ^ 2 * (2 * u₀ ^ (1 - bourgainExp)) = 2 * (L2 ^ bourgainExp) ^ 2 by
      dsimp only [u₀]; rw [← Real.rpow_natCast L2 2, ← Real.rpow_mul hL2_pos.le,
        show ((2 : ℕ) : ℝ) = 2 by norm_num, mul_left_comm,
        rpow_mul_rpow_eq hL2_pos (bourgainExp * 2) (by ring),
        (rpow_sq_eq hL2_pos.le bourgainExp (bourgainExp * 2) rfl).symm]]
    nlinarith [sq_nonneg (L2 ^ bourgainExp)]
  have hhead := Real.sqrt_le_sqrt hprod_le
  rw [Real.sqrt_sq (sum_nonneg fun k _ ↦ mul_nonneg (hW_nn k) (by positivity)),
    Real.sqrt_sq (by positivity)] at hhead; rw [hsplit]; linarith

private lemma exists_erase_zero_rearrangement {p : ℕ} [NeZero p] {lam : ZMod p → ℝ}
    (hlam : IsZModProbMeasure lam) (f_val : ZMod p → ℝ) :
    let n := #(univ.erase (0 : ZMod p))
    ∃ W F : ℕ → ℝ, W n = 0 ∧ (∀ k, 0 ≤ W k) ∧ (∀ k < n, W (k + 1) ≤ W k) ∧
      ∑ z ∈ univ.erase (0 : ZMod p), lam z * f_val z = ∑ k ∈ range n, W k * F k ∧
      ∑ k ∈ range n, W k ≤ 1 ∧ ∑ k ∈ range n, (W k) ^ 2 ≤ (zmodL2Norm lam) ^ 2 ∧
      ∀ k < n, ∃ Bk : Finset (ZMod p), (0 : ZMod p) ∉ Bk ∧ #Bk = k + 1 ∧
        ∑ i ∈ range (k + 1), F i = ∑ z ∈ Bk, f_val z := by
  intro n; let U : Finset (ZMod p) := univ.erase 0; let e₀ : Fin n ≃ U := U.equivFin.symm
  let b : Fin n ≃ U := (Tuple.sort (fun i : Fin n ↦ -lam (e₀ i))).trans e₀
  have hb_anti : ∀ ⦃i j : Fin n⦄, i ≤ j → lam (b j) ≤ lam (b i) := fun i j hij ↦ by
    have hm := Tuple.monotone_sort (fun t : Fin n ↦ -lam (e₀ t)) hij
    dsimp only [Function.comp_apply, b, Equiv.trans_apply] at hm ⊢; linarith
  let idx : ℕ → ZMod p := fun i ↦ if hi : i < n then (b ⟨i, hi⟩).1 else 0
  let W : ℕ → ℝ := fun k ↦ if hk : k < n then lam (b ⟨k, hk⟩) else 0
  let F : ℕ → ℝ := fun k ↦ if hk : k < n then f_val (b ⟨k, hk⟩) else 0
  have hsum_U : ∀ g : ZMod p → ℝ, (∑ k ∈ range n, if hk : k < n then g (b ⟨k, hk⟩) else 0) =
      ∑ z ∈ U, g z := fun g ↦
    (Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n then g (b ⟨k, hk⟩) else 0) n).symm.trans
      ((sum_congr rfl fun i _ ↦ by simp [i.2]).trans
        ((Fintype.sum_equiv b _ _ fun _ ↦ rfl).trans (sum_coe_sort U g)))
  refine ⟨W, F, by simp [W], fun k ↦ by dsimp only [W]; split_ifs; exacts [hlam.1 _, le_rfl],
    fun k hk ↦ ?_, (hsum_U fun z ↦ lam z * f_val z).symm.trans
      (sum_congr rfl fun k _ ↦ by dsimp only [W, F]; split_ifs <;> simp),
    (hsum_U lam).trans_le ((sum_le_sum_of_subset_of_nonneg (subset_univ U)
      fun x _ _ ↦ hlam.1 x).trans_eq hlam.2), ?_, fun k hk ↦ ?_⟩
  · simp only [W, hk, ↓reduceDIte]; split_ifs with hk1
    · exact hb_anti (Fin.mk_le_mk.mpr (Nat.le_succ k))
    · exact hlam.1 _
  · rw [show (∑ k ∈ range n, (W k) ^ 2) = ∑ z ∈ U, (lam z) ^ 2 from
      (sum_congr rfl fun k _ ↦ by dsimp only [W]; split_ifs <;> simp).trans
        (hsum_U fun z ↦ (lam z) ^ 2), zmodL2Norm_sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ ↦ sq_nonneg _
  · have hinj : Set.InjOn idx (range (k + 1)) := fun i hi j hj hij ↦ by
      have hi' : i < n := Nat.lt_of_lt_of_le (mem_range.mp (mem_coe.mp hi)) hk
      have hj' : j < n := Nat.lt_of_lt_of_le (mem_range.mp (mem_coe.mp hj)) hk
      simp only [idx, hi', hj', ↓reduceDIte] at hij
      exact Fin.mk.inj (b.injective (Subtype.ext hij))
    refine ⟨(range (k + 1)).image idx, fun h0 ↦ ?_,
      (card_image_of_injOn hinj).trans (card_range _), ?_⟩
    · rcases mem_image.mp h0 with ⟨i, hi, hi0⟩
      have hi' : i < n := Nat.lt_of_lt_of_le (mem_range.mp hi) hk
      simp only [idx, hi', ↓reduceDIte] at hi0; exact (mem_erase.mp (b ⟨i, hi'⟩).2).1 hi0
    · rw [sum_image hinj]; exact sum_congr rfl fun i hi ↦ by
        have hi' : i < n := Nat.lt_of_lt_of_le (mem_range.mp hi) hk; simp [idx, F, hi']

/-- Unconditional summation-by-parts `L²` indicator-convolution bound weighted by an arbitrary
probability measure `lam` on `ZMod p`. -/
theorem exists_probMeasure_indicator_conv_l2_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (lam : ZMod p → ℝ),
      IsZModProbMeasure lam →
        (∑ b ∈ Finset.univ.erase (0 : ZMod p),
          lam b * zmodL2Norm (zmodConv (zmodIndicator A) (zmodIndicator (zmodDilateSet b A)))) ≤
          C₁ * (zmodL2Norm lam + (A.card : ℝ) ^ (-(1 / 2 : ℝ)) +
            (A.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
            (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C_sub, hCsub, hSub⟩ := exists_subset_indicator_conv_l2_sum_bound
  refine ⟨9 * C_sub, by positivity, fun p _ A lam hlam ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hconv0 : ∀ b : ZMod p,
        zmodConv (zmodIndicator (∅ : Finset (ZMod p))) (zmodIndicator (zmodDilateSet b ∅)) = 0 :=
      fun b ↦ by funext x; simp [zmodConv_def]
    simp only [hconv0, zmodL2Norm_zero, mul_zero, sum_const_zero, card_empty, Nat.cast_zero,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]; rfl
  · set a : ℝ := (#A : ℝ); set q : ℝ := (p : ℝ)
    have ha : 0 < a := Nat.cast_pos.mpr hAne.card_pos
    have hq : 0 < q := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    obtain ⟨hL2_pos, _⟩ := zmodL2Norm_pos_and_le_one hlam
    let f_val : ZMod p → ℝ := fun z ↦
      zmodL2Norm (zmodConv (zmodIndicator A) (zmodIndicator (zmodDilateSet z A)))
    let n : ℕ := #(univ.erase (0 : ZMod p))
    obtain ⟨W, F, hWn, hW_nn, hW_anti, hsum_eq, hW_sum_le1, hW_sq_le, hBk_ex⟩ :=
      exists_erase_zero_rearrangement hlam f_val
    let K_lin : ℝ := a ^ (-(bourgainExp / 2)) + a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2))
    let G : ℕ → ℝ := fun j ↦
      C_sub * a ^ (3 / 2 : ℝ) * (K_lin * (j : ℝ) + (j : ℝ) ^ (1 - bourgainExp / 2))
    have hG0 : G 0 = 0 := by dsimp only [G]; rw [Nat.cast_zero, mul_zero, zero_add,
      Real.zero_rpow (by rw [bourgainExp_def]; norm_num), mul_zero]
    have hpref : ∀ k < n, ∑ i ∈ range (k + 1), F i ≤ G (k + 1) := fun k hk ↦ by
      obtain ⟨Bk, h0Bk, hBk_card, hBk_sum⟩ := hBk_ex k hk
      rw [hBk_sum]; simpa [G, K_lin, hBk_card] using hSub p A Bk hAne h0Bk
    have hW_rpow := sum_weighted_rpow_neg_half_le n W hL2_pos hW_nn hW_sum_le1 hW_sq_le
    have hdiff_le : ∀ k : ℕ, G (k + 1) - G k ≤
        C_sub * a ^ (3 / 2 : ℝ) * (K_lin + ((k : ℝ) + 1) ^ (-(bourgainExp / 2))) := fun k ↦ by
      have hpow_diff : ((k + 1 : ℕ) : ℝ) ^ (1 - bourgainExp / 2) -
          (k : ℝ) ^ (1 - bourgainExp / 2) ≤ ((k : ℝ) + 1) ^ (-(bourgainExp / 2)) := by
        simpa [Nat.cast_add, Nat.cast_one, show (1 - bourgainExp / 2) - 1 = -(bourgainExp / 2) by
          ring] using rpow_succ_sub_le (k := k) (α := 1 - bourgainExp / 2)
            (by rw [bourgainExp_def]; norm_num) (by rw [bourgainExp_def]; norm_num)
      rw [show G (k + 1) - G k = C_sub * a ^ (3 / 2 : ℝ) *
          (K_lin + (((k + 1 : ℕ) : ℝ) ^ (1 - bourgainExp / 2) - (k : ℝ) ^ (1 - bourgainExp / 2))) by
        dsimp only [G]; push_cast; ring]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hpow_diff K_lin) (by positivity)
    have hlin_sum : ∑ k ∈ range n, W k * F k ≤
        C_sub * a ^ (3 / 2 : ℝ) * (K_lin + 3 * (zmodL2Norm lam) ^ bourgainExp) := by
      refine ((sum_antitone_mul_le_of_prefix_le n W F G hWn hW_anti hG0 hpref).trans
        (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdiff_le k) (hW_nn k))).trans ?_
      simp_rw [show ∀ k, W k * (C_sub * a ^ (3 / 2 : ℝ) *
          (K_lin + ((k : ℝ) + 1) ^ (-(bourgainExp / 2)))) =
          C_sub * a ^ (3 / 2 : ℝ) * (W k * K_lin + W k * ((k : ℝ) + 1) ^ (-(bourgainExp / 2)))
          from fun _ ↦ by ring]
      rw [← mul_sum, sum_add_distrib, ← sum_mul]; exact mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_right hW_sum_le1 (show 0 ≤ K_lin by positivity)])
        (by positivity)
    have hK_eq : K_lin = (a ^ (-(1 / 2 : ℝ))) ^ bourgainExp +
        (a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ))) ^ bourgainExp := by
      dsimp only [K_lin]; rw [← Real.rpow_mul ha.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha.le, ← Real.rpow_mul hq.le]
      congr 1; · congr 1; ring
      · congr 1 <;> (congr 1; ring)
    have h3sum := rpow_three_sum_le hL2_pos.le (show 0 ≤ a ^ (-(1 / 2 : ℝ)) by positivity)
      (show 0 ≤ a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ)) by positivity) bourgainExp_pos.le
    have hcomb : K_lin + 3 * (zmodL2Norm lam) ^ bourgainExp ≤ 9 * (zmodL2Norm lam +
        a ^ (-(1 / 2 : ℝ)) + a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ))) ^ bourgainExp := by
      rw [hK_eq]; linarith [show 0 ≤ (a ^ (-(1 / 2 : ℝ))) ^ bourgainExp by positivity,
        show 0 ≤ (a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ))) ^ bourgainExp by positivity]
    rw [hsum_eq]
    exact hlin_sum.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))

/-! ### 4. Two-Measure Dilation Convolution Bound -/
private lemma zmodL2Norm_add_le {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    zmodL2Norm (f + g) ≤ zmodL2Norm f + zmodL2Norm g := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ f g
  rw [← zmodL2Norm_sq f, ← zmodL2Norm_sq g, ← mul_pow] at hcs
  have hinner : ∑ x : ZMod p, f x * g x ≤ zmodL2Norm f * zmodL2Norm g := by
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (mul_nonneg (zmodL2Norm_nonneg f) (zmodL2Norm_nonneg g))] at hsqrt
    exact (le_abs_self _).trans hsqrt
  have hsq : ∑ x : ZMod p, (f x + g x) ^ 2 ≤ (zmodL2Norm f + zmodL2Norm g) ^ 2 := by
    have hexp : ∑ x : ZMod p, (f x + g x) ^ 2 =
        (zmodL2Norm f) ^ 2 + 2 * (∑ x : ZMod p, f x * g x) + (zmodL2Norm g) ^ 2 := by
      simp_rw [add_sq, sum_add_distrib, zmodL2Norm_sq]
      congr 1; congr 1; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    linarith [show (zmodL2Norm f + zmodL2Norm g) ^ 2 =
      (zmodL2Norm f) ^ 2 + 2 * (zmodL2Norm f * zmodL2Norm g) + (zmodL2Norm g) ^ 2 by ring]
  rw [zmodL2Norm_def, ← Real.sqrt_sq (add_nonneg (zmodL2Norm_nonneg f) (zmodL2Norm_nonneg g))]
  exact Real.sqrt_le_sqrt hsq

private lemma zmodL2Norm_add5_le {p : ℕ} [NeZero p] (f₁ f₂ f₃ f₄ f₅ : ZMod p → ℝ) :
    zmodL2Norm (f₁ + f₂ + f₃ + f₄ + f₅) ≤
      zmodL2Norm f₁ + zmodL2Norm f₂ + zmodL2Norm f₃ + zmodL2Norm f₄ + zmodL2Norm f₅ := by
  linarith [zmodL2Norm_add_le (f₁ + f₂ + f₃ + f₄) f₅, zmodL2Norm_add_le (f₁ + f₂ + f₃) f₄,
    zmodL2Norm_add_le (f₁ + f₂) f₃, zmodL2Norm_add_le f₁ f₂]

private lemma zmodL2Norm_mono_of_nonneg {p : ℕ} [NeZero p] {f g : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) : zmodL2Norm f ≤ zmodL2Norm g :=
  Real.sqrt_le_sqrt (sum_le_sum fun x _ ↦ pow_le_pow_left₀ (hf x) (hfg x) 2)

/-- Positive homogeneity of `zmodL2Norm` under nonnegative scalar multiplication. -/
lemma zmodL2Norm_const_mul_of_nonneg {p : ℕ} [NeZero p] {c : ℝ} (hc : 0 ≤ c)
    (f : ZMod p → ℝ) : zmodL2Norm (fun x ↦ c * f x) = c * zmodL2Norm f := by
  simp_rw [zmodL2Norm_def, mul_pow, ← mul_sum]; rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma rpow_add_le_add_rpow {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (x + y) ^ r ≤ x ^ r + y ^ r := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · rw [show x = 0 by linarith, show y = 0 by linarith, add_zero, Real.zero_rpow hr0.ne', add_zero]
  · have ht1 := self_le_rpow_of_mem_unit (div_nonneg hx hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hr0 hr1
    have ht2 := self_le_rpow_of_mem_unit (div_nonneg hy hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hr0 hr1
    have hsum : 1 ≤ (x / (x + y)) ^ r + (y / (x + y)) ^ r := by
      linarith [show x / (x + y) + y / (x + y) = 1 by rw [← add_div, div_self hpos.ne']]
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hpos.le r)
    rwa [mul_one, mul_add, Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le,
      mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at hmul

private lemma prob_dilation_mid_algebra {C₁ u v q a D : ℝ}
    (hC₁ : 0 < C₁) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q) (ha : 0 ≤ a) (hD1 : 1 ≤ D)
    (ha_le : a ≤ v ^ (-2 : ℝ) * D ^ 2) :
    (v ^ 2 * D) ^ 2 * (C₁ * (u + a ^ (-(1 / 2 : ℝ)) +
        a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ))) ^ bourgainExp * a ^ (3 / 2 : ℝ)) ≤
      C₁ * D ^ 6 * v * (u ^ bourgainExp + v ^ bourgainExp +
        v ^ (-bourgainExp) * q ^ (-(bourgainExp / 2))) := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · rw [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, mul_zero]; positivity
  · have hc0_le1 : bourgainExp ≤ 1 := by rw [bourgainExp_def]; norm_num
    have hD_pos : 0 < D := by linarith
    have hsub1 : (u + a ^ (-(1 / 2 : ℝ)) + a ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ))) ^ bourgainExp ≤
        u ^ bourgainExp + a ^ (-(bourgainExp / 2)) +
          a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)) := by
      refine ((rpow_add_le_add_rpow (add_nonneg hu.le (by positivity))
        (by positivity) bourgainExp_pos hc0_le1).trans
        (add_le_add (rpow_add_le_add_rpow hu.le (by positivity) bourgainExp_pos hc0_le1)
          le_rfl)).trans_eq ?_
      rw [← Real.rpow_mul ha.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha.le, ← Real.rpow_mul hq.le]
      congr 1; · congr 2; ring
      · congr 1 <;> (congr 1; ring)
    have hU_term : ∀ e : ℝ, 0 ≤ e → 2 + 2 * e ≤ 6 →
        v ^ 4 * D ^ 2 * a ^ e ≤ D ^ 6 * v * v ^ (3 - 2 * e) := fun e he he6 ↦ by
      have ha_e : a ^ e ≤ v ^ (-2 * e) * D ^ (2 * e) :=
        (Real.rpow_le_rpow ha.le ha_le he).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hv.le,
            ← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le, show ((2 : ℕ) : ℝ) = 2 by norm_num])
      have hDe : D ^ (2 + 2 * e) ≤ D ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 he6
      calc v ^ 4 * D ^ 2 * a ^ e
        _ ≤ v ^ 4 * D ^ 2 * (v ^ (-2 * e) * D ^ (2 * e)) :=
            mul_le_mul_of_nonneg_left ha_e (by positivity)
        _ = v * v ^ (3 - 2 * e) * D ^ (2 + 2 * e) := by
            rw [← Real.rpow_natCast v 4, ← Real.rpow_natCast D 2,
              show ((4 : ℕ) : ℝ) = 4 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num,
              show v ^ (4 : ℝ) * D ^ (2 : ℝ) * (v ^ (-2 * e) * D ^ (2 * e)) =
                (v ^ (4 : ℝ) * v ^ (-2 * e)) * (D ^ (2 : ℝ) * D ^ (2 * e)) by ring,
              rpow_mul_rpow_eq hv (1 + (3 - 2 * e)) (by ring),
              ← rpow_mul_rpow_eq hv (1 + (3 - 2 * e)) rfl, Real.rpow_one,
              rpow_mul_rpow_eq hD_pos (2 + 2 * e) rfl]
        _ ≤ v * v ^ (3 - 2 * e) * D ^ (6 : ℝ) := mul_le_mul_of_nonneg_left hDe (by positivity)
        _ = D ^ 6 * v * v ^ (3 - 2 * e) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have ht1 : v ^ 4 * D ^ 2 * (u ^ bourgainExp * a ^ (3 / 2 : ℝ)) ≤
        D ^ 6 * v * u ^ bourgainExp := by
      have h := mul_le_mul_of_nonneg_right (hU_term (3 / 2) (by norm_num) (by norm_num))
        (show 0 ≤ u ^ bourgainExp by positivity)
      rw [show (3 - 2 * (3 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one] at h; linarith
    have ht2 : v ^ 4 * D ^ 2 * (a ^ (-(bourgainExp / 2)) * a ^ (3 / 2 : ℝ)) ≤
        D ^ 6 * v * v ^ bourgainExp := by
      rw [rpow_mul_rpow_eq ha ((3 - bourgainExp) / 2) (by ring)]
      exact (hU_term ((3 - bourgainExp) / 2) (by rw [bourgainExp_def]; norm_num)
        (by rw [bourgainExp_def]; norm_num)).trans_eq (by congr 1; congr 1; ring)
    have ht3 : v ^ 4 * D ^ 2 *
        (a ^ (bourgainExp / 2) * q ^ (-(bourgainExp / 2)) * a ^ (3 / 2 : ℝ)) ≤
        D ^ 6 * v * (v ^ (-bourgainExp) * q ^ (-(bourgainExp / 2))) := by
      rw [mul_right_comm (a ^ (bourgainExp / 2)),
        rpow_mul_rpow_eq ha ((3 + bourgainExp) / 2) (by ring), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hU_term ((3 + bourgainExp) / 2)
        (by rw [bourgainExp_def]; norm_num) (by rw [bourgainExp_def]; norm_num))
        (by positivity)).trans_eq (by
          rw [show 3 - 2 * ((3 + bourgainExp) / 2) = -bourgainExp by ring]; ring)
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub1 hC₁.le)
        (show 0 ≤ a ^ (3 / 2 : ℝ) by positivity)) (sq_nonneg (v ^ 2 * D))
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) hC₁.le]

private lemma exists_levelSet_truncation_decomp {p : ℕ} [Fact p.Prime] {μ : ZMod p → ℝ}
    (hμ : IsZModProbMeasure μ) {D : ℝ} (hD1 : 1 ≤ D) :
    ∃ (A_mid : Finset (ZMod p)) (μ_mid : ZMod p → ℝ),
      (#A_mid : ℝ) ≤ (zmodL2Norm μ) ^ (-2 : ℝ) * D ^ 2 ∧
      (∀ b ∈ univ.erase (0 : ZMod p), zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ)) ≤
        4 * D⁻¹ * zmodL2Norm μ + zmodL2Norm (zmodConv μ_mid (zmodDilateMeasure b μ_mid))) ∧
      (∀ b ∈ univ.erase (0 : ZMod p), zmodL2Norm (zmodConv μ_mid (zmodDilateMeasure b μ_mid)) ≤
        ((zmodL2Norm μ) ^ 2 * D) ^ 2 * zmodL2Norm
          (zmodConv (zmodIndicator A_mid) (zmodIndicator (zmodDilateSet b A_mid)))) := by
  classical
  let L_mu : ℝ := zmodL2Norm μ; obtain ⟨hL_mu_pos, _⟩ := zmodL2Norm_pos_and_le_one hμ
  have hD_pos : 0 < D := by linarith
  let M2 : ℝ := L_mu ^ 2; have hM2_pos : 0 < M2 := by positivity
  have hM2_eq : M2 = ∑ x : ZMod p, (μ x) ^ 2 := zmodL2Norm_sq μ
  have hcut_ord : M2 * D ^ (-2 : ℝ) ≤ M2 * D := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one D)) hM2_pos.le
  let A_mid : Finset (ZMod p) := univ.filter fun x ↦ M2 * D ^ (-2 : ℝ) ≤ μ x ∧ μ x < M2 * D
  let μ_minus : ZMod p → ℝ := fun x ↦ if M2 * D ≤ μ x then μ x else 0
  let μ_plus : ZMod p → ℝ := fun x ↦ if μ x < M2 * D ^ (-2 : ℝ) then μ x else 0
  let μ_mid : ZMod p → ℝ := fun x ↦ if x ∈ A_mid then μ x else 0
  have hdecomp : ∀ x : ZMod p, μ x = μ_minus x + μ_plus x + μ_mid x := fun x ↦ by
    simp only [μ_minus, μ_plus, μ_mid, A_mid, mem_filter, mem_univ, true_and]
    by_cases h1 : M2 * D ≤ μ x
    · simp only [h1, not_lt.mpr (hcut_ord.trans h1),
        show ¬ (M2 * D ^ (-2 : ℝ) ≤ μ x ∧ μ x < M2 * D) from fun h ↦ not_lt.mpr h1 h.2,
        ↓reduceIte]; ring
    · push Not at h1; by_cases h2 : μ x < M2 * D ^ (-2 : ℝ)
      · simp only [not_le.mpr h1, h2,
          show ¬ (M2 * D ^ (-2 : ℝ) ≤ μ x ∧ μ x < M2 * D) from fun h ↦ not_le.mpr h2 h.1,
          ↓reduceIte]; ring
      · push Not at h2; simp only [not_le.mpr h1, not_lt.mpr h2, h2, h1, and_self, ↓reduceIte]; ring
  have hL1_minus : zmodL1Norm μ_minus ≤ D⁻¹ := by
    have hsum_le : (M2 * D) * zmodL1Norm μ_minus ≤ M2 := by
      rw [zmodL1Norm_def, mul_sum]; nth_rw 2 [hM2_eq]; refine sum_le_sum fun x _ ↦ ?_
      dsimp only [μ_minus]; split_ifs with hx
      · rw [abs_of_nonneg (hμ.1 x), sq]; exact mul_le_mul_of_nonneg_right hx (hμ.1 x)
      · rw [abs_zero, mul_zero]; exact sq_nonneg _
    exact (by field_simp [hM2_pos.ne', hD_pos.ne'] :
      zmodL1Norm μ_minus = (M2 * D)⁻¹ * ((M2 * D) * zmodL1Norm μ_minus)).trans_le
      ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hM2_pos.ne']))
  have hL2_plus : zmodL2Norm μ_plus ≤ L_mu * D⁻¹ := by
    have hsq_le : ∑ x : ZMod p, (μ_plus x) ^ 2 ≤ (L_mu * D⁻¹) ^ 2 :=
      (sum_le_sum (g := fun x ↦ M2 * D ^ (-2 : ℝ) * μ x) fun x _ ↦ by
        dsimp only [μ_plus]; split_ifs with hx
        · rw [sq]; exact mul_le_mul_of_nonneg_right hx.le (hμ.1 x)
        · rw [zero_pow two_ne_zero]; exact mul_nonneg
            (mul_nonneg hM2_pos.le (Real.rpow_nonneg hD_pos.le _)) (hμ.1 x)).trans_eq (by
        rw [← mul_sum, hμ.2, mul_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hD_pos.le, Real.rpow_natCast]; dsimp only [M2]; ring)
    rw [zmodL2Norm_def, ← Real.sqrt_sq (mul_nonneg hL_mu_pos.le (inv_nonneg.mpr hD_pos.le))]
    exact Real.sqrt_le_sqrt hsq_le
  have hmid_nn : ∀ x, 0 ≤ μ_mid x := fun x ↦ by dsimp only [μ_mid]; split_ifs <;> simp [hμ.1 x]
  have hL1_mid : zmodL1Norm μ_mid ≤ 1 := by
    rw [zmodL1Norm_def, ← hμ.2]; exact sum_le_sum fun x _ ↦ by
      dsimp only [μ_mid]; split_ifs <;> simp [abs_of_nonneg (hμ.1 x), hμ.1 x]
  have hL2_mid : zmodL2Norm μ_mid ≤ L_mu :=
    zmodL2Norm_mono_of_nonneg hmid_nn fun x ↦ by dsimp only [μ_mid]; split_ifs <;> simp [hμ.1 x]
  refine ⟨A_mid, μ_mid, ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hmass : (#A_mid : ℝ) * (M2 * D ^ (-2 : ℝ)) ≤ 1 :=
      (by rw [sum_const, nsmul_eq_mul] :
        (#A_mid : ℝ) * (M2 * D ^ (-2 : ℝ)) = ∑ _ ∈ A_mid, M2 * D ^ (-2 : ℝ)).trans_le
        ((sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.1).trans
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hμ.1 x).trans_eq hμ.2))
    have hcancel : (L_mu ^ (-2 : ℝ) * D ^ 2) * (M2 * D ^ (-2 : ℝ)) = 1 := by
      dsimp only [M2]; rw [show (L_mu ^ (-2 : ℝ) * D ^ 2) * (L_mu ^ 2 * D ^ (-2 : ℝ)) =
          (L_mu ^ 2 * L_mu ^ (-2 : ℝ)) * (D ^ 2 * D ^ (-2 : ℝ)) by ring,
        pow_mul_rpow_eq hL_mu_pos 2 0 (by norm_num), pow_mul_rpow_eq hD_pos 2 0 (by norm_num),
        Real.rpow_zero, Real.rpow_zero, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hmass (show 0 ≤ L_mu ^ (-2 : ℝ) * D ^ 2 by positivity)]
  · have hb0 : b ≠ 0 := (mem_erase.mp hb).1
    have hsplit : zmodConv μ (zmodDilateMeasure b μ) =
        zmodConv μ_minus (zmodDilateMeasure b μ) + zmodConv μ_plus (zmodDilateMeasure b μ) +
          zmodConv μ_mid (zmodDilateMeasure b μ_minus) +
          zmodConv μ_mid (zmodDilateMeasure b μ_plus) +
          zmodConv μ_mid (zmodDilateMeasure b μ_mid) := by
      funext x; simp only [Pi.add_apply, zmodConv_def, zmodDilateMeasure_apply_of_ne_zero hb0]
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ by rw [hdecomp y, hdecomp (b⁻¹ * (x - y))]; ring
    have htri := zmodL2Norm_add5_le (zmodConv μ_minus (zmodDilateMeasure b μ))
      (zmodConv μ_plus (zmodDilateMeasure b μ)) (zmodConv μ_mid (zmodDilateMeasure b μ_minus))
      (zmodConv μ_mid (zmodDilateMeasure b μ_plus)) (zmodConv μ_mid (zmodDilateMeasure b μ_mid))
    have hb1 : zmodL2Norm (zmodConv μ_minus (zmodDilateMeasure b μ)) ≤ D⁻¹ * L_mu :=
      (zmodL2Norm_zmodConv_le_l1_mul_l2 _ _).trans (by
        rw [zmodL2Norm_zmodDilateMeasure hb0]
        exact mul_le_mul_of_nonneg_right hL1_minus hL_mu_pos.le)
    have hb2 : zmodL2Norm (zmodConv μ_plus (zmodDilateMeasure b μ)) ≤ D⁻¹ * L_mu :=
      (zmodL2Norm_zmodConv_le_l2_mul_l1 _ _).trans
        (by rw [zmodL1Norm_zmodDilateMeasure hb0, zmodL1Norm_of_isZModProbMeasure hμ]; linarith)
    have hb3 : zmodL2Norm (zmodConv μ_mid (zmodDilateMeasure b μ_minus)) ≤ D⁻¹ * L_mu :=
      (zmodL2Norm_zmodConv_le_l2_mul_l1 _ _).trans (by
        rw [zmodL1Norm_zmodDilateMeasure hb0]
        exact (mul_le_mul hL2_mid hL1_minus (zmodL1Norm_nonneg _) hL_mu_pos.le).trans_eq
          (mul_comm _ _))
    have hb4 : zmodL2Norm (zmodConv μ_mid (zmodDilateMeasure b μ_plus)) ≤ D⁻¹ * L_mu :=
      (zmodL2Norm_zmodConv_le_l1_mul_l2 _ _).trans (by
        rw [zmodL2Norm_zmodDilateMeasure hb0]
        exact (mul_le_mul hL1_mid hL2_plus (zmodL2Norm_nonneg _) zero_le_one).trans_eq (by ring))
    rw [hsplit]; dsimp only [L_mu] at hb1 hb2 hb3 hb4 ⊢; linarith
  · have hb0 : b ≠ 0 := (mem_erase.mp hb).1
    let K : ℝ := L_mu ^ 2 * D; have hK : 0 ≤ K := by positivity
    have hle : ∀ x : ZMod p, μ_mid x ≤ K * zmodIndicator A_mid x := fun x ↦ by
      dsimp only [μ_mid, zmodIndicator_def, K, M2] at *; split_ifs with hx
      · rw [mul_one]; exact (mem_filter.mp hx).2.2.le
      · rw [mul_zero]
    have hdil_ind : ∀ x : ZMod p,
        zmodIndicator A_mid (b⁻¹ * x) = zmodIndicator (zmodDilateSet b A_mid) x := fun x ↦ by
      have hiff : b⁻¹ * x ∈ A_mid ↔ ∃ a ∈ A_mid, b * a = x :=
        ⟨fun h ↦ ⟨b⁻¹ * x, h, mul_inv_cancel_left₀ hb0 x⟩,
         fun ⟨a, ha, hba⟩ ↦ by rwa [← hba, inv_mul_cancel_left₀ hb0]⟩
      simp [zmodIndicator_def, mem_zmodDilateSet_iff, hiff]
    rw [← zmodL2Norm_const_mul_of_nonneg (sq_nonneg K)]
    refine zmodL2Norm_mono_of_nonneg (fun x ↦ ?_) fun x ↦ ?_
    · simp only [zmodConv_def, zmodDilateMeasure_apply_of_ne_zero hb0]
      exact sum_nonneg fun y _ ↦ mul_nonneg (hmid_nn y) (hmid_nn _)
    · simp only [zmodConv_def, zmodDilateMeasure_apply_of_ne_zero hb0, mul_sum]
      refine sum_le_sum fun y _ ↦ ?_
      have hy2 := hle (b⁻¹ * (x - y)); rw [hdil_ind] at hy2
      have hind_nn : 0 ≤ zmodIndicator A_mid y := by
        dsimp only [zmodIndicator_def]; split_ifs <;> norm_num
      exact (mul_le_mul (hle y) hy2 (hmid_nn _) (mul_nonneg hK hind_nn)).trans_eq (by ring)

/-- Unconditional two-measure prime-field dilation convolution `L²` bound with saving exponent
`bourgainExp / 7`. -/
theorem exists_probMeasure_dilation_conv_l2_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (p : ℕ) [Fact p.Prime] (lam μ : ZMod p → ℝ),
      IsZModProbMeasure lam → IsZModProbMeasure μ →
        (∑ b ∈ Finset.univ.erase (0 : ZMod p),
          lam b * zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ))) ≤
          C₂ * (zmodL2Norm lam + zmodL2Norm μ +
            (zmodL2Norm μ)⁻¹ * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (bourgainExp / 7) *
            zmodL2Norm μ := by
  obtain ⟨C₁, hC₁, hInd⟩ := exists_probMeasure_indicator_conv_l2_bound
  refine ⟨3 * (4 + C₁), by positivity, fun p _ lam μ hlam hμ ↦ ?_⟩
  obtain ⟨hu_pos, _⟩ := zmodL2Norm_pos_and_le_one hlam
  obtain ⟨hv_pos, _⟩ := zmodL2Norm_pos_and_le_one hμ
  set u : ℝ := zmodL2Norm lam; set v : ℝ := zmodL2Norm μ; set q : ℝ := (p : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlam_sum_le1 : ∑ b ∈ univ.erase (0 : ZMod p), lam b ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hlam.1 x).trans_eq hlam.2
  let S : ℝ := u ^ bourgainExp + v ^ bourgainExp + v ^ (-bourgainExp) * q ^ (-(bourgainExp / 2))
  let B_base : ℝ := u + v + v⁻¹ * q ^ (-(1 / 2 : ℝ))
  have hS_pos : 0 < S := by positivity
  have hB_pos : 0 < B_base := by positivity
  have hS_le_B : S ^ (1 / 7 : ℝ) ≤ 3 * B_base ^ (bourgainExp / 7) := by
    have hS3 : S ≤ 3 * B_base ^ bourgainExp := by
      dsimp only [S, B_base]; rw [show v ^ (-bourgainExp) * q ^ (-(bourgainExp / 2)) =
          (v⁻¹ * q ^ (-(1 / 2 : ℝ))) ^ bourgainExp by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one v,
          ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul hq_pos.le]; congr 1 <;> (congr 1; ring)]
      exact rpow_three_sum_le hu_pos.le hv_pos.le (by positivity) bourgainExp_pos.le
    have h3_pow : (3 : ℝ) ^ (1 / 7 : ℝ) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 3)
    exact ((Real.rpow_le_rpow hS_pos.le hS3 (by norm_num)).trans_eq (by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hB_pos.le]
      congr 2; ring)).trans (mul_le_mul_of_nonneg_right h3_pow (by positivity))
  by_cases hS1 : 1 ≤ S
  · have hyoung : ∀ b ∈ univ.erase (0 : ZMod p),
        zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ)) ≤ v := fun b hb ↦
      (zmodL2Norm_zmodConv_le_l1_mul_l2 μ _).trans_eq (by
        rw [zmodL1Norm_of_isZModProbMeasure hμ,
          zmodL2Norm_zmodDilateMeasure (mem_erase.mp hb).1, one_mul])
    have h1_le_S7 : 1 ≤ S ^ (1 / 7 : ℝ) :=
      (Real.one_rpow (1 / 7 : ℝ)).symm.trans_le (Real.rpow_le_rpow zero_le_one hS1 (by norm_num))
    exact (((sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hyoung b hb) (hlam.1 b)).trans_eq
      (sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right hlam_sum_le1 hv_pos.le)).trans
      ((mul_le_mul_of_nonneg_right (h1_le_S7.trans hS_le_B) hv_pos.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          hv_pos.le))
  · push Not at hS1; let D : ℝ := S ^ (-(1 / 7 : ℝ))
    have hD1 : 1 ≤ D := (Real.one_rpow (-(1 / 7 : ℝ))).symm.trans_le
      (Real.rpow_le_rpow_of_nonpos hS_pos hS1.le (by norm_num))
    obtain ⟨A_mid, μ_mid, haR_le, hpt_conv, hmid_dom⟩ := exists_levelSet_truncation_decomp hμ hD1
    change (#A_mid : ℝ) ≤ v ^ (-2 : ℝ) * D ^ 2 at haR_le
    have hmid_sum : (∑ b ∈ univ.erase (0 : ZMod p),
        lam b * zmodL2Norm (zmodConv μ_mid (zmodDilateMeasure b μ_mid))) ≤ C₁ * D ^ 6 * v * S :=
      ((sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hmid_dom b hb) (hlam.1 b)).trans_eq
        (by dsimp only [v]; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring)).trans
        ((mul_le_mul_of_nonneg_left (hInd p A_mid lam hlam) (by positivity)).trans
          (prob_dilation_mid_algebra hC₁ hu_pos hv_pos hq_pos (Nat.cast_nonneg _) hD1 haR_le))
    have hD_inv : D⁻¹ = S ^ (1 / 7 : ℝ) := by dsimp only [D]; rw [Real.rpow_neg hS_pos.le, inv_inv]
    have hD6_S : D ^ 6 * S = S ^ (1 / 7 : ℝ) := by
      dsimp only [D]; rw [← Real.rpow_natCast (S ^ _) 6, ← Real.rpow_mul hS_pos.le,
        show -(1 / 7 : ℝ) * ((6 : ℕ) : ℝ) = -(6 / 7 : ℝ) by norm_num,
        ← rpow_mul_rpow_eq hS_pos (1 / 7) (show -(6 / 7 : ℝ) + 1 = 1 / 7 by norm_num),
        Real.rpow_one]
    calc (∑ b ∈ univ.erase (0 : ZMod p), lam b * zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ)))
      _ ≤ (∑ b ∈ univ.erase (0 : ZMod p), lam b) * (4 * D⁻¹ * v) + ∑ b ∈ univ.erase (0 : ZMod p),
            lam b * zmodL2Norm (zmodConv μ_mid (zmodDilateMeasure b μ_mid)) :=
          (sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hpt_conv b hb) (hlam.1 b)).trans_eq
            (by dsimp only [v]; simp_rw [mul_add, sum_add_distrib, ← sum_mul])
      _ ≤ 1 * (4 * D⁻¹ * v) + C₁ * D ^ 6 * v * S :=
          add_le_add (mul_le_mul_of_nonneg_right hlam_sum_le1 (by positivity)) hmid_sum
      _ = (4 + C₁) * S ^ (1 / 7 : ℝ) * v := by
          rw [hD_inv, show C₁ * D ^ 6 * v * S = C₁ * (D ^ 6 * S) * v by ring, hD6_S]; ring
      _ ≤ (4 + C₁) * (3 * B_base ^ (bourgainExp / 7)) * v := by gcongr
      _ = 3 * (4 + C₁) * B_base ^ (bourgainExp / 7) * v := by ring

/-! ### 5. Concrete Witness on `ZMod 5` -/

/-- Concrete `[Nontrivial]` prime-field witness on `ZMod 5` certifying non-vacuity and strict
positivity for dilation additive energy, indicator functions, pushforward dilations, and
probability-measure convolutions. -/
theorem dilationMeasureEnergy_witness_zmod5 :
    let A : Finset (ZMod 5) := {0, 1}
    let B : Finset (ZMod 5) := {1, 2}
    let μ : ZMod 5 → ℝ := fun x ↦ if x ∈ A then 1 / 2 else 0
    Nontrivial (ZMod 5) ∧ (0 : ZMod 5) ∉ B ∧ B.Nonempty ∧ B.card ≤ A.card ∧
      IsZModProbMeasure μ ∧ zmodL1Norm μ = 1 ∧ 0 < bourgainExp ∧
      0 < ∑ b ∈ B, Finset.addEnergy A (zmodDilateSet b A) ∧
      0 < ∑ b ∈ Finset.univ.erase (0 : ZMod 5),
        μ b * zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ)) := by
  intro A B μ
  have hm0 : (0 : ZMod 5) ∈ A := by decide
  have hm1 : (1 : ZMod 5) ∈ A := by decide
  have hprob : IsZModProbMeasure μ := (isZModProbMeasure_def μ).mpr
    ⟨fun x ↦ by dsimp only [μ]; split_ifs <;> norm_num, by
      rw [sum_ite_mem, univ_inter, sum_const, show #A = 2 by decide]; norm_num⟩
  have hE_pos : 0 < ∑ b ∈ B, Finset.addEnergy A (zmodDilateSet b A) :=
    lt_of_lt_of_le (Finset.addEnergy_pos ⟨0, hm0⟩ ⟨1 * 0, mem_zmodDilateSet_iff.mpr ⟨0, hm0, rfl⟩⟩)
      (single_le_sum (f := fun b ↦ Finset.addEnergy A (zmodDilateSet b A))
        (fun _ _ ↦ Nat.zero_le _) (by decide : (1 : ZMod 5) ∈ B))
  have hconv_pos : 0 < ∑ b ∈ univ.erase (0 : ZMod 5),
      μ b * zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ)) := by
    have h1_ne : (1 : ZMod 5) ≠ 0 := by decide
    have hμ0 : μ 0 = 1 / 2 := by simp only [μ, hm0, ↓reduceIte]
    have hμ1 : μ 1 = 1 / 2 := by simp only [μ, hm1, ↓reduceIte]
    have h0_le := single_le_sum (f := fun y : ZMod 5 ↦ μ y * zmodDilateMeasure 1 μ (0 - y))
      (fun y _ ↦ mul_nonneg (hprob.1 y) (by
        rw [zmodDilateMeasure_apply_of_ne_zero h1_ne]; exact hprob.1 _)) (mem_univ 0)
    rw [sub_self, hμ0, zmodDilateMeasure_apply_of_ne_zero h1_ne, inv_one, one_mul, hμ0] at h0_le
    have hl2_pos : 0 < zmodL2Norm (zmodConv μ (zmodDilateMeasure 1 μ)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos (by rw [zmodConv_def]; linarith))
        (single_le_sum (f := fun x : ZMod 5 ↦ (zmodConv μ (zmodDilateMeasure 1 μ) x) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ 0)))
    exact lt_of_lt_of_le (by rw [hμ1]; linarith : 0 < μ 1 * zmodL2Norm _)
      (single_le_sum (f := fun b : ZMod 5 ↦ μ b * zmodL2Norm (zmodConv μ (zmodDilateMeasure b μ)))
        (fun b _ ↦ mul_nonneg (hprob.1 b) (zmodL2Norm_nonneg _))
        (by decide : (1 : ZMod 5) ∈ univ.erase 0))
  exact ⟨inferInstance, by decide, ⟨1, by decide⟩, by decide, hprob,
    zmodL1Norm_of_isZModProbMeasure hprob, bourgainExp_pos, hE_pos, hconv_pos⟩

end FlatExponentialSum
