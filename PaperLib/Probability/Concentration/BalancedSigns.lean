module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian

/-!
# Balanced Sign Vectors and Khintchine Moment Inequalities

Balanced `±1`-valued sign vectors on finite domains of even cardinality, their coordinate-swap
symmetries and subset-averaging identities, and the Rademacher $L^k$ Khintchine moment bound:

1. **Balanced sign vectors & finite-type API**: `ProbabilityTheory.BalancedSignVec`, extensionality
   `BalancedSignVec.ext`, projection `BalancedSignVec.coe_mk`, `Fintype` instance, coordinate
   identities (`balancedSignVec_sum_eq_zero`, `balancedSignVec_sq`, `balancedSignVec_abs_le_one`),
   and existence/positivity for even-cardinality domains (`balancedSignVec_nonempty_of_even`,
   `balancedSignVec_card_pos_of_even`).
2. **Coordinate-swap invariance & subset-averaging expectation**: transposition action
   `ProbabilityTheory.balancedSignVecSwap` via `Equiv.swap`, subset-average expectation identity
   `ProbabilityTheory.balancedSignVec_avg_expectation`, coordinate-sum vanishing
   `ProbabilityTheory.balancedSignVec_sum_eval_eq_zero`, and uniform subset-average bound
   `ProbabilityTheory.balancedSignVec_subset_avg_abs_le_one`.
3. **Rademacher Khintchine $L^k$ inequality**: `ProbabilityTheory.rpow_mean_abs_sum_rademacher_le`,
   proved via `HasSubgaussianMGF` on the uniform product probability measure over `ι → Bool`,
   Taylor majorization `Real.pow_div_factorial_le_exp`, and `Nat.factorial_le_pow`.
4. **Concrete `Fin 4` non-vacuity witness**:
   `ProbabilityTheory.exists_nontrivial_balancedSignVec_witness`.

## Main declarations

* `ProbabilityTheory.BalancedSignVec`, `ProbabilityTheory.BalancedSignVec.ext`,
  `ProbabilityTheory.BalancedSignVec.coe_mk`,
  `ProbabilityTheory.instFintypeBalancedSignVec`,
  `ProbabilityTheory.balancedSignVec_eq_one_or_neg_one`,
  `ProbabilityTheory.balancedSignVec_sum_eq_zero`, `ProbabilityTheory.balancedSignVec_sq`,
  `ProbabilityTheory.balancedSignVec_abs_le_one`,
  `ProbabilityTheory.balancedSignVec_nonempty_of_even`,
  `ProbabilityTheory.balancedSignVec_card_pos_of_even`.
* `ProbabilityTheory.balancedSignVecSwap`, `ProbabilityTheory.balancedSignVecSwap_def`,
  `ProbabilityTheory.balancedSignVecSwap_apply`, `ProbabilityTheory.balancedSignVecSwap_self`,
  `ProbabilityTheory.balancedSignVecSwap_comm`,
  `ProbabilityTheory.balancedSignVecSwap_involutive`,
  `ProbabilityTheory.balancedSignVecSwapEquiv`,
  `ProbabilityTheory.balancedSignVec_avg_expectation`,
  `ProbabilityTheory.balancedSignVec_sum_eval_eq_zero`,
  `ProbabilityTheory.balancedSignVec_subset_avg_abs_le_one`.
* `ProbabilityTheory.rpow_mean_abs_sum_rademacher_le`.
* `ProbabilityTheory.exists_nontrivial_balancedSignVec_witness`.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### 1. Balanced Sign Vectors and Basic Properties -/

section BalancedSignVecBasic

/-- A balanced sign vector on a finite type `D`: a map `σ : D → ℝ` taking values in `{1, -1}`
whose entries sum to `0`. -/
@[expose]
def BalancedSignVec (D : Type*) [Fintype D] : Type _ :=
  {σ : D → ℝ // (∀ x, σ x = 1 ∨ σ x = -1) ∧ ∑ x, σ x = 0}

/-- Extensionality for balanced sign vectors: two balanced sign vectors are equal if their
underlying functions agree. -/
@[ext]
theorem BalancedSignVec.ext {D : Type*} [Fintype D] {σ τ : BalancedSignVec D}
    (h : σ.1 = τ.1) : σ = τ :=
  Subtype.ext h

/-- Definitional projection of a constructed `BalancedSignVec`. -/
@[simp]
theorem BalancedSignVec.coe_mk {D : Type*} [Fintype D] (σ : D → ℝ)
    (h : (∀ x, σ x = 1 ∨ σ x = -1) ∧ ∑ x, σ x = 0) :
    (⟨σ, h⟩ : BalancedSignVec D).1 = σ := rfl

private lemma sum_ite_bool_eq_zero_iff {D : Type*} [Fintype D] (f : D → Bool) :
    (∑ x : D, if f x then (1 : ℝ) else -1) = 0 ↔
      (Finset.univ.filter fun x ↦ f x = true).card * 2 = Fintype.card D := by
  classical
  let s : Finset D := Finset.univ.filter fun x ↦ f x = true
  have hterm : ∀ x : D, (if f x then (1 : ℝ) else -1) = (if x ∈ s then (1 : ℝ) else 0) * 2 - 1 :=
    fun x ↦ by cases h : f x <;> simp [s, h]; norm_num
  have hsum : (∑ x : D, if f x then (1 : ℝ) else -1) = (s.card : ℝ) * 2 - Fintype.card D := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp
  rw [hsum, sub_eq_zero]
  exact_mod_cast Iff.rfl

private noncomputable def balancedSignVecEquivBoolSub (D : Type*) [Fintype D] :
    BalancedSignVec D ≃
      {f : D → Bool // (Finset.univ.filter fun x ↦ f x = true).card * 2 = Fintype.card D} where
  toFun σ :=
    ⟨fun x ↦ decide (σ.1 x = 1),
      (sum_ite_bool_eq_zero_iff _).mp <| by
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans σ.2.2
        rcases σ.2.1 x with h | h
        · simp [h]
        · simp [h]; norm_num⟩
  invFun f :=
    ⟨fun x ↦ if f.1 x then 1 else -1,
      fun x ↦ by cases h : f.1 x <;> simp [h],
      (sum_ite_bool_eq_zero_iff f.1).mpr f.2⟩
  left_inv σ := by
    ext x
    rcases σ.2.1 x with h | h
    · simp [h]
    · simp [h]; norm_num
  right_inv f := by
    ext x
    cases h : f.1 x
    · simp only [h, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      norm_num
    · simp [h]

/-- Finite type instance for balanced sign vectors on a finite type with decidable equality. -/
noncomputable instance instFintypeBalancedSignVec (D : Type*) [Fintype D] [DecidableEq D] :
    Fintype (BalancedSignVec D) :=
  Fintype.ofEquiv
    {f : D → Bool // (Finset.univ.filter fun x ↦ f x = true).card * 2 = Fintype.card D}
    { toFun := fun f ↦
        ⟨fun x ↦ if f.1 x then 1 else -1,
          fun x ↦ by cases h : f.1 x <;> simp [h],
          by
            let s : Finset D := Finset.univ.filter fun x ↦ f.1 x = true
            have hterm : ∀ x : D,
                (if f.1 x then (1 : ℝ) else -1) = (if x ∈ s then (1 : ℝ) else 0) * 2 - 1 :=
              fun x ↦ by cases h : f.1 x <;> simp [s, h]; norm_num
            have hsum :
                (∑ x : D, if f.1 x then (1 : ℝ) else -1) = (s.card : ℝ) * 2 - Fintype.card D := by
              simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
              simp
            rw [hsum, sub_eq_zero]
            exact_mod_cast f.2⟩
      invFun := fun σ ↦
        ⟨fun x ↦ decide (σ.1 x = 1), by
          let s : Finset D := Finset.univ.filter fun x ↦ decide (σ.1 x = 1) = true
          have hterm : ∀ x : D,
              σ.1 x = (if x ∈ s then (1 : ℝ) else 0) * 2 - 1 := by
            intro x
            rcases σ.2.1 x with h | h <;> simp [s, h] <;> norm_num
          have hsum : (∑ x : D, σ.1 x) = (s.card : ℝ) * 2 - Fintype.card D := by
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
            simp
          have hzero : (s.card : ℝ) * 2 - Fintype.card D = 0 := hsum.symm.trans σ.2.2
          exact_mod_cast sub_eq_zero.mp hzero⟩
      left_inv := fun f ↦ by
        ext x
        cases h : f.1 x
        · simp only [h, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          norm_num
        · simp [h]
      right_inv := fun σ ↦ by
        ext x
        rcases σ.2.1 x with h | h
        · simp [h]
        · simp [h]; norm_num }

/-- Every coordinate of a balanced sign vector equals `1` or `-1`. -/
theorem balancedSignVec_eq_one_or_neg_one {D : Type*} [Fintype D]
    (σ : BalancedSignVec D) (x : D) : σ.1 x = 1 ∨ σ.1 x = -1 :=
  σ.2.1 x

/-- The coordinates of a balanced sign vector sum to `0`. -/
@[simp, grind =]
theorem balancedSignVec_sum_eq_zero {D : Type*} [Fintype D] (σ : BalancedSignVec D) :
    ∑ x, σ.1 x = 0 :=
  σ.2.2

/-- Every coordinate of a balanced sign vector squares to `1`. -/
@[simp, grind =]
theorem balancedSignVec_sq {D : Type*} [Fintype D] (σ : BalancedSignVec D) (x : D) :
    σ.1 x ^ 2 = 1 := by
  rcases σ.2.1 x with h | h <;> simp [h]

/-- Every coordinate of a balanced sign vector has absolute value at most `1`. -/
theorem balancedSignVec_abs_le_one {D : Type*} [Fintype D] (σ : BalancedSignVec D) (x : D) :
    |σ.1 x| ≤ 1 := by
  rcases σ.2.1 x with h | h <;> simp [h]

/-- Any finite type `D` of even cardinality admits at least one balanced sign vector. -/
theorem balancedSignVec_nonempty_of_even {D : Type*} [Fintype D]
    (heven : Even (Fintype.card D)) : Nonempty (BalancedSignVec D) := by
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card (Fin m ⊕ Fin m) = Fintype.card D := by
    rw [Fintype.card_sum, Fintype.card_fin, hm]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨⟨fun x ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) (e.symm x), ?_, ?_⟩⟩
  · intro x
    rcases h : e.symm x with i | i <;> simp [h]
  · rw [Equiv.sum_comp e.symm (Sum.elim (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ -1)),
      Fintype.sum_sum_type]
    simp

/-- For any finite type `D` of even cardinality, `Fintype.card (BalancedSignVec D)` is
strictly positive. -/
theorem balancedSignVec_card_pos_of_even {D : Type*} [Fintype D] [DecidableEq D]
    (heven : Even (Fintype.card D)) : 0 < Fintype.card (BalancedSignVec D) :=
  Fintype.card_pos_iff.mpr (balancedSignVec_nonempty_of_even heven)

end BalancedSignVecBasic

/-! ### 2. Coordinate Swaps and Subset-Averaging Expectations -/

section SwapAndExpectation

/-- Action of the coordinate transposition `Equiv.swap x y` on a balanced sign vector `σ`. -/
@[expose]
def balancedSignVecSwap {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) (σ : BalancedSignVec D) : BalancedSignVec D :=
  ⟨σ.1 ∘ Equiv.swap x y,
    fun z ↦ σ.2.1 (Equiv.swap x y z),
    (Equiv.sum_comp (Equiv.swap x y) σ.1).trans σ.2.2⟩

/-- Definitional unfolding of `balancedSignVecSwap`. -/
theorem balancedSignVecSwap_def {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) (σ : BalancedSignVec D) :
    balancedSignVecSwap x y σ =
      ⟨σ.1 ∘ Equiv.swap x y,
        fun z ↦ σ.2.1 (Equiv.swap x y z),
        (Equiv.sum_comp (Equiv.swap x y) σ.1).trans σ.2.2⟩ := rfl

/-- Pointwise evaluation of `balancedSignVecSwap`. -/
@[simp, grind =]
theorem balancedSignVecSwap_apply {D : Type*} [Fintype D] [DecidableEq D]
    (x y z : D) (σ : BalancedSignVec D) :
    (balancedSignVecSwap x y σ).1 z = σ.1 (Equiv.swap x y z) := rfl

/-- Swapping a coordinate with itself leaves a balanced sign vector unchanged. -/
@[simp]
theorem balancedSignVecSwap_self {D : Type*} [Fintype D] [DecidableEq D]
    (x : D) (σ : BalancedSignVec D) :
    balancedSignVecSwap x x σ = σ := by
  ext z
  simp

/-- Coordinate transposition on balanced sign vectors is symmetric in `x` and `y`. -/
theorem balancedSignVecSwap_comm {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) (σ : BalancedSignVec D) :
    balancedSignVecSwap x y σ = balancedSignVecSwap y x σ := by
  ext z
  simp [Equiv.swap_comm]

/-- Applying `balancedSignVecSwap x y` twice restores the original balanced sign vector. -/
@[simp]
theorem balancedSignVecSwap_involutive {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) (σ : BalancedSignVec D) :
    balancedSignVecSwap x y (balancedSignVecSwap x y σ) = σ := by
  ext z
  simp

/-- Coordinate transposition `Equiv.swap x y` as an equivalence on `BalancedSignVec D`. -/
@[expose]
def balancedSignVecSwapEquiv {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) : BalancedSignVec D ≃ BalancedSignVec D where
  toFun := balancedSignVecSwap x y
  invFun := balancedSignVecSwap x y
  left_inv := balancedSignVecSwap_involutive x y
  right_inv := balancedSignVecSwap_involutive x y

@[simp]
theorem balancedSignVecSwapEquiv_apply {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) (σ : BalancedSignVec D) :
    balancedSignVecSwapEquiv x y σ = balancedSignVecSwap x y σ := rfl

@[simp]
theorem balancedSignVecSwapEquiv_symm_apply {D : Type*} [Fintype D] [DecidableEq D]
    (x y : D) (σ : BalancedSignVec D) :
    (balancedSignVecSwapEquiv x y).symm σ = balancedSignVecSwap x y σ := rfl

private lemma swap_mem_finset_iff {D : Type*} [DecidableEq D] {S : Finset D}
    {x y : D} (hx : x ∈ S) (hy : y ∈ S) (z : D) :
    Equiv.swap x y z ∈ S ↔ z ∈ S := by
  rcases eq_or_ne z x with rfl | hzx
  · simp [hx, hy]
  · rcases eq_or_ne z y with rfl | hzy
    · simp [hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma sum_finset_balancedSignVecSwap {D : Type*} [Fintype D] [DecidableEq D]
    {S : Finset D} {x y : D} (hx : x ∈ S) (hy : y ∈ S) (σ : BalancedSignVec D) :
    ∑ z ∈ S, (balancedSignVecSwap x y σ).1 z = ∑ z ∈ S, σ.1 z := by
  refine Finset.sum_bij (fun z _ ↦ Equiv.swap x y z)
    (fun z hz ↦ (swap_mem_finset_iff hx hy z).mpr hz)
    (fun z₁ _ z₂ _ h ↦ (Equiv.swap x y).injective h)
    (fun w hw ↦ ⟨Equiv.swap x y w, (swap_mem_finset_iff hx hy w).mpr hw, by simp⟩)
    (fun z _ ↦ rfl)

/-- Swap-invariance expectation identity on `BalancedSignVec D`: for any nonempty `S : Finset D`,
`x₀ ∈ S`, and `g : ℝ → ℝ`, summing `g (avg_S σ) * σ.1 x₀` over all `σ : BalancedSignVec D`
equals summing `g (avg_S σ) * avg_S σ`, where `avg_S σ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x`. -/
theorem balancedSignVec_avg_expectation {D : Type*} [Fintype D] [DecidableEq D]
    {S : Finset D} (hS : S.Nonempty) {x₀ : D} (hx₀ : x₀ ∈ S) (g : ℝ → ℝ) :
    ∑ σ : BalancedSignVec D, g ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) * σ.1 x₀ =
      ∑ σ : BalancedSignVec D,
        g ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) := by
  have hcoord : ∀ x ∈ S,
      (∑ σ : BalancedSignVec D, g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x) =
        ∑ σ : BalancedSignVec D, g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x₀ := by
    intro x hx
    refine Equiv.sum_comp (balancedSignVecSwapEquiv x₀ x)
      (fun σ : BalancedSignVec D ↦ g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsum_s : (∑ z ∈ S, (balancedSignVecSwapEquiv x₀ x σ).1 z) = ∑ z ∈ S, σ.1 z :=
      sum_finset_balancedSignVecSwap hx₀ hx σ
    have hval_x : (balancedSignVecSwapEquiv x₀ x σ).1 x = σ.1 x₀ := by simp
    rw [hsum_s, hval_x]
  have hswap_term : ∀ σ : BalancedSignVec D,
      g ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) =
        (S.card : ℝ)⁻¹ * ∑ x ∈ S, g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x := by
    intro σ
    calc
      g ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x)
        = (g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * (S.card : ℝ)⁻¹) * ∑ x ∈ S, σ.1 x := by ring
      _ = ∑ x ∈ S, (g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * (S.card : ℝ)⁻¹) * σ.1 x :=
          Finset.mul_sum _ _ _
      _ = ∑ x ∈ S, (S.card : ℝ)⁻¹ * (g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x :=
          (Finset.mul_sum _ _ _).symm
  have hSpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  symm
  calc
    ∑ σ : BalancedSignVec D,
        g ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x)
      = ∑ σ : BalancedSignVec D,
          (S.card : ℝ)⁻¹ * ∑ x ∈ S, g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x :=
        Finset.sum_congr rfl fun σ _ ↦ hswap_term σ
    _ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, ∑ σ : BalancedSignVec D,
          g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (S.card : ℝ)⁻¹ * ∑ _x ∈ S, ∑ σ : BalancedSignVec D,
          g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x₀ := by
        congr 1
        exact Finset.sum_congr rfl hcoord
    _ = ∑ σ : BalancedSignVec D, g ((S.card : ℝ)⁻¹ * ∑ z ∈ S, σ.1 z) * σ.1 x₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSpos, one_mul]

/-- For every coordinate `x : D`, the sum of `σ.1 x` over all `σ : BalancedSignVec D` vanishes. -/
@[simp]
theorem balancedSignVec_sum_eval_eq_zero {D : Type*} [Fintype D] [DecidableEq D] (x : D) :
    ∑ σ : BalancedSignVec D, σ.1 x = 0 := by
  let negVec : BalancedSignVec D → BalancedSignVec D := fun σ ↦
    ⟨fun y ↦ -σ.1 y,
      fun y ↦ by rcases σ.2.1 y with h | h <;> simp [h],
      by simp⟩
  have hinv : Function.Involutive negVec := fun σ ↦ by ext y; simp [negVec]
  let e : BalancedSignVec D ≃ BalancedSignVec D := hinv.toPerm
  have hsum : ∑ σ : BalancedSignVec D, σ.1 x = ∑ σ : BalancedSignVec D, (e σ).1 x :=
    (Equiv.sum_comp e fun σ : BalancedSignVec D ↦ σ.1 x).symm
  have hneg : ∑ σ : BalancedSignVec D, (e σ).1 x = -∑ σ : BalancedSignVec D, σ.1 x := by
    rw [← Finset.sum_neg_distrib (s := Finset.univ)]
    rfl
  linarith

/-- For any subset `S : Finset D` and `σ : BalancedSignVec D`, the subset average
`(S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x` has absolute value at most `1`. -/
theorem balancedSignVec_subset_avg_abs_le_one {D : Type*} [Fintype D]
    (S : Finset D) (σ : BalancedSignVec D) :
    |(S.card : ℝ)⁻¹ * ∑ x ∈ S, σ.1 x| ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ ↦ balancedSignVec_abs_le_one σ x).trans_eq (by simp))

end SwapAndExpectation

/-! ### 3. Rademacher Khintchine Inequality -/

section RademacherKhintchine

private noncomputable def fairBoolMeasure : Measure Bool :=
  Measure.uniformOfFinset Finset.univ

private instance : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by rw [fairBoolMeasure, Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private lemma fairBoolMeasure_singleton (b : Bool) :
    fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairBoolMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
  simp

private lemma integral_pi_fairBoolMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    ∫ ξ, f ξ ∂(Measure.pi fun _ : ι ↦ fairBoolMeasure) =
      (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ξ : ι → Bool, f ξ := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hsing : ({ξ} : Set (ι → Bool)) = Set.univ.pi fun i ↦ {ξ i} := by
    ext η
    simp [funext_iff]
  rw [smul_eq_mul, hsing, Measure.real_def, Measure.pi_pi]
  simp only [fairBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

private lemma exp_mul_abs_le_exp_add_exp (t u : ℝ) :
    Real.exp (t * |u|) ≤ Real.exp (t * u) + Real.exp ((-t) * u) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.exp_pos ((-t) * u)]
  · rw [abs_of_nonpos hu, show t * -u = (-t) * u by ring]
    linarith [Real.exp_pos (t * u)]

/-- **Rademacher Khintchine inequality**: for any finite index type `ι` with decidable equality,
real weights `a : ι → ℝ`, and integer exponent `k ≥ 2`,
`((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ξ : ι → Bool, |∑ i, a i * (if ξ i then 1 else -1)| ^ k) ^`
`(1 / (k : ℝ)) ≤ √(2 * exp 1) * √k * √(∑ i, a i ^ 2)`. -/
theorem rpow_mean_abs_sum_rademacher_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
      ∑ ξ : ι → Bool, |∑ i, a i * (if ξ i then (1 : ℝ) else -1)| ^ k) ^ (1 / (k : ℝ)) ≤
      Real.sqrt (2 * Real.exp 1) * Real.sqrt k * Real.sqrt (∑ i, a i ^ 2) := by
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let S : (ι → Bool) → ℝ := fun ξ ↦ ∑ i, a i * rad (ξ i)
  change ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ξ : ι → Bool, |S ξ| ^ k) ^ (1 / (k : ℝ)) ≤ _
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)
  have hk_ne : k ≠ 0 := by omega
  set σ2 : ℝ := ∑ i, a i ^ 2
  have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hσ2_nonneg with hσ2_zero | hσ2_pos
  · have ha0 : ∀ i, a i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp
        hσ2_zero.symm i (Finset.mem_univ i))
    have hS0 : ∀ ξ, S ξ = 0 := fun ξ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [ha0 i]
    simp only [hS0, abs_zero, zero_pow hk_ne, Finset.sum_const_zero, mul_zero, ← hσ2_zero,
      Real.sqrt_zero, one_div]
    rw [Real.zero_rpow (inv_ne_zero hk_pos.ne')]
  · let μ : Measure (ι → Bool) := Measure.pi fun _ : ι ↦ fairBoolMeasure
    have hrad_meas : Measurable rad := measurable_from_top
    have hind : iIndepFun (fun i (ξ : ι → Bool) ↦ rad (ξ i)) μ :=
      iIndepFun_pi fun _ ↦ hrad_meas.aemeasurable
    have hmean : ∀ i : ι, ∫ ξ, rad (ξ i) ∂μ = 0 := by
      intro i
      rw [← integral_map (measurable_pi_apply i).aemeasurable hrad_meas.aestronglyMeasurable,
        (measurePreserving_eval (fun _ : ι ↦ fairBoolMeasure) i).map_eq,
        integral_fintype Integrable.of_finite]
      simp only [smul_eq_mul, Measure.real_def, fairBoolMeasure_singleton, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Fintype.sum_bool, rad]
      norm_num
    have hsub_coord : ∀ i : ι, HasSubgaussianMGF (fun ξ : ι → Bool ↦ rad (ξ i)) 1 μ := by
      intro i
      have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
        (hrad_meas.comp (measurable_pi_apply i)).aemeasurable
        (ae_of_all _ fun ξ ↦ by cases h : ξ i <;> simp [rad, h]) (hmean i)
      rwa [show ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 by ext; push_cast; norm_num] at hsub
    let c : ℝ≥0 := ⟨σ2, hσ2_nonneg⟩
    have hsub_S : HasSubgaussianMGF S c μ := by
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun
        (hind.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const.mul measurable_id)
        (s := Finset.univ) (fun i _ ↦ (hsub_coord i).const_mul (a i))
      have hcoe :
          ((∑ i : ι, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * (1 : ℝ≥0) : ℝ≥0) : ℝ) = σ2 := by
        have h1 : ∀ s : Finset ι,
            ((∑ i ∈ s, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * (1 : ℝ≥0) : ℝ≥0) : ℝ) =
              ∑ i ∈ s, a i ^ 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, NNReal.coe_add, ih]
            simp
        exact h1 Finset.univ
      refine ⟨hsum.integrable_exp_mul, fun t ↦ (hsum.mgf_le t).trans_eq (by congr 3)⟩
    let t : ℝ := Real.sqrt ((k : ℝ) / σ2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hk_pos hσ2_pos)
    have hpt : ∀ ξ : ι → Bool,
        t ^ k / (k ! : ℝ) * |S ξ| ^ k ≤ Real.exp (t * S ξ) + Real.exp ((-t) * S ξ) := by
      intro ξ
      have hpow : t ^ k / (k ! : ℝ) * |S ξ| ^ k = (t * |S ξ|) ^ k / (k ! : ℝ) := by
        rw [mul_pow, div_mul_eq_mul_div]
      rw [hpow]
      exact (Real.pow_div_factorial_le_exp (t * |S ξ|)
        (mul_nonneg ht_pos.le (abs_nonneg (S ξ))) k).trans
        (exp_mul_abs_le_exp_add_exp t (S ξ))
    have hint_exp : ∀ u : ℝ, Integrable (fun ξ : ι → Bool ↦ Real.exp (u * S ξ)) μ :=
      fun _ ↦ Integrable.of_finite
    have hmono := integral_mono ((Integrable.of_finite).const_mul _)
      ((hint_exp t).add (hint_exp (-t))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hint_exp t) (hint_exp (-t))] at hmono
    have hmgf_pos : ∫ ξ, Real.exp (t * S ξ) ∂μ ≤ Real.exp ((k : ℝ) / 2) := by
      refine (hsub_S.mgf_le t).trans_eq (congrArg Real.exp ?_)
      change σ2 * t ^ 2 / 2 = (k : ℝ) / 2
      rw [Real.sq_sqrt (div_nonneg hk_pos.le hσ2_nonneg)]
      field_simp
    have hmgf_neg : ∫ ξ, Real.exp ((-t) * S ξ) ∂μ ≤ Real.exp ((k : ℝ) / 2) := by
      refine (hsub_S.mgf_le (-t)).trans_eq (congrArg Real.exp ?_)
      change σ2 * (-t) ^ 2 / 2 = (k : ℝ) / 2
      rw [neg_sq, Real.sq_sqrt (div_nonneg hk_pos.le hσ2_nonneg)]
      field_simp
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have htk_pos : (0 : ℝ) < t ^ k := pow_pos ht_pos k
    have hint_abs_le : ∫ ξ, |S ξ| ^ k ∂μ ≤
        2 * (k ! : ℝ) * Real.exp ((k : ℝ) / 2) / t ^ k := by
      rw [le_div_iff₀ htk_pos]
      have h1 : t ^ k / (k ! : ℝ) * ∫ ξ, |S ξ| ^ k ∂μ ≤ 2 * Real.exp ((k : ℝ) / 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hfac_pos.le
      have h3 : (k ! : ℝ) * (t ^ k / (k ! : ℝ) * ∫ ξ, |S ξ| ^ k ∂μ) =
          (∫ ξ, |S ξ| ^ k ∂μ) * t ^ k := by
        field_simp
      linarith
    have hfac_le : (k ! : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hk_div_t : (k : ℝ) / t = Real.sqrt k * Real.sqrt σ2 := by
      have hsq : ((k : ℝ) / t) ^ 2 = (Real.sqrt k * Real.sqrt σ2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (div_nonneg hk_pos.le hσ2_nonneg), mul_pow,
          Real.sq_sqrt hk_pos.le, Real.sq_sqrt hσ2_nonneg]
        field_simp
      exact (sq_eq_sq₀ (div_nonneg hk_pos.le ht_pos.le) (by positivity)).mp hsq
    have hexp_k : Real.exp ((k : ℝ) / 2) = (Real.sqrt (Real.exp 1)) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.exp 1 ^ (1 / 2 : ℝ)) k,
        ← Real.rpow_mul (Real.exp_pos 1).le, Real.exp_one_rpow]
      congr 1
      ring
    set B : ℝ := Real.sqrt (Real.exp 1) * Real.sqrt k * Real.sqrt σ2
    have hB_nonneg : 0 ≤ B := by positivity
    have hint_pow_B : ∫ ξ, |S ξ| ^ k ∂μ ≤ 2 * B ^ k := by
      refine hint_abs_le.trans ?_
      calc
        2 * (k ! : ℝ) * Real.exp ((k : ℝ) / 2) / t ^ k
          ≤ 2 * (k : ℝ) ^ k * Real.exp ((k : ℝ) / 2) / t ^ k := by gcongr
        _ = 2 * ((k : ℝ) / t) ^ k * Real.exp ((k : ℝ) / 2) := by
          rw [div_pow]
          ring
        _ = 2 * B ^ k := by
          rw [hk_div_t, hexp_k]
          dsimp [B]
          ring
    rw [← integral_pi_fairBoolMeasure (fun ξ ↦ |S ξ| ^ k)]
    have hint_nonneg : 0 ≤ ∫ ξ, |S ξ| ^ k ∂μ := integral_nonneg fun _ ↦ by positivity
    calc
      (∫ ξ, |S ξ| ^ k ∂μ) ^ (1 / (k : ℝ))
        ≤ (2 * B ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow hint_nonneg hint_pow_B (by positivity)
      _ = (2 : ℝ) ^ (1 / (k : ℝ)) * (B ^ k) ^ (1 / (k : ℝ)) :=
          Real.mul_rpow zero_le_two (pow_nonneg hB_nonneg k)
      _ = (2 : ℝ) ^ (1 / (k : ℝ)) * B := by
          rw [one_div, Real.pow_rpow_inv_natCast hB_nonneg hk_ne]
      _ ≤ Real.sqrt 2 * B := by
          gcongr
          rw [Real.sqrt_eq_rpow]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          exact one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hk)
      _ = Real.sqrt (2 * Real.exp 1) * Real.sqrt k * Real.sqrt σ2 := by
          rw [Real.sqrt_mul zero_le_two]
          dsimp [B]
          ring

end RademacherKhintchine

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 4` -/

section Witness

/-- Concrete non-vacuity witness on `Fin 4`: `BalancedSignVec (Fin 4)` has cardinality `6`
(witnessed by two distinct vectors related by `balancedSignVecSwap 1 2`), the swap-averaging
identity on `S = {0, 1}` is nonzero (`= 2`), and the `k = 2` Rademacher Khintchine inequality
for `a = ![1, 1, 0, 0]` has strictly positive LHS strictly below the Khintchine upper bound. -/
theorem exists_nontrivial_balancedSignVec_witness :
    ∃ (σ₁ σ₂ : BalancedSignVec (Fin 4)) (a : Fin 4 → ℝ),
      σ₁ ≠ σ₂ ∧
      balancedSignVecSwap 1 2 σ₁ = σ₂ ∧
      Fintype.card (BalancedSignVec (Fin 4)) = 6 ∧
      (∑ σ : BalancedSignVec (Fin 4),
        (({0, 1} : Finset (Fin 4)).card : ℝ)⁻¹ * (∑ x ∈ ({0, 1} : Finset (Fin 4)), σ.1 x) *
          σ.1 0) = 2 ∧
      0 < ((Fintype.card (Fin 4 → Bool) : ℝ)⁻¹ *
        ∑ ξ : Fin 4 → Bool, |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2) ^ (1 / (2 : ℝ)) ∧
      ((Fintype.card (Fin 4 → Bool) : ℝ)⁻¹ *
        ∑ ξ : Fin 4 → Bool, |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2) ^ (1 / (2 : ℝ)) <
        Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 : ℕ) * Real.sqrt (∑ x, a x ^ 2) := by
  let σ₁ : BalancedSignVec (Fin 4) :=
    ⟨![1, 1, -1, -1],
      fun x ↦ by fin_cases x <;> simp,
      by simp [Fin.sum_univ_four]⟩
  let σ₂ : BalancedSignVec (Fin 4) :=
    ⟨![1, -1, 1, -1],
      fun x ↦ by fin_cases x <;> simp,
      by simp [Fin.sum_univ_four]⟩
  let a : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hne : σ₁ ≠ σ₂ := by
    intro h
    have h1 := congrArg (fun σ : BalancedSignVec (Fin 4) ↦ σ.1 1) h
    norm_num [σ₁, σ₂] at h1
  have hswap : balancedSignVecSwap 1 2 σ₁ = σ₂ := by
    ext x
    rw [balancedSignVecSwap_apply]
    have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    fin_cases x <;> simp [σ₁, σ₂, h0, h1, h2, h3]
  have hcard : Fintype.card (BalancedSignVec (Fin 4)) = 6 := by
    rw [Fintype.card_congr (balancedSignVecEquivBoolSub (Fin 4))]
    decide
  let B4 :=
    {f : Fin 4 → Bool // (Finset.univ.filter fun x ↦ f x = true).card * 2 = Fintype.card (Fin 4)}
  have havg_sum :
      (∑ σ : BalancedSignVec (Fin 4),
        (({0, 1} : Finset (Fin 4)).card : ℝ)⁻¹ * (∑ x ∈ ({0, 1} : Finset (Fin 4)), σ.1 x) *
          σ.1 0) = 2 := by
    rw [← Equiv.sum_comp (balancedSignVecEquivBoolSub (Fin 4)).symm]
    have hcard01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    have hsub : ∀ f : B4,
        (({0, 1} : Finset (Fin 4)).card : ℝ)⁻¹ *
            (∑ x ∈ ({0, 1} : Finset (Fin 4)),
              ((balancedSignVecEquivBoolSub (Fin 4)).symm f).1 x) *
            ((balancedSignVecEquivBoolSub (Fin 4)).symm f).1 0 =
          (((∑ x ∈ ({0, 1} : Finset (Fin 4)), if f.1 x then (1 : ℤ) else -1) *
            (if f.1 0 then (1 : ℤ) else -1) : ℤ) : ℝ) / 2 := by
      intro f
      rw [hcard01]
      change ((2 : ℝ)⁻¹ * ∑ x ∈ ({0, 1} : Finset (Fin 4)), if f.1 x then (1 : ℝ) else -1) *
          (if f.1 0 then (1 : ℝ) else -1) = _
      push_cast
      ring
    simp_rw [hsub, ← Finset.sum_div]
    have hint : (∑ f : B4,
        (∑ x ∈ ({0, 1} : Finset (Fin 4)), if f.1 x then (1 : ℤ) else -1) *
          (if f.1 0 then (1 : ℤ) else -1)) = 4 := by
      decide
    have hreal : (∑ i : B4,
        (((∑ x ∈ ({0, 1} : Finset (Fin 4)), if i.1 x then (1 : ℤ) else -1) *
          (if i.1 0 then (1 : ℤ) else -1) : ℤ) : ℝ)) = 4 := by
      exact_mod_cast hint
    rw [hreal]
    norm_num
  have hsq_sum :
      (∑ ξ : Fin 4 → Bool, |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2) = 32 := by
    have hsub : ∀ ξ : Fin 4 → Bool,
        |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2 =
          ((((if ξ 0 then (1 : ℤ) else -1) + (if ξ 1 then (1 : ℤ) else -1)) ^ 2 : ℤ) : ℝ) := by
      intro ξ
      simp only [Fin.sum_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [sq_abs]
      push_cast
      ring
    simp_rw [hsub]
    have hint : (∑ ξ : Fin 4 → Bool,
        ((if ξ 0 then (1 : ℤ) else -1) + (if ξ 1 then (1 : ℤ) else -1)) ^ 2) = 32 := by
      decide
    exact_mod_cast hint
  have hcard_rad : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hlhs_val :
      ((Fintype.card (Fin 4 → Bool) : ℝ)⁻¹ *
        ∑ ξ : Fin 4 → Bool, |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2) ^ (1 / (2 : ℝ)) =
        Real.sqrt 2 := by
    rw [hcard_rad, hsq_sum, ← Real.sqrt_eq_rpow]
    norm_num
  have hpos : 0 < ((Fintype.card (Fin 4 → Bool) : ℝ)⁻¹ *
      ∑ ξ : Fin 4 → Bool, |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2) ^ (1 / (2 : ℝ)) := by
    rw [hlhs_val]
    positivity
  have hlt : ((Fintype.card (Fin 4 → Bool) : ℝ)⁻¹ *
      ∑ ξ : Fin 4 → Bool, |∑ x, a x * (if ξ x then (1 : ℝ) else -1)| ^ 2) ^ (1 / (2 : ℝ)) <
      Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 : ℕ) * Real.sqrt (∑ x, a x ^ 2) := by
    rw [hlhs_val]
    have ha_sq : ∑ x, a x ^ 2 = 2 := by
      simp [Fin.sum_univ_four, a]
      norm_num
    rw [ha_sq]
    have hrhs : Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 : ℕ) * Real.sqrt 2 =
        2 * Real.sqrt 2 * Real.sqrt (Real.exp 1) := by
      norm_num only [Nat.cast_ofNat]
      rw [Real.sqrt_mul zero_le_two]
      calc
        Real.sqrt 2 * Real.sqrt (Real.exp 1) * Real.sqrt 2 * Real.sqrt 2
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 * Real.sqrt (Real.exp 1) := by ring
        _ = 2 * Real.sqrt 2 * Real.sqrt (Real.exp 1) := by rw [Real.mul_self_sqrt zero_le_two]
    rw [hrhs]
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hsqrt_exp1 : (1 : ℝ) < Real.sqrt (Real.exp 1) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
    nlinarith
  exact ⟨σ₁, σ₂, a, hne, hswap, hcard, havg_sum, hpos, hlt⟩

end Witness

end ProbabilityTheory
