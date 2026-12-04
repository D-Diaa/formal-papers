module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Kampé de Fériet Double Hypergeometric Series and Kummer–Rakha–Rathie Reductions

This module develops double hypergeometric Kampé de Fériet series and classical unit-argument
terminating reduction formulas over fields of characteristic zero:

1. **Kampé de Fériet double hypergeometric series** (`Hypergeometric.kampeDeFerietCoeff`,
   `Hypergeometric.terminatingKampeDeFeriet`, `Hypergeometric.kampeDeFeriet`): coefficient
   definitions, initial values, and negative-integer termination across joint or individual upper
   parameters.
2. **Terminating Kummer `₃F₂(1)` transformation** (`Hypergeometric.kummer_terminating_3F2_sum`,
   `Hypergeometric.kummer_terminating_3F2`): pole-free ring-level identity and quotient form for
   `₃F₂(-n, a₂, a₃; b₁, b₂; 1)` over characteristic-zero fields.
3. **Terminating Rakha–Rathie reduction** (`Hypergeometric.rakha_rathie_terminating`,
   `Hypergeometric.rakha_rathie_terminating_generalized`,
   `Hypergeometric.rakha_rathie_terminating_witness_rat`): reduction of the unit-argument
   `F^{2:1;2}_{2:0;1}` Kampé de Fériet series to a terminating `₄F₃(1)` series, together with a
   nontrivial rational witness.

## Main declarations

* `Hypergeometric.kampeDeFerietCoeff`, `Hypergeometric.kampeDeFerietCoeff_def`,
  `Hypergeometric.kampeDeFerietCoeff_zero_zero`,
  `Hypergeometric.kampeDeFerietCoeff_neg_natCast_left`,
  `Hypergeometric.kampeDeFerietCoeff_neg_natCast_mid`,
  `Hypergeometric.kampeDeFerietCoeff_neg_natCast_right`,
  `Hypergeometric.terminatingKampeDeFeriet`, `Hypergeometric.terminatingKampeDeFeriet_def`,
  `Hypergeometric.terminatingKampeDeFeriet_zero_zero`,
  `Hypergeometric.terminatingKampeDeFeriet_eq_sum_triangle`, `Hypergeometric.kampeDeFeriet`,
  `Hypergeometric.kampeDeFeriet_def`,
  `Hypergeometric.terminatingKampeDeFeriet_eq_kampeDeFeriet_of_neg_natCast_left`,
  `Hypergeometric.terminatingKampeDeFeriet_eq_kampeDeFeriet_of_neg_natCast_mid_right`.
* `Hypergeometric.kummer_terminating_3F2_sum`, `Hypergeometric.kummer_terminating_3F2`,
  `Hypergeometric.rakha_rathie_terminating`, `Hypergeometric.rakha_rathie_terminating_generalized`,
  `Hypergeometric.rakha_rathie_terminating_witness_rat`.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Hypergeometric

/-! ### 1. Kampé de Fériet Double Hypergeometric Series -/

section KampeDeFeriet

variable {K : Type*} [Field K] {p r s q n k : ℕ}

/-- The `(l, m)`-th coefficient of the Kampé de Fériet double hypergeometric series
`F^{p:r;s}_{q:n;k}(a : b; c | α : β; γ | x, y)`. -/
def kampeDeFerietCoeff' (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) (l m : ℕ) : K :=
  ((∏ i : Fin p, (ascPochhammer K (l + m)).eval (a i)) *
      (∏ i : Fin r, (ascPochhammer K l).eval (b i)) *
      (∏ i : Fin s, (ascPochhammer K m).eval (c i)) * x ^ l * y ^ m) /
    ((∏ i : Fin q, (ascPochhammer K (l + m)).eval (α i)) *
      (∏ i : Fin n, (ascPochhammer K l).eval (β i)) *
      (∏ i : Fin k, (ascPochhammer K m).eval (γ i)) *
      (l.factorial : K) * (m.factorial : K))

/-- Definitional expansion of `Hypergeometric.kampeDeFerietCoeff`. -/
theorem kampeDeFerietCoeff_def' (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) (l m : ℕ) :
    kampeDeFerietCoeff' a b c α β γ x y l m =
      ((∏ i : Fin p, (ascPochhammer K (l + m)).eval (a i)) *
          (∏ i : Fin r, (ascPochhammer K l).eval (b i)) *
          (∏ i : Fin s, (ascPochhammer K m).eval (c i)) * x ^ l * y ^ m) /
        ((∏ i : Fin q, (ascPochhammer K (l + m)).eval (α i)) *
          (∏ i : Fin n, (ascPochhammer K l).eval (β i)) *
          (∏ i : Fin k, (ascPochhammer K m).eval (γ i)) *
          (l.factorial : K) * (m.factorial : K)) := rfl

/-- Initial coefficient `kampeDeFerietCoeff ... 0 0 = 1`. -/
@[simp, grind =]
theorem kampeDeFerietCoeff_zero_zero' (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) :
    kampeDeFerietCoeff' a b c α β γ x y 0 0 = 1 := by
  simp [kampeDeFerietCoeff_def']

/-- Vanishing of `kampeDeFerietCoeff` when a joint upper parameter `a i₀ = -N` with `N < l + m`. -/
theorem kampeDeFerietCoeff_neg_natCast_left (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K)
    {i₀ : Fin p} {N l m : ℕ} (ha : a i₀ = -(N : K)) (hN : N < l + m) :
    kampeDeFerietCoeff' a b c α β γ x y l m = 0 := by
  have h0 : ∏ i : Fin p, (ascPochhammer K (l + m)).eval (a i) = 0 :=
    prod_eq_zero (mem_univ i₀) (ha ▸ ascPochhammer_eval_neg_natCast_of_lt hN)
  simp [kampeDeFerietCoeff_def', h0]

/-- Vanishing of `kampeDeFerietCoeff` when a left upper parameter `b i₀ = -L` with `L < l`. -/
theorem kampeDeFerietCoeff_neg_natCast_mid (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K)
    {i₀ : Fin r} {L l m : ℕ} (hb : b i₀ = -(L : K)) (hL : L < l) :
    kampeDeFerietCoeff' a b c α β γ x y l m = 0 := by
  have h0 : ∏ i : Fin r, (ascPochhammer K l).eval (b i) = 0 :=
    prod_eq_zero (mem_univ i₀) (hb ▸ ascPochhammer_eval_neg_natCast_of_lt hL)
  simp [kampeDeFerietCoeff_def', h0]

/-- Vanishing of `kampeDeFerietCoeff` when a right upper parameter `c i₀ = -M` with `M < m`. -/
theorem kampeDeFerietCoeff_neg_natCast_right (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K)
    {i₀ : Fin s} {M l m : ℕ} (hc : c i₀ = -(M : K)) (hM : M < m) :
    kampeDeFerietCoeff' a b c α β γ x y l m = 0 := by
  have h0 : ∏ i : Fin s, (ascPochhammer K m).eval (c i) = 0 :=
    prod_eq_zero (mem_univ i₀) (hc ▸ ascPochhammer_eval_neg_natCast_of_lt hM)
  simp [kampeDeFerietCoeff_def', h0]

/-- Rectangular `(L, M)` partial sum of the Kampé de Fériet double hypergeometric series. -/
def terminatingKampeDeFeriet (L M : ℕ) (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) : K :=
  ∑ l ∈ range (L + 1), ∑ m ∈ range (M + 1), kampeDeFerietCoeff' a b c α β γ x y l m

/-- Definitional expansion of `Hypergeometric.terminatingKampeDeFeriet`. -/
theorem terminatingKampeDeFeriet_def (L M : ℕ) (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) :
    terminatingKampeDeFeriet L M a b c α β γ x y =
      ∑ l ∈ range (L + 1), ∑ m ∈ range (M + 1), kampeDeFerietCoeff' a b c α β γ x y l m := rfl

/-- Initial value `terminatingKampeDeFeriet 0 0 ... = 1`. -/
@[simp, grind =]
theorem terminatingKampeDeFeriet_zero_zero (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) :
    terminatingKampeDeFeriet 0 0 a b c α β γ x y = 1 := by
  simp [terminatingKampeDeFeriet_def]

/-- Triangular truncation of `terminatingKampeDeFeriet` when a joint upper parameter equals `-N`. -/
theorem terminatingKampeDeFeriet_eq_sum_triangle {N L M : ℕ} (a : Fin p → K)
    (b : Fin r → K) (c : Fin s → K) (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K)
    (x y : K) {i₀ : Fin p} (ha : a i₀ = -(N : K)) (hNL : N ≤ L) (hNM : N ≤ M) :
    terminatingKampeDeFeriet L M a b c α β γ x y =
      ∑ l ∈ range (N + 1), ∑ m ∈ range (N - l + 1), kampeDeFerietCoeff' a b c α β γ x y l m := by
  rw [terminatingKampeDeFeriet_def]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hNL)) fun l _ hl ↦ ?_]
  · refine sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hl)
    refine (sum_subset (range_mono (by omega : N - l + 1 ≤ M + 1)) fun m _ hm ↦ ?_).symm
    have hgt : N < l + m := by
      have : ¬ m < N - l + 1 := fun h ↦ hm (mem_range.mpr h)
      omega
    exact kampeDeFerietCoeff_neg_natCast_left a b c α β γ x y ha hgt
  · have hgt : N < l := Nat.lt_of_not_ge fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle))
    exact sum_eq_zero fun m _ ↦
      kampeDeFerietCoeff_neg_natCast_left a b c α β γ x y ha (by omega)

end KampeDeFeriet

section KampeDeFerietSeries

variable {K : Type*} [Field K] [TopologicalSpace K] {p r s q n k : ℕ}

/-- The Kampé de Fériet double hypergeometric series
`F^{p:r;s}_{q:n;k}(a : b; c | α : β; γ | x, y)` defined as an iterated infinite sum. -/
def kampeDeFeriet' (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) : K :=
  ∑' l : ℕ, ∑' m : ℕ, kampeDeFerietCoeff' a b c α β γ x y l m

/-- Definitional expansion of `Hypergeometric.kampeDeFeriet`. -/
theorem kampeDeFeriet_def' (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K) :
    kampeDeFeriet' a b c α β γ x y =
      ∑' l : ℕ, ∑' m : ℕ, kampeDeFerietCoeff' a b c α β γ x y l m := rfl

/-- When a joint upper parameter `a i₀ = -N`, `kampeDeFeriet` reduces to
`terminatingKampeDeFeriet`. -/
theorem terminatingKampeDeFeriet_eq_kampeDeFeriet_of_neg_natCast_left {N L M : ℕ}
    (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K)
    {i₀ : Fin p} (ha : a i₀ = -(N : K)) (hNL : N ≤ L) (hNM : N ≤ M) :
    terminatingKampeDeFeriet L M a b c α β γ x y = kampeDeFeriet' a b c α β γ x y := by
  rw [terminatingKampeDeFeriet_def, kampeDeFeriet_def', eq_comm]
  rw [tsum_eq_sum (s := range (L + 1)) fun l hl ↦ ?_]
  · refine sum_congr rfl fun l _ ↦ tsum_eq_sum (s := range (M + 1)) fun m hm ↦ ?_
    have hgt : N < l + m := by
      have : ¬ m < M + 1 := fun h ↦ hm (mem_range.mpr h)
      omega
    exact kampeDeFerietCoeff_neg_natCast_left a b c α β γ x y ha hgt
  · have hlt : L < l := Nat.lt_of_not_ge fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle))
    have hzero : ∀ m : ℕ, kampeDeFerietCoeff' a b c α β γ x y l m = 0 := fun m ↦
      kampeDeFerietCoeff_neg_natCast_left a b c α β γ x y ha (by omega)
    simp_rw [hzero]
    exact tsum_zero

/-- When `b i₀ = -L` and `c j₀ = -M`, `kampeDeFeriet` reduces to `terminatingKampeDeFeriet L M`. -/
theorem terminatingKampeDeFeriet_eq_kampeDeFeriet_of_neg_natCast_mid_right {L M : ℕ}
    (a : Fin p → K) (b : Fin r → K) (c : Fin s → K)
    (α : Fin q → K) (β : Fin n → K) (γ : Fin k → K) (x y : K)
    {i₀ : Fin r} {j₀ : Fin s} (hb : b i₀ = -(L : K)) (hc : c j₀ = -(M : K)) :
    terminatingKampeDeFeriet L M a b c α β γ x y = kampeDeFeriet' a b c α β γ x y := by
  rw [terminatingKampeDeFeriet_def, kampeDeFeriet_def', eq_comm]
  rw [tsum_eq_sum (s := range (L + 1)) fun l hl ↦ ?_]
  · refine sum_congr rfl fun l _ ↦ tsum_eq_sum (s := range (M + 1)) fun m hm ↦ ?_
    have hgt : M < m := Nat.lt_of_not_ge fun hle ↦ hm (mem_range.mpr (Nat.lt_succ_of_le hle))
    exact kampeDeFerietCoeff_neg_natCast_right a b c α β γ x y hc hgt
  · have hgt : L < l := Nat.lt_of_not_ge fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle))
    have hzero : ∀ m : ℕ, kampeDeFerietCoeff' a b c α β γ x y l m = 0 := fun m ↦
      kampeDeFerietCoeff_neg_natCast_mid a b c α β γ x y hb hgt
    simp_rw [hzero]
    exact tsum_zero

end KampeDeFerietSeries

/-! ### 2. Terminating Kummer `₃F₂(1)` and Rakha–Rathie Reductions -/

section KummerAndRakhaRathie

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma kummer_terminating_3F2_aux {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (a₂ a₃ b₁ b₂ : K) (hb₁ : ∀ k < n, b₁ + k ≠ 0) (hb₂ : ∀ k < n, b₂ + k ≠ 0)
    (hba : ∀ k < n, b₁ + b₂ - a₂ - a₃ + k ≠ 0)
    (hba₂ : ∀ k < n, 1 + a₂ - b₂ - n + k ≠ 0) :
    (ascPochhammer K n).eval b₂ *
        terminatingGeneralized n ![-(n : K), a₂, a₃] ![b₁, b₂] 1 =
      (ascPochhammer K n).eval (b₁ + b₂ - a₂ - a₃) *
        terminatingGeneralized n ![-(n : K), b₁ - a₂, b₁ - a₃]
          ![b₁, b₁ + b₂ - a₂ - a₃] 1 := by
  have hs1 := sheppard_terminating_3F2 n a₂ a₃ b₁ b₂ hb₁ hb₂ hba₂
  have hswap : (![-(n : K), a₂, b₁ - a₃] : Fin 3 → K) ∘ Equiv.swap 1 2 =
      ![-(n : K), b₁ - a₃, a₂] := by
    funext i; fin_cases i <;> rfl
  have h1n_ne : (ascPochhammer K n).eval (1 + a₂ - b₂ - n) ≠ 0 :=
    ascPochhammer_eval_ne_zero hba₂
  have hs2 := sheppard_terminating_3F2 n (b₁ - a₃) a₂ b₁ (1 + a₂ - b₂ - n) hb₁ hba₂
    (fun k hk ↦ by convert hba k hk using 1; ring)
  have hswap2 : (![-(n : K), b₁ - a₃, b₁ - a₂] : Fin 3 → K) ∘ Equiv.swap 1 2 =
      ![-(n : K), b₁ - a₂, b₁ - a₃] := by
    funext i; fin_cases i <;> rfl
  have harg : 1 + (b₁ - a₃) - (1 + a₂ - b₂ - n) - n = b₁ + b₂ - a₂ - a₃ := by ring
  rw [harg] at hs2
  rw [← terminatingGeneralized_comp_perm_upper n ![-(n : K), a₂, b₁ - a₃]
      ![b₁, 1 + a₂ - b₂ - n] 1 (Equiv.swap 1 2), hswap] at hs1
  rw [← terminatingGeneralized_comp_perm_upper n ![-(n : K), b₁ - a₃, b₁ - a₂]
      ![b₁, b₁ + b₂ - a₂ - a₃] 1 (Equiv.swap 1 2), hswap2] at hs2
  have hrefl1 : (ascPochhammer K n).eval (1 + a₂ - b₂ - n) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (b₂ - a₂) := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      ascPochhammer_eval_one_sub_sub_nat n (b₂ - a₂)
  have hrefl2 : (ascPochhammer K n).eval ((1 + a₂ - b₂ - n) - (b₁ - a₃)) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (b₁ + b₂ - a₂ - a₃) := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      ascPochhammer_eval_one_sub_sub_nat n (b₁ + b₂ - a₂ - a₃)
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  apply mul_left_cancel₀ h1n_ne
  have hleft : (ascPochhammer K n).eval (1 + a₂ - b₂ - n) *
      ((ascPochhammer K n).eval b₂ *
        terminatingGeneralized n ![-(n : K), a₂, a₃] ![b₁, b₂] 1) =
      (ascPochhammer K n).eval (b₂ - a₂) *
        ((ascPochhammer K n).eval ((1 + a₂ - b₂ - n) - (b₁ - a₃)) *
          terminatingGeneralized n ![-(n : K), b₁ - a₂, b₁ - a₃]
            ![b₁, b₁ + b₂ - a₂ - a₃] 1) := by
    rw [hs1, mul_left_comm, hs2]
  rw [hleft, hrefl2, hrefl1]
  ring

private lemma mul_terminatingGeneralized_3F2_eq_sum {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (u v d e : K) (hd : ∀ k < n, d + k ≠ 0) (he : ∀ k < n, e + k ≠ 0) :
    (ascPochhammer K n).eval d * (ascPochhammer K n).eval e *
        terminatingGeneralized n ![-(n : K), u, v] ![d, e] 1 =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval u * (ascPochhammer K k).eval v *
        (ascPochhammer K (n - k)).eval (d + k) * (ascPochhammer K (n - k)).eval (e + k) := by
  have hdn : (ascPochhammer K n).eval d ≠ 0 := ascPochhammer_eval_ne_zero hd
  have hen : (ascPochhammer K n).eval e ≠ 0 := ascPochhammer_eval_ne_zero he
  rw [terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hdk : (ascPochhammer K k).eval d ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hdn
  have hek : (ascPochhammer K k).eval e ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hen
  have hds : (ascPochhammer K n).eval d =
      (ascPochhammer K k).eval d * (ascPochhammer K (n - k)).eval (d + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]
  have hes : (ascPochhammer K n).eval e =
      (ascPochhammer K k).eval e * (ascPochhammer K (n - k)).eval (e + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]
  have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hneg : (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * (n.choose k : K) * (k ! : K) :=
    (div_eq_iff hfk).mp (ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k)
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [hds, hes, hneg]; field_simp [hfk, hdk, hek]

/-- **Pole-free terminating Kummer `₃F₂(1)` sum identity** over a characteristic-zero field `K`:
`∑ k ≤ n, C(n, k) (-1)^k (a₂)_k (a₃)_k (b₁ + k)_{n - k} (b₂ + k)_{n - k}` equals
`∑ k ≤ n, C(n, k) (-1)^k (b₁ - a₂)_k (b₁ - a₃)_k (b₁ + k)_{n - k}`
times `(b₁ + b₂ - a₂ - a₃ + k)_{n - k}`. -/
theorem kummer_terminating_3F2_sum {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (a₂ a₃ b₁ b₂ : K) :
    ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval a₂ * (ascPochhammer K k).eval a₃ *
        (ascPochhammer K (n - k)).eval (b₁ + k) * (ascPochhammer K (n - k)).eval (b₂ + k) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval (b₁ - a₂) * (ascPochhammer K k).eval (b₁ - a₃) *
        (ascPochhammer K (n - k)).eval (b₁ + k) *
        (ascPochhammer K (n - k)).eval (b₁ + b₂ - a₂ - a₃ + k) := by
  classical
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let pochShift : ℕ → K → K[X] := fun m c ↦ ∏ j ∈ range m, (X + C (c + j))
  have hpochShift : ∀ m c x, (pochShift m c).eval x = (ascPochhammer K m).eval (x + c) := by
    intro m c x
    simp only [pochShift, eval_prod, eval_add, eval_X, eval_C]
    clear pochShift
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]; ring
  have hstep1 : ∀ b₁' : K, (∀ k < n, b₁' + k ≠ 0) →
      ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
          (ascPochhammer K k).eval a₂ * (ascPochhammer K k).eval a₃ *
          (ascPochhammer K (n - k)).eval (b₁' + k) * (ascPochhammer K (n - k)).eval (b₂ + k) =
        ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
          (ascPochhammer K k).eval (b₁' - a₂) * (ascPochhammer K k).eval (b₁' - a₃) *
          (ascPochhammer K (n - k)).eval (b₁' + k) *
          (ascPochhammer K (n - k)).eval (b₁' + b₂ - a₂ - a₃ + k) := by
    intro b₁' hb₁'
    let P_lhs : K[X] := ∑ k ∈ range (n + 1),
      C ((n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval a₂ *
          (ascPochhammer K k).eval a₃ * (ascPochhammer K (n - k)).eval (b₁' + k)) *
        pochShift (n - k) (k : K)
    let P_rhs : K[X] := ∑ k ∈ range (n + 1),
      C ((n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval (b₁' - a₂) *
          (ascPochhammer K k).eval (b₁' - a₃) * (ascPochhammer K (n - k)).eval (b₁' + k)) *
        pochShift (n - k) (b₁' - a₂ - a₃ + k)
    have hP : P_lhs = P_rhs := by
      let bad : Finset K :=
        ((range n).image fun k : ℕ ↦ -(k : K)) ∪
        ((range n).image fun k : ℕ ↦ a₂ + a₃ - b₁' - (k : K)) ∪
        ((range n).image fun k : ℕ ↦ 1 + a₂ - (n : K) + (k : K))
      have hinf : (Set.univ \ (bad : Set K)).Infinite :=
        Set.infinite_univ.sdiff bad.finite_toSet
      refine eq_of_infinite_eval_eq P_lhs P_rhs (hinf.mono fun x hx ↦ ?_)
      have hx_not : x ∉ bad := hx.2
      have hx_b2 : ∀ k < n, x + k ≠ 0 := fun k hk h0 ↦
        hx_not (mem_union_left _ (mem_union_left _
          (mem_image.mpr ⟨k, mem_range.mpr hk, by linear_combination -h0⟩)))
      have hx_ba : ∀ k < n, b₁' + x - a₂ - a₃ + k ≠ 0 := fun k hk h0 ↦
        hx_not (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨k, mem_range.mpr hk, by linear_combination -h0⟩)))
      have hx_ba2 : ∀ k < n, 1 + a₂ - x - n + k ≠ 0 := fun k hk h0 ↦
        hx_not (mem_union_right _
          (mem_image.mpr ⟨k, mem_range.mpr hk, by linear_combination h0⟩))
      simp only [Set.mem_ofPred_eq, P_lhs, P_rhs, eval_finsetSum, eval_mul, eval_C, hpochShift,
        show ∀ k : ℕ, x + (b₁' - a₂ - a₃ + (k : K)) = b₁' + x - a₂ - a₃ + k from
          fun k ↦ by ring]
      rw [← mul_terminatingGeneralized_3F2_eq_sum n a₂ a₃ b₁' x hb₁' hx_b2,
        ← mul_terminatingGeneralized_3F2_eq_sum n (b₁' - a₂) (b₁' - a₃) b₁'
          (b₁' + x - a₂ - a₃) hb₁' hx_ba]
      have haux := kummer_terminating_3F2_aux n a₂ a₃ b₁' x hb₁' hx_b2 hx_ba hx_ba2
      linear_combination (ascPochhammer K n).eval b₁' * haux
    have hev := congrArg (eval b₂) hP
    simp only [P_lhs, P_rhs, eval_finsetSum, eval_mul, eval_C, hpochShift] at hev
    rw [hev]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show b₂ + (b₁' - a₂ - a₃ + (k : K)) = b₁' + b₂ - a₂ - a₃ + k by ring]
  let pochSub : ℕ → K → K[X] := fun m c ↦ ∏ j ∈ range m, (X - C (c - j))
  have hpochSub : ∀ m c x, (pochSub m c).eval x = (ascPochhammer K m).eval (x - c) := by
    intro m c x
    simp only [pochSub, eval_prod, eval_sub, eval_X, eval_C]
    clear pochSub
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]; ring
  let Q_lhs : K[X] := ∑ k ∈ range (n + 1),
    C ((n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval a₂ *
        (ascPochhammer K k).eval a₃ * (ascPochhammer K (n - k)).eval (b₂ + k)) *
      pochShift (n - k) (k : K)
  let Q_rhs : K[X] := ∑ k ∈ range (n + 1),
    C ((n.choose k : K) * (-1 : K) ^ k) *
      pochSub k a₂ * pochSub k a₃ * pochShift (n - k) (k : K) *
      pochShift (n - k) (b₂ - a₂ - a₃ + k)
  have hQ : Q_lhs = Q_rhs := by
    let bad : Finset K := (range n).image fun k : ℕ ↦ -(k : K)
    have hinf : (Set.univ \ (bad : Set K)).Infinite :=
      Set.infinite_univ.sdiff bad.finite_toSet
    refine eq_of_infinite_eval_eq Q_lhs Q_rhs (hinf.mono fun x hx ↦ ?_)
    have hx_not : x ∉ bad := hx.2
    have hx_b1 : ∀ k < n, x + k ≠ 0 := fun k hk h0 ↦
      hx_not (mem_image.mpr ⟨k, mem_range.mpr hk, by linear_combination -h0⟩)
    simp only [Set.mem_ofPred_eq, Q_lhs, Q_rhs, eval_finsetSum, eval_mul, eval_C, hpochShift,
      hpochSub, show ∀ k : ℕ, x + (b₂ - a₂ - a₃ + (k : K)) = x + b₂ - a₂ - a₃ + k from
        fun k ↦ by ring]
    have hswap_lhs : (∑ k ∈ range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval a₂ *
          (ascPochhammer K k).eval a₃ * (ascPochhammer K (n - k)).eval (b₂ + k) *
          (ascPochhammer K (n - k)).eval (x + k)) =
        ∑ k ∈ range (n + 1),
          (n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval a₂ *
            (ascPochhammer K k).eval a₃ * (ascPochhammer K (n - k)).eval (x + k) *
            (ascPochhammer K (n - k)).eval (b₂ + k) :=
      sum_congr rfl fun k _ ↦ by ring
    rw [hswap_lhs, hstep1 x hx_b1]
  have hev := congrArg (eval b₁) hQ
  simp only [Q_lhs, Q_rhs, eval_finsetSum, eval_mul, eval_C, hpochShift, hpochSub,
    show ∀ k : ℕ, b₁ + (b₂ - a₂ - a₃ + (k : K)) = b₁ + b₂ - a₂ - a₃ + k from
      fun k ↦ by ring] at hev
  have hswap_goal : (∑ k ∈ range (n + 1),
      (n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval a₂ *
        (ascPochhammer K k).eval a₃ * (ascPochhammer K (n - k)).eval (b₁ + k) *
        (ascPochhammer K (n - k)).eval (b₂ + k)) =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval a₂ *
          (ascPochhammer K k).eval a₃ * (ascPochhammer K (n - k)).eval (b₂ + k) *
          (ascPochhammer K (n - k)).eval (b₁ + k) :=
    sum_congr rfl fun k _ ↦ by ring
  rw [hswap_goal, hev]

/-- **Terminating Kummer `₃F₂(1)` transformation** over a characteristic-zero field `K`:
`(b₂)_n * ₃F₂(-n, a₂, a₃; b₁, b₂; 1) =`
`(b₁ + b₂ - a₂ - a₃)_n * ₃F₂(-n, b₁ - a₂, b₁ - a₃; b₁, b₁ + b₂ - a₂ - a₃; 1)`. -/
theorem kummer_terminating_3F2 {K : Type*} [Field K] [CharZero K] (n : ℕ) (a₂ a₃ b₁ b₂ : K)
    (hb₁ : ∀ k < n, b₁ + k ≠ 0) (hb₂ : ∀ k < n, b₂ + k ≠ 0)
    (hba : ∀ k < n, b₁ + b₂ - a₂ - a₃ + k ≠ 0) :
    (ascPochhammer K n).eval b₂ *
        terminatingGeneralized n ![-(n : K), a₂, a₃] ![b₁, b₂] 1 =
      (ascPochhammer K n).eval (b₁ + b₂ - a₂ - a₃) *
        terminatingGeneralized n ![-(n : K), b₁ - a₂, b₁ - a₃]
          ![b₁, b₁ + b₂ - a₂ - a₃] 1 := by
  have hb₁n : (ascPochhammer K n).eval b₁ ≠ 0 := ascPochhammer_eval_ne_zero hb₁
  apply mul_left_cancel₀ hb₁n
  rw [← mul_assoc, ← mul_assoc,
    mul_terminatingGeneralized_3F2_eq_sum n a₂ a₃ b₁ b₂ hb₁ hb₂,
    mul_terminatingGeneralized_3F2_eq_sum n (b₁ - a₂) (b₁ - a₃) b₁ (b₁ + b₂ - a₂ - a₃) hb₁ hba]
  exact kummer_terminating_3F2_sum n a₂ a₃ b₁ b₂

private lemma sum_triangle_eq_sum_diag {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ l ∈ range (n + 1), ∑ m ∈ range (n - l + 1), f l m =
      ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), f (k - m) m := by
  have hl : ∑ l ∈ range (n + 1), ∑ m ∈ range (n - l + 1), f l m =
      ∑ p ∈ (range (n + 1)).sigma (fun l ↦ range (n - l + 1)), f p.1 p.2 :=
    (Finset.sum_sigma (range (n + 1)) (fun l ↦ range (n - l + 1)) (fun p ↦ f p.1 p.2)).symm
  have hr : ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), f (k - m) m =
      ∑ q ∈ (range (n + 1)).sigma (fun k ↦ range (k + 1)), f (q.1 - q.2) q.2 :=
    (Finset.sum_sigma (range (n + 1)) (fun k ↦ range (k + 1)) (fun q ↦ f (q.1 - q.2) q.2)).symm
  rw [hl, hr]
  refine sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.2⟩) (fun q ↦ ⟨q.1 - q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, m⟩ hp
    simp only [mem_sigma, mem_range] at hp ⊢; exact ⟨by omega, by omega⟩
  · rintro ⟨k, m⟩ hq
    simp only [mem_sigma, mem_range] at hq ⊢; exact ⟨by omega, by omega⟩
  · rintro ⟨l, m⟩ hp
    simp only [mem_sigma, mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨k, m⟩ hq
    simp only [mem_sigma, mem_range] at hq
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨l, m⟩ hp
    simp only [mem_sigma, mem_range] at hp
    dsimp; congr 1; omega

private lemma sum_diag_eq_sum_triangle {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), f k m =
      ∑ m ∈ range (n + 1), ∑ j ∈ range (n - m + 1), f (m + j) m := by
  have hl : ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), f k m =
      ∑ p ∈ (range (n + 1)).sigma (fun k ↦ range (k + 1)), f p.1 p.2 :=
    (Finset.sum_sigma (range (n + 1)) (fun k ↦ range (k + 1)) (fun p ↦ f p.1 p.2)).symm
  have hr : ∑ m ∈ range (n + 1), ∑ j ∈ range (n - m + 1), f (m + j) m =
      ∑ q ∈ (range (n + 1)).sigma (fun m ↦ range (n - m + 1)), f (q.1 + q.2) q.1 :=
    (Finset.sum_sigma (range (n + 1)) (fun m ↦ range (n - m + 1)) (fun q ↦ f (q.1 + q.2) q.1)).symm
  rw [hl, hr]
  refine sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, m⟩ hp
    simp only [mem_sigma, mem_range] at hp ⊢; exact ⟨by omega, by omega⟩
  · rintro ⟨m, j⟩ hq
    simp only [mem_sigma, mem_range] at hq ⊢; exact ⟨by omega, by omega⟩
  · rintro ⟨k, m⟩ hp
    simp only [mem_sigma, mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨m, j⟩ hq
    simp only [mem_sigma, mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨k, m⟩ hp
    simp only [mem_sigma, mem_range] at hp
    dsimp; congr 1; omega

private lemma chu_vandermonde_terminating_2F1_sum {K : Type*} [Field K] [CharZero K] (N : ℕ)
    (b c : K) (hc : ∀ j < N, c + j ≠ 0) :
    ∑ j ∈ range (N + 1),
        (ascPochhammer K j).eval (-(N : K)) * (ascPochhammer K j).eval b /
          ((ascPochhammer K j).eval c * (j ! : K)) =
      (ascPochhammer K N).eval (c - b) / (ascPochhammer K N).eval c := by
  have hcn : (ascPochhammer K N).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc
  rw [eq_div_iff hcn, sum_mul]
  have hcv := ascPochhammer_eval_add_eq_sum (R := K) b (1 - c - (N : K)) N
  have harg_lhs : b + (1 - c - (N : K)) = 1 - (c - b) - (N : K) := by ring
  rw [harg_lhs, ascPochhammer_eval_one_sub_sub_nat] at hcv
  have hsignN : (-1 : K) ^ N * (-1 : K) ^ N = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcb : (ascPochhammer K N).eval (c - b) =
      (-1 : K) ^ N * ∑ j ∈ range (N + 1), (N.choose j : K) *
        (ascPochhammer K j).eval b * (ascPochhammer K (N - j)).eval (1 - c - N) := by
    rw [← hcv, ← mul_assoc, hsignN, one_mul]
  rw [hcb, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hcj : (ascPochhammer K j).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjN hcn
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hsplit : (ascPochhammer K N).eval c =
      (ascPochhammer K j).eval c * (ascPochhammer K (N - j)).eval (c + j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjN, ascPochhammer_eval_add]
  have hrefl : (ascPochhammer K (N - j)).eval (1 - c - N) =
      (-1 : K) ^ (N - j) * (ascPochhammer K (N - j)).eval (c + j) := by
    have harg : 1 - (c + (j : K)) - ((N - j : ℕ) : K) = 1 - c - N := by
      rw [Nat.cast_sub hjN]; ring
    rw [← harg, ascPochhammer_eval_one_sub_sub_nat]
  have hneg : (ascPochhammer K j).eval (-(N : K)) / (j ! : K) =
      (-1 : K) ^ j * (N.choose j : K) :=
    ascPochhammer_eval_neg_natCast_div_factorial N j
  have hsign : (-1 : K) ^ N * (-1 : K) ^ (N - j) = (-1 : K) ^ j := by
    have hsq : (-1 : K) ^ (N - j) * (-1 : K) ^ (N - j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : K) ^ N * (-1 : K) ^ (N - j)
        = (-1 : K) ^ (j + (N - j)) * (-1 : K) ^ (N - j) := by rw [Nat.add_sub_of_le hjN]
      _ = (-1 : K) ^ j * ((-1 : K) ^ (N - j) * (-1 : K) ^ (N - j)) := by rw [pow_add, mul_assoc]
      _ = (-1 : K) ^ j := by rw [hsq, mul_one]
  rw [hsplit, hrefl]
  calc (ascPochhammer K j).eval (-(N : K)) * (ascPochhammer K j).eval b /
          ((ascPochhammer K j).eval c * (j ! : K)) *
        ((ascPochhammer K j).eval c * (ascPochhammer K (N - j)).eval (c + j))
      = ((ascPochhammer K j).eval (-(N : K)) / (j ! : K)) *
          (ascPochhammer K j).eval b * (ascPochhammer K (N - j)).eval (c + j) := by
          field_simp [hcj, hjf]
    _ = ((-1 : K) ^ j * (N.choose j : K)) *
          (ascPochhammer K j).eval b * (ascPochhammer K (N - j)).eval (c + j) := by rw [hneg]
    _ = (-1 : K) ^ N * ((N.choose j : K) * (ascPochhammer K j).eval b *
          ((-1 : K) ^ (N - j) * (ascPochhammer K (N - j)).eval (c + j))) := by
          rw [← hsign]; ring

private lemma rakha_rathie_terminating_aux {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (lam eps beta mu gamma delta : K)
    (hbeta : ∀ k < n, beta + k ≠ 0) (hmu : ∀ k < n, mu + k ≠ 0)
    (hdelta : ∀ k < n, delta + k ≠ 0) (hmul : ∀ k < n, 1 - mu + lam - n + k ≠ 0)
    (heps : ∀ k < n, eps + k ≠ 0) (heps_refl : ∀ k ≤ n, ∀ j < k, 1 - eps - k + j ≠ 0) :
    terminatingKampeDeFeriet n n ![-(n : K), lam] ![eps] ![beta - eps, gamma]
        ![beta, mu] ![] ![delta] 1 1 =
      ((ascPochhammer K n).eval (mu - lam) / (ascPochhammer K n).eval mu) *
        terminating4F3One n lam (beta - eps) (delta - gamma) beta delta (1 - mu + lam - n) := by
  have hbetan : (ascPochhammer K n).eval beta ≠ 0 := ascPochhammer_eval_ne_zero hbeta
  have hmun : (ascPochhammer K n).eval mu ≠ 0 := ascPochhammer_eval_ne_zero hmu
  have hdeltan : (ascPochhammer K n).eval delta ≠ 0 := ascPochhammer_eval_ne_zero hdelta
  have hmuln : (ascPochhammer K n).eval (1 - mu + lam - n) ≠ 0 := ascPochhammer_eval_ne_zero hmul
  have htri := terminatingKampeDeFeriet_eq_sum_triangle (N := n) (L := n) (M := n)
    ![-(n : K), lam] ![eps] ![beta - eps, gamma] ![beta, mu] ![] ![delta] 1 1
    (i₀ := (0 : Fin 2)) (by simp) le_rfl le_rfl
  rw [htri, sum_triangle_eq_sum_diag]
  have hdiag : ∀ k ∈ range (n + 1),
      (∑ m ∈ range (k + 1),
        kampeDeFerietCoeff' ![-(n : K), lam] ![eps] ![beta - eps, gamma]
          ![beta, mu] ![] ![delta] 1 1 (k - m) m) =
      ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval lam /
          ((ascPochhammer K k).eval mu * (k ! : K))) *
        terminatingGeneralized k ![-(k : K), beta - eps, delta - gamma] ![delta, beta] 1 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hbetak : (ascPochhammer K k).eval beta ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hbetan
    have hmuk : (ascPochhammer K k).eval mu ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hmun
    have hdeltak : (ascPochhammer K k).eval delta ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hkn hdeltan
    have hepsk : (ascPochhammer K k).eval eps ≠ 0 :=
      ascPochhammer_eval_ne_zero fun j hj ↦ heps j (hj.trans_le hkn)
    have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hshep := sheppard_terminating_3F2 k (beta - eps) gamma delta (1 - eps - k)
      (fun j hj ↦ hdelta j (hj.trans_le hkn)) (heps_refl k hkn)
      (fun j hj ↦ by convert hbeta j (hj.trans_le hkn) using 1; ring)
    have harg_b : 1 + (beta - eps) - (1 - eps - k) - k = beta := by ring
    rw [harg_b] at hshep
    have hrefl_e : (ascPochhammer K k).eval (1 - eps - k) =
        (-1 : K) ^ k * (ascPochhammer K k).eval eps :=
      ascPochhammer_eval_one_sub_sub_nat k eps
    have hrefl_b : (ascPochhammer K k).eval ((1 - eps - k) - (beta - eps)) =
        (-1 : K) ^ k * (ascPochhammer K k).eval beta := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        ascPochhammer_eval_one_sub_sub_nat k beta
    have hshep_div : (ascPochhammer K k).eval eps *
        terminatingGeneralized k ![-(k : K), beta - eps, gamma] ![delta, 1 - eps - k] 1 =
      (ascPochhammer K k).eval beta *
        terminatingGeneralized k ![-(k : K), beta - eps, delta - gamma] ![delta, beta] 1 := by
      apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : K) ≠ 0))
      calc (-1 : K) ^ k * ((ascPochhammer K k).eval eps *
              terminatingGeneralized k ![-(k : K), beta - eps, gamma] ![delta, 1 - eps - k] 1)
          = (ascPochhammer K k).eval (1 - eps - k) *
              terminatingGeneralized k ![-(k : K), beta - eps, gamma] ![delta, 1 - eps - k] 1 := by
              rw [hrefl_e]; ring
        _ = (ascPochhammer K k).eval ((1 - eps - k) - (beta - eps)) *
              terminatingGeneralized k ![-(k : K), beta - eps, delta - gamma] ![delta, beta] 1 :=
              hshep
        _ = (-1 : K) ^ k * ((ascPochhammer K k).eval beta *
              terminatingGeneralized k ![-(k : K), beta - eps, delta - gamma]
                ![delta, beta] 1) := by
              rw [hrefl_b]; ring
    have hinner : (∑ m ∈ range (k + 1),
        kampeDeFerietCoeff' ![-(n : K), lam] ![eps] ![beta - eps, gamma]
          ![beta, mu] ![] ![delta] 1 1 (k - m) m) =
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval lam *
            (ascPochhammer K k).eval eps /
            ((ascPochhammer K k).eval beta * (ascPochhammer K k).eval mu * (k ! : K))) *
          terminatingGeneralized k ![-(k : K), beta - eps, gamma] ![delta, 1 - eps - k] 1 := by
      rw [terminatingGeneralized_def, mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hkm_add : k - m + m = k := Nat.sub_add_cancel hmk
      have hkm_fac : ((k - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k - m).factorial_ne_zero
      have hm_fac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hdm : (ascPochhammer K m).eval delta ≠ 0 := ascPochhammer_eval_ne_zero_of_le hmk hdeltak
      have he1m : (ascPochhammer K m).eval (1 - eps - k) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le hmk (ascPochhammer_eval_ne_zero (heps_refl k hkn))
      have heps_split : (ascPochhammer K k).eval eps =
          (ascPochhammer K (k - m)).eval eps *
            (ascPochhammer K m).eval (eps + ((k - m : ℕ) : K)) := by
        conv_lhs => rw [← hkm_add, ascPochhammer_eval_add]
      have hrefl_m : (ascPochhammer K m).eval (1 - eps - k) =
          (-1 : K) ^ m * (ascPochhammer K m).eval (eps + ((k - m : ℕ) : K)) := by
        have harg : 1 - (eps + ((k - m : ℕ) : K)) - m = 1 - eps - k := by
          rw [Nat.cast_sub hmk]; ring
        rw [← harg, ascPochhammer_eval_one_sub_sub_nat]
      have heps_m_ne : (ascPochhammer K m).eval (eps + ((k - m : ℕ) : K)) ≠ 0 := by
        rw [hrefl_m] at he1m
        exact right_ne_zero_of_mul he1m
      have hneg_m : (ascPochhammer K m).eval (-(k : K)) / (m ! : K) =
          (-1 : K) ^ m * (k.choose m : K) :=
        ascPochhammer_eval_neg_natCast_div_factorial k m
      have hchoose_m : (k.choose m : K) * (m ! : K) * ((k - m)! : K) = (k ! : K) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
      have hneg_eq : (ascPochhammer K m).eval (-(k : K)) =
          (-1 : K) ^ m * (k ! : K) / ((k - m)! : K) := by
        rw [eq_div_iff hkm_fac, ← hchoose_m]
        have h1 := (div_eq_iff hm_fac).mp hneg_m
        linear_combination (k - m).factorial * h1
      have hsign_m : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [kampeDeFerietCoeff_def', generalizedCoeff_def, hkm_add, Fin.prod_univ_two,
        Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_zero,
        Fin.prod_univ_one, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      rw [heps_split, hrefl_m, hneg_eq]
      field_simp [hbetak, hmuk, hk_fac, hdm, heps_m_ne, hkm_fac, hm_fac]
    rw [hinner]
    field_simp [hbetak, hmuk, hk_fac]
    linear_combination
      ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval lam) * hshep_div
  rw [sum_congr rfl hdiag]
  have hswap_sums :
      (∑ k ∈ range (n + 1),
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval lam /
            ((ascPochhammer K k).eval mu * (k ! : K))) *
          terminatingGeneralized k ![-(k : K), beta - eps, delta - gamma] ![delta, beta] 1) =
      ∑ m ∈ range (n + 1),
        ((ascPochhammer K m).eval (-(n : K)) * (ascPochhammer K m).eval lam *
            (ascPochhammer K m).eval (beta - eps) * (ascPochhammer K m).eval (delta - gamma) /
            ((ascPochhammer K m).eval beta * (ascPochhammer K m).eval delta *
              (ascPochhammer K m).eval mu * (m ! : K))) *
          (-1 : K) ^ m *
          (∑ j ∈ range (n - m + 1),
            (ascPochhammer K j).eval (-(↑(n - m) : K)) * (ascPochhammer K j).eval (lam + m) /
              ((ascPochhammer K j).eval (mu + m) * (j ! : K))) := by
    simp_rw [terminatingGeneralized_def, mul_sum]
    rw [sum_diag_eq_sum_triangle]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hbetam : (ascPochhammer K m).eval beta ≠ 0 := ascPochhammer_eval_ne_zero_of_le hmn hbetan
    have hmum : (ascPochhammer K m).eval mu ≠ 0 := ascPochhammer_eval_ne_zero_of_le hmn hmun
    have hdeltam : (ascPochhammer K m).eval delta ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hmn hdeltan
    have hm_fac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ n - m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hmuj : (ascPochhammer K j).eval (mu + m) ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (m := m + j) (n := n) (by omega) hmun
      rw [ascPochhammer_eval_add] at h
      exact right_ne_zero_of_mul h
    have hj_fac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmj_fac : ((m + j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + j).factorial_ne_zero
    have hneg_split : (ascPochhammer K (m + j)).eval (-(n : K)) =
        (ascPochhammer K m).eval (-(n : K)) * (ascPochhammer K j).eval (-(↑(n - m) : K)) := by
      rw [ascPochhammer_eval_add]
      congr 2; rw [Nat.cast_sub hmn]; ring
    have hlam_split : (ascPochhammer K (m + j)).eval lam =
        (ascPochhammer K m).eval lam * (ascPochhammer K j).eval (lam + m) :=
      ascPochhammer_eval_add m j lam
    have hmu_split : (ascPochhammer K (m + j)).eval mu =
        (ascPochhammer K m).eval mu * (ascPochhammer K j).eval (mu + m) :=
      ascPochhammer_eval_add m j mu
    have hneg_mj : (ascPochhammer K m).eval (-(↑(m + j) : K)) / (m ! : K) =
        (-1 : K) ^ m * ((m + j).choose m : K) :=
      ascPochhammer_eval_neg_natCast_div_factorial (m + j) m
    have hchoose_mj : ((m + j).choose m : K) * (m ! : K) * (j ! : K) = ((m + j)! : K) := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := m + j) (k := m) (Nat.le_add_right m j)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hneg_mj_eq : (ascPochhammer K m).eval (-(↑(m + j) : K)) =
        (-1 : K) ^ m * ((m + j)! : K) / (j ! : K) := by
      rw [eq_div_iff hj_fac, ← hchoose_mj]
      have h1 := (div_eq_iff hm_fac).mp hneg_mj
      linear_combination j.factorial * h1
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [hneg_split, hlam_split, hmu_split, hneg_mj_eq]
    field_simp [hbetam, hmum, hdeltam, hm_fac, hmuj, hj_fac, hmj_fac]
  rw [hswap_sums, terminating4F3One_def, terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hcv := chu_vandermonde_terminating_2F1_sum (n - m) (lam + m) (mu + m)
    fun j hj ↦ by
      have h := hmu (m + j) (by omega)
      rw [Nat.cast_add] at h
      simpa only [add_assoc] using h
  have hsub_arg : (mu + (m : K)) - (lam + m) = mu - lam := by ring
  rw [hsub_arg] at hcv
  rw [hcv]
  have hmu_n : (ascPochhammer K n).eval mu =
      (ascPochhammer K m).eval mu * (ascPochhammer K (n - m)).eval (mu + m) := by
    conv_lhs => rw [← Nat.add_sub_of_le hmn, ascPochhammer_eval_add]
  have hmul_n : (ascPochhammer K n).eval (mu - lam) =
      (ascPochhammer K m).eval (mu - lam) * (ascPochhammer K (n - m)).eval (mu - lam + m) := by
    conv_lhs => rw [← Nat.add_sub_of_le hmn, ascPochhammer_eval_add]
  have hrefl_ml : (ascPochhammer K m).eval (1 - mu + lam - n) =
      (-1 : K) ^ m * (ascPochhammer K m).eval (mu - lam + (n - m : ℕ)) := by
    have harg : 1 - (mu - lam + ((n - m : ℕ) : K)) - m = 1 - mu + lam - n := by
      rw [Nat.cast_sub hmn]; ring
    rw [← harg, ascPochhammer_eval_one_sub_sub_nat]
  have hswap_ml : (ascPochhammer K (n - m)).eval (mu - lam) *
      (ascPochhammer K m).eval (mu - lam + (n - m : ℕ)) =
      (ascPochhammer K m).eval (mu - lam) * (ascPochhammer K (n - m)).eval (mu - lam + m) := by
    rw [← ascPochhammer_eval_add (n - m) m (mu - lam), Nat.sub_add_cancel hmn, hmul_n]
  have hbetam : (ascPochhammer K m).eval beta ≠ 0 := ascPochhammer_eval_ne_zero_of_le hmn hbetan
  have hdeltam : (ascPochhammer K m).eval delta ≠ 0 := ascPochhammer_eval_ne_zero_of_le hmn hdeltan
  have hmum : (ascPochhammer K m).eval mu ≠ 0 := ascPochhammer_eval_ne_zero_of_le hmn hmun
  have hmunm : (ascPochhammer K (n - m)).eval (mu + m) ≠ 0 :=
    ascPochhammer_eval_shift_ne_zero_of_le hmn hmun
  have hmulm : (ascPochhammer K m).eval (1 - mu + lam - n) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le hmn hmuln
  have hm_fac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsign_m : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [hmu_n, hmul_n]
  field_simp [hbetam, hdeltam, hmum, hmunm, hmulm, hm_fac]
  rw [hrefl_ml]
  have hcore : (-1 : K) ^ m * (ascPochhammer K (n - m)).eval (mu - lam) *
      ((-1 : K) ^ m * (ascPochhammer K m).eval (mu - lam + (n - m : ℕ))) =
      (ascPochhammer K m).eval (mu - lam) * (ascPochhammer K (n - m)).eval (mu - lam + m) := by
    calc (-1 : K) ^ m * (ascPochhammer K (n - m)).eval (mu - lam) *
            ((-1 : K) ^ m * (ascPochhammer K m).eval (mu - lam + (n - m : ℕ)))
        = ((-1 : K) ^ m * (-1 : K) ^ m) * ((ascPochhammer K (n - m)).eval (mu - lam) *
            (ascPochhammer K m).eval (mu - lam + (n - m : ℕ))) := by ring
      _ = (ascPochhammer K m).eval (mu - lam) * (ascPochhammer K (n - m)).eval (mu - lam + m) := by
            rw [hsign_m, one_mul, hswap_ml]
  linear_combination
    ((ascPochhammer K m).eval (-(n : K)) * (ascPochhammer K m).eval lam *
      (ascPochhammer K m).eval (beta - eps) * (ascPochhammer K m).eval (delta - gamma)) * hcore

/-- **Terminating Rakha–Rathie reduction** over a characteristic-zero field `K`:
`F^{2:1;2}_{2:0;1}(-n, λ : ε; β - ε, γ | β, μ : --; δ | 1, 1) =`
`((μ - λ)_n / (μ)_n) * ₄F₃(-n, λ, β - ε, δ - γ; β, δ, 1 - μ + λ - n; 1)`. -/
theorem rakha_rathie_terminating {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (lam eps beta mu gamma delta : K)
    (hbeta : ∀ k < n, beta + k ≠ 0) (hmu : ∀ k < n, mu + k ≠ 0)
    (hdelta : ∀ k < n, delta + k ≠ 0) (hmul : ∀ k < n, 1 - mu + lam - n + k ≠ 0) :
    terminatingKampeDeFeriet n n ![-(n : K), lam] ![eps] ![beta - eps, gamma]
        ![beta, mu] ![] ![delta] 1 1 =
      ((ascPochhammer K n).eval (mu - lam) / (ascPochhammer K n).eval mu) *
        terminating4F3One n lam (beta - eps) (delta - gamma) beta delta (1 - mu + lam - n) := by
  classical
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let pochShift : ℕ → K → K[X] := fun m c ↦ ∏ j ∈ range m, (X + C (c + j))
  have hpochShift : ∀ m c x, (pochShift m c).eval x = (ascPochhammer K m).eval (x + c) := by
    intro m c x
    simp only [pochShift, eval_prod, eval_add, eval_X, eval_C]
    clear pochShift
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]; ring
  let pochSub : ℕ → K → K[X] := fun m c ↦ ∏ j ∈ range m, (C (c + j) - X)
  have hpochSub : ∀ m c x, (pochSub m c).eval x = (ascPochhammer K m).eval (c - x) := by
    intro m c x
    simp only [pochSub, eval_prod, eval_sub, eval_X, eval_C]
    clear pochSub
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]; ring
  let P_lhs : K[X] := ∑ l ∈ range (n + 1), ∑ m ∈ range (n + 1),
    C ((∏ i : Fin 2, (ascPochhammer K (l + m)).eval (![-(n : K), lam] i)) *
        (ascPochhammer K m).eval gamma /
        ((∏ i : Fin 2, (ascPochhammer K (l + m)).eval (![beta, mu] i)) *
          (ascPochhammer K m).eval delta * (l.factorial : K) * (m.factorial : K))) *
      pochShift l 0 * pochSub m beta
  let P_rhs : K[X] :=
    C ((ascPochhammer K n).eval (mu - lam) / (ascPochhammer K n).eval mu) *
      ∑ m ∈ range (n + 1),
        C ((ascPochhammer K m).eval (-(n : K)) * (ascPochhammer K m).eval lam *
            (ascPochhammer K m).eval (delta - gamma) /
            ((m.factorial : K) * (ascPochhammer K m).eval beta * (ascPochhammer K m).eval delta *
              (ascPochhammer K m).eval (1 - mu + lam - n))) *
          pochSub m beta
  have hP : P_lhs = P_rhs := by
    let bad : Finset K :=
      ((range n).image fun j : ℕ ↦ -(j : K)) ∪
      ((range (2 * n + 2)).image fun j : ℕ ↦ (1 : K) - (n : K) + (j : K))
    have hinf : (Set.univ \ (bad : Set K)).Infinite :=
      Set.infinite_univ.sdiff bad.finite_toSet
    refine eq_of_infinite_eval_eq P_lhs P_rhs (hinf.mono fun x hx ↦ ?_)
    have hx_not : x ∉ bad := hx.2
    have hx_eps : ∀ k < n, x + k ≠ 0 := fun k hk h0 ↦
      hx_not (mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr hk, by linear_combination -h0⟩))
    have hx_refl : ∀ k ≤ n, ∀ j < k, 1 - x - k + j ≠ 0 := fun k hk j hj h0 ↦
      hx_not (mem_union_right _
        (mem_image.mpr ⟨n - k + j, mem_range.mpr (by omega), by
          rw [Nat.cast_add, Nat.cast_sub hk]; linear_combination h0⟩))
    have haux := rakha_rathie_terminating_aux n lam x beta mu gamma delta
      hbeta hmu hdelta hmul hx_eps hx_refl
    have hlhs_x :
        terminatingKampeDeFeriet n n ![-(n : K), lam] ![x] ![beta - x, gamma]
            ![beta, mu] ![] ![delta] 1 1 =
          ∑ l ∈ range (n + 1), ∑ m ∈ range (n + 1),
            (∏ i : Fin 2, (ascPochhammer K (l + m)).eval (![-(n : K), lam] i)) *
              (ascPochhammer K m).eval gamma /
              ((∏ i : Fin 2, (ascPochhammer K (l + m)).eval (![beta, mu] i)) *
                (ascPochhammer K m).eval delta * (l.factorial : K) * (m.factorial : K)) *
              (ascPochhammer K l).eval x * (ascPochhammer K m).eval (beta - x) := by
      rw [terminatingKampeDeFeriet_def]
      refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
      rw [kampeDeFerietCoeff_def']
      simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, mul_one]
      ring
    simp only [Set.mem_ofPred_eq, P_lhs, P_rhs, eval_finsetSum, eval_mul, eval_C, hpochShift,
      hpochSub, add_zero]
    rw [← hlhs_x, haux, terminating4F3One_def, terminatingGeneralized_def]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    ring
  have hev := congrArg (eval eps) hP
  simp only [P_lhs, P_rhs, eval_finsetSum, eval_mul, eval_C, hpochShift, hpochSub, add_zero] at hev
  have hlhs_eq :
      terminatingKampeDeFeriet n n ![-(n : K), lam] ![eps] ![beta - eps, gamma]
          ![beta, mu] ![] ![delta] 1 1 =
        ∑ l ∈ range (n + 1), ∑ m ∈ range (n + 1),
          (∏ i : Fin 2, (ascPochhammer K (l + m)).eval (![-(n : K), lam] i)) *
            (ascPochhammer K m).eval gamma /
            ((∏ i : Fin 2, (ascPochhammer K (l + m)).eval (![beta, mu] i)) *
              (ascPochhammer K m).eval delta * (l.factorial : K) * (m.factorial : K)) *
            (ascPochhammer K l).eval eps * (ascPochhammer K m).eval (beta - eps) := by
    rw [terminatingKampeDeFeriet_def]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
    rw [kampeDeFerietCoeff_def']
    simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one]
    ring
  rw [hlhs_eq, hev, terminating4F3One_def, terminatingGeneralized_def]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  ring

/-- Infinite-series form of the terminating Rakha–Rathie reduction over a topological field `K`
of characteristic zero. -/
theorem rakha_rathie_terminating_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (n : ℕ) (lam eps beta mu gamma delta : K)
    (hbeta : ∀ k < n, beta + k ≠ 0) (hmu : ∀ k < n, mu + k ≠ 0)
    (hdelta : ∀ k < n, delta + k ≠ 0) (hmul : ∀ k < n, 1 - mu + lam - n + k ≠ 0) :
    kampeDeFeriet' ![-(n : K), lam] ![eps] ![beta - eps, gamma] ![beta, mu] ![] ![delta] 1 1 =
      ((ascPochhammer K n).eval (mu - lam) / (ascPochhammer K n).eval mu) *
        generalized ![-(n : K), lam, beta - eps, delta - gamma]
          ![beta, delta, 1 - mu + lam - n] 1 := by
  have hkf := terminatingKampeDeFeriet_eq_kampeDeFeriet_of_neg_natCast_left (N := n) (L := n)
    (M := n) ![-(n : K), lam] ![eps] ![beta - eps, gamma] ![beta, mu] ![] ![delta] 1 1
    (i₀ := (0 : Fin 2)) (by simp) le_rfl le_rfl
  rw [← hkf,
    rakha_rathie_terminating n lam eps beta mu gamma delta hbeta hmu hdelta hmul,
    terminating4F3One_def,
    terminatingGeneralized_eq_generalized (m := n) (i₀ := (0 : Fin 4)) (ha := by simp)]

/-- Non-vacuity rational witness for `Hypergeometric.rakha_rathie_terminating`:
at `n = 1`, `(λ, ε, β, μ, γ, δ) = (1, 1, 2, 3, 1, 2)`, both sides equal `3 / 4`. -/
theorem rakha_rathie_terminating_witness_rat :
    terminatingKampeDeFeriet 1 1 ![-(1 : ℚ), 1] ![1] ![2 - 1, 1] ![2, 3] ![] ![2] 1 1 =
      (3 : ℚ) / 4 := by
  have h := rakha_rathie_terminating (K := ℚ) 1 1 1 2 3 1 2
    (fun k hk ↦ by interval_cases k; norm_num)
    (fun k hk ↦ by interval_cases k; norm_num)
    (fun k hk ↦ by interval_cases k; norm_num)
    (fun k hk ↦ by interval_cases k; norm_num)
  rw [Nat.cast_one] at h
  rw [h, terminating4F3One_one]
  simp only [ascPochhammer_one, eval_X]
  norm_num

end KummerAndRakhaRathie

end Hypergeometric
