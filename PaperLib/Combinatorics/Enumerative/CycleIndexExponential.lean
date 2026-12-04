module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

import PaperLib.RingTheory.HabiroRing.QFallingFactorial
import Mathlib.Algebra.BigOperators.Field

/-!
# Cycle-Index Exponential Generating Series and Finite $q$-Binomial Products

This module develops the cycle-index partition weighted sums
$$Z_m(c) = \sum_{\mu \vdash m} \frac{1}{z_\mu} \prod_{j \in \mu} c_j$$
over arbitrary commutative $\mathbb{Q}$-algebras $A$, their marked-part recursion, formal power
series logarithmic-derivative uniqueness, rational-factor cycle-index product expansions, and finite
$q$-binomial product expansions over arbitrary commutative rings $R$.

## Main declarations

- `Nat.Partition.cycleIndexSum`, `Nat.Partition.cycleIndexSum_def`,
  `Nat.Partition.cycleIndexSum_eq_sum_algebraMap`, `Nat.Partition.cycleIndexSum_zero`,
  `Nat.Partition.cycleIndexSum_one`, `Nat.Partition.cycleIndexSum_two`,
  `Nat.Partition.cycleIndexSum_congr`, `Nat.Partition.map_cycleIndexSum`:
  cycle-index partition weighted sums over commutative $\mathbb{Q}$-algebras and basic evaluations.
- `Nat.Partition.zPart_partitionWithPartEquiv`, `Nat.Partition.mul_cycleIndexSum_eq_sum`,
  `Nat.Partition.succ_mul_cycleIndexSum_eq_sum_range`:
  centralizer-weight scaling under part removal and the marked-part partition recurrence.
- `PowerSeries.cycleIndexGenSeries`, `PowerSeries.derivative_cycleIndexGenSeries`,
  `PowerSeries.eq_cycleIndexGenSeries_of_derivative`,
  `PowerSeries.cycleIndexGenSeries_eq_of_derivative`,
  `PowerSeries.coeff_prod_one_add_div_one_add`, `PowerSeries.coeff_prod_one_add_smul_X`,
  `PowerSeries.coeff_prod_inv_one_sub_smul_X`:
  exponential cycle-index generating series, logarithmic-derivative uniqueness, and rational-factor
  product formulas.
- `QAnalogue.prod_one_add_qPow_mul_X`, `QAnalogue.coeff_prod_inv_one_sub_qPow_mul_X`,
  `QAnalogue.prod_inv_one_sub_qPow_mul_X`, `QAnalogue.coeff_prod_inv_one_sub_C_mul_X`,
  `QAnalogue.cycleIndexSum_neg_one_pow_mul_qInt_eq_qBinom`,
  `QAnalogue.cycleIndexSum_mul_qInt_eq_qBinom`, `QAnalogue.cycleIndexSum_two_rat_witness`,
  `QAnalogue.polyQBinom_three_two_eval_two_witness`:
  finite $q$-binomial product expansions over arbitrary commutative rings, cycle-index $q$-integer
  bridges, and concrete evaluation witnesses on canonical `QAnalogue.polyQBinom`.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace Nat.Partition

/-! ### Cycle-index partition weighted sums -/

section CycleIndexSum

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- The cycle-index partition weighted sum
$$Z_m(c) = \sum_{\mu \vdash m} \frac{1}{z_\mu} \prod_{j \in \mu} c_j$$
over a commutative $\mathbb{Q}$-algebra `A`, where $z_\mu = \prod_i i^{m_i} m_i!$ is the
symmetric-group centralizer weight `TauCeti.zPart μ`. -/
def cycleIndexSum (c : ℕ → A) (m : ℕ) : A :=
  ∑ μ : m.Partition, (TauCeti.zPart μ : ℚ)⁻¹ • (μ.parts.map c).prod

/-- Definitional unfolding of `Nat.Partition.cycleIndexSum`. -/
theorem cycleIndexSum_def (c : ℕ → A) (m : ℕ) :
    cycleIndexSum c m = ∑ μ : m.Partition, (TauCeti.zPart μ : ℚ)⁻¹ • (μ.parts.map c).prod :=
  rfl

/-- Algebra-map product form of `Nat.Partition.cycleIndexSum`. -/
theorem cycleIndexSum_eq_sum_algebraMap (c : ℕ → A) (m : ℕ) :
    cycleIndexSum c m =
      ∑ μ : m.Partition, algebraMap ℚ A (TauCeti.zPart μ : ℚ)⁻¹ * (μ.parts.map c).prod := by
  simp only [cycleIndexSum_def, Algebra.smul_def]

/-- Empty partition base case $Z_0(c) = 1$. -/
@[simp, grind =]
theorem cycleIndexSum_zero (c : ℕ → A) : cycleIndexSum c 0 = 1 := by
  simp [cycleIndexSum_def, TauCeti.zPart_def]

/-- Degree-one evaluation $Z_1(c) = c_1$. -/
@[simp, grind =]
theorem cycleIndexSum_one (c : ℕ → A) : cycleIndexSum c 1 = c 1 := by
  simp [cycleIndexSum_def, TauCeti.zPart_def]

/-- Congruence of `Nat.Partition.cycleIndexSum` on parts in `1 .. m`. -/
theorem cycleIndexSum_congr {c₁ c₂ : ℕ → A} {m : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ m → c₁ j = c₂ j) :
    cycleIndexSum c₁ m = cycleIndexSum c₂ m := by
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 2
  exact Multiset.map_congr rfl fun j hj ↦ h j (μ.parts_pos hj) (μ.le_of_mem_parts hj)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`Nat.Partition.cycleIndexSum`. -/
theorem map_cycleIndexSum (f : A →+* B) (c : ℕ → A) (m : ℕ) :
    f (cycleIndexSum c m) = cycleIndexSum (fun j ↦ f (c j)) m := by
  have hrat : ∀ q : ℚ, f (algebraMap ℚ A q) = algebraMap ℚ B q := fun q ↦
    RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ A)) (algebraMap ℚ B)) q
  simp only [cycleIndexSum_eq_sum_algebraMap, map_sum, map_mul, hrat,
    Multiset.map_map, Function.comp_def, map_multiset_prod]

end CycleIndexSum

/-! ### Marked-part partition recurrence -/

section MarkedPartRecurrence

/-- Removing one occurrence of a part `j` from a partition `μ` of `m` multiplies the centralizer
weight `TauCeti.zPart` by `j * μ.1.parts.count j`:
`TauCeti.zPart (partitionWithPartEquiv hj1 hj μ) * j * μ.1.parts.count j = TauCeti.zPart μ.1`. -/
theorem zPart_partitionWithPartEquiv {m j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ m)
    (μ : {μ : m.Partition // j ∈ μ.parts}) :
    TauCeti.zPart (partitionWithPartEquiv hj1 hj μ) * j * μ.1.parts.count j =
      TauCeti.zPart μ.1 := by
  classical
  set ν := partitionWithPartEquiv hj1 hj μ
  have hparts : μ.1.parts = j ::ₘ ν.parts := by
    rw [partitionWithPartEquiv_apply_parts, Multiset.cons_erase μ.2]
  set s : Finset ℕ := insert j ν.parts.toFinset
  have hsub_ν : ν.parts.toFinset ⊆ s := Finset.subset_insert j _
  have hsub_μ : μ.1.parts.toFinset ⊆ s := by
    intro i hi
    rw [Multiset.mem_toFinset, hparts, Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hi)
  have hprod_erase :
      (∏ i ∈ s.erase j, i ^ μ.1.parts.count i * (μ.1.parts.count i)!) =
        ∏ i ∈ s.erase j, i ^ ν.parts.count i * (ν.parts.count i)! := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [hparts, Multiset.count_cons_of_ne hne]
  have hcount_j : μ.1.parts.count j = ν.parts.count j + 1 := by
    rw [hparts, Multiset.count_cons_self]
  rw [TauCeti.zPart_eq_prod_of_subset μ.1 hsub_μ, TauCeti.zPart_eq_prod_of_subset ν hsub_ν,
    ← Finset.mul_prod_erase s _ (Finset.mem_insert_self j _),
    ← Finset.mul_prod_erase s _ (Finset.mem_insert_self j _), hprod_erase, hcount_j,
    pow_succ j (ν.parts.count j), Nat.factorial_succ]
  ring

/-- **Marked-part recurrence for cycle-index sums**: for every `m : ℕ` and any sequence
`c : ℕ → A` in a commutative $\mathbb{Q}$-algebra `A`,
$$(m : A) \, Z_m(c) = \sum_{j = 1}^{m} c_j \, Z_{m - j}(c).$$ -/
theorem mul_cycleIndexSum_eq_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    (c : ℕ → A) (m : ℕ) :
    (m : A) * cycleIndexSum c m =
      ∑ j ∈ Finset.Icc 1 m, c j * cycleIndexSum c (m - j) := by
  classical
  have hm_sum : ∀ μ : m.Partition, m = ∑ j ∈ Finset.Icc 1 m, j * μ.parts.count j := by
    intro μ
    have hsub : μ.parts.toFinset ⊆ Finset.Icc 1 m := fun j hj ↦
      Finset.mem_Icc.mpr ⟨μ.parts_pos (Multiset.mem_toFinset.mp hj),
        μ.le_of_mem_parts (Multiset.mem_toFinset.mp hj)⟩
    calc
      m = μ.parts.sum := μ.parts_sum.symm
      _ = ∑ j ∈ μ.parts.toFinset, μ.parts.count j * j := by
        rw [Finset.sum_multiset_count]
        simp only [nsmul_eq_mul, Nat.cast_id]
      _ = ∑ j ∈ μ.parts.toFinset, j * μ.parts.count j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j ∈ Finset.Icc 1 m, j * μ.parts.count j := by
        refine Finset.sum_subset hsub fun j _ hj ↦ ?_
        rw [Multiset.count_eq_zero_of_notMem (by simpa using hj), mul_zero]
  have hlhs : (m : A) * cycleIndexSum c m =
      ∑ μ : m.Partition,
        ∑ j ∈ Finset.Icc 1 m,
          (((j * μ.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ : ℚ)) •
            (μ.parts.map c).prod := by
    rw [cycleIndexSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hrat : (m : ℚ) / (TauCeti.zPart μ : ℚ) =
        ∑ j ∈ Finset.Icc 1 m,
          ((j * μ.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ : ℚ) := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast hm_sum μ
    have hmA : (m : A) = algebraMap ℚ A (m : ℚ) := by rw [map_natCast]
    rw [hmA, Algebra.smul_def, ← mul_assoc, ← map_mul, ← div_eq_mul_inv, hrat, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Algebra.smul_def]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  have hsub_sum :
      (∑ μ : m.Partition,
        (((j * μ.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ : ℚ)) •
          (μ.parts.map c).prod) =
      ∑ μ : {μ : m.Partition // j ∈ μ.parts},
        (((j * μ.1.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ.1 : ℚ)) •
          (μ.1.parts.map c).prod := by
    have hfilt :
        (∑ μ : m.Partition,
          if j ∈ μ.parts then
            (((j * μ.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ : ℚ)) •
              (μ.parts.map c).prod
          else 0) =
        ∑ μ : m.Partition,
          (((j * μ.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ : ℚ)) •
            (μ.parts.map c).prod := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      split_ifs with hmem
      · rfl
      · rw [Multiset.count_eq_zero_of_notMem hmem, mul_zero, Nat.cast_zero, zero_div, zero_smul]
    rw [← hfilt, ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter (fun μ : m.Partition ↦ j ∈ μ.parts))
      (fun μ ↦ by simp)
      (fun μ ↦ (((j * μ.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ : ℚ)) •
        (μ.parts.map c).prod)
  rw [hsub_sum]
  set e := partitionWithPartEquiv hj1 hjm
  have hterm : ∀ μ : {μ : m.Partition // j ∈ μ.parts},
      (((j * μ.1.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ.1 : ℚ)) •
        (μ.1.parts.map c).prod =
      c j * ((TauCeti.zPart (e μ) : ℚ)⁻¹ • ((e μ).parts.map c).prod) := by
    intro μ
    have hz_nat : TauCeti.zPart μ.1 = TauCeti.zPart (e μ) * (j * μ.1.parts.count j) := by
      rw [← zPart_partitionWithPartEquiv hj1 hjm μ, mul_assoc]
    have hz_rat : (TauCeti.zPart μ.1 : ℚ) =
        (TauCeti.zPart (e μ) : ℚ) * ((j * μ.1.parts.count j : ℕ) : ℚ) := by
      exact_mod_cast hz_nat
    have hpos_jc : ((j * μ.1.parts.count j : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hj1 (Multiset.count_pos.mpr μ.2)).ne'
    have hpos_z : (TauCeti.zPart (e μ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.zPart_pos (e μ)).ne'
    have hdiv : ((j * μ.1.parts.count j : ℕ) : ℚ) / (TauCeti.zPart μ.1 : ℚ) =
        (TauCeti.zPart (e μ) : ℚ)⁻¹ := by
      rw [hz_rat]
      field_simp
    have hparts : μ.1.parts = j ::ₘ (e μ).parts := by
      rw [partitionWithPartEquiv_apply_parts, Multiset.cons_erase μ.2]
    have hprod : (μ.1.parts.map c).prod = c j * ((e μ).parts.map c).prod := by
      rw [hparts, Multiset.map_cons, Multiset.prod_cons]
    rw [hdiv, hprod, mul_smul_comm]
  simp_rw [hterm]
  rw [Fintype.sum_equiv e _
    (fun ν ↦ c j * ((TauCeti.zPart ν : ℚ)⁻¹ • (ν.parts.map c).prod)) (fun _ ↦ rfl),
    ← Finset.mul_sum, cycleIndexSum_def]

private lemma sum_Icc_one_succ_eq_sum_range {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m + 1), f j = ∑ j ∈ Finset.range (m + 1), f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Shifted `Finset.range` form of the marked-part recurrence for cycle-index sums:
$$((m + 1 : \mathbb{N}) : A) \, Z_{m + 1}(c) = \sum_{j = 0}^{m} c_{j + 1} \, Z_{m - j}(c).$$ -/
theorem succ_mul_cycleIndexSum_eq_sum_range {A : Type*} [CommRing A] [Algebra ℚ A]
    (c : ℕ → A) (m : ℕ) :
    ((m + 1 : ℕ) : A) * cycleIndexSum c (m + 1) =
      ∑ j ∈ Finset.range (m + 1), c (j + 1) * cycleIndexSum c (m - j) := by
  rw [mul_cycleIndexSum_eq_sum c (m + 1),
    sum_Icc_one_succ_eq_sum_range (fun j ↦ c j * cycleIndexSum c (m + 1 - j)) m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ]

/-- Degree-two evaluation $Z_2(c) = \frac{1}{2}(c_1^2 + c_2)$. -/
theorem cycleIndexSum_two {A : Type*} [CommRing A] [Algebra ℚ A] (c : ℕ → A) :
    cycleIndexSum c 2 = (2 : ℚ)⁻¹ • (c 1 ^ 2 + c 2) := by
  have hrec := succ_mul_cycleIndexSum_eq_sum_range c 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, cycleIndexSum_one, Nat.sub_self, cycleIndexSum_zero, mul_one] at hrec
  have h2 : ((2 : ℕ) : A) = algebraMap ℚ A 2 := by rw [map_ofNat, Nat.cast_ofNat]
  calc
    cycleIndexSum c 2
      = (2 : ℚ)⁻¹ • (((2 : ℕ) : A) * cycleIndexSum c 2) := by
        rw [h2, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num),
          map_one, one_mul]
    _ = (2 : ℚ)⁻¹ • (c 1 ^ 2 + c 2) := by
        rw [hrec, sq, add_comm]

end MarkedPartRecurrence

end Nat.Partition

/-! ### Cycle-index generating series and rational-factor products -/

namespace PowerSeries

section CycleIndexGenSeries

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- The cycle-index exponential generating series
$$Z(c; X) = \sum_{m = 0}^{\infty} Z_m(c) \, X^m \in A\llbracket X \rrbracket$$
over a commutative $\mathbb{Q}$-algebra `A`. -/
noncomputable def cycleIndexGenSeries (c : ℕ → A) : PowerSeries A :=
  mk fun m ↦ Nat.Partition.cycleIndexSum c m

/-- Definitional unfolding of `PowerSeries.cycleIndexGenSeries`. -/
theorem cycleIndexGenSeries_def (c : ℕ → A) :
    cycleIndexGenSeries c = mk fun m ↦ Nat.Partition.cycleIndexSum c m :=
  rfl

/-- Coefficient extraction from `PowerSeries.cycleIndexGenSeries`. -/
@[simp, grind =]
theorem coeff_cycleIndexGenSeries (c : ℕ → A) (m : ℕ) :
    coeff m (cycleIndexGenSeries c) = Nat.Partition.cycleIndexSum c m := by
  simp [cycleIndexGenSeries_def]

/-- Constant coefficient of `PowerSeries.cycleIndexGenSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_cycleIndexGenSeries (c : ℕ → A) :
    constantCoeff (cycleIndexGenSeries c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_cycleIndexGenSeries, Nat.Partition.cycleIndexSum_zero]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with
`PowerSeries.cycleIndexGenSeries`. -/
theorem map_cycleIndexGenSeries (f : A →+* B) (c : ℕ → A) :
    map f (cycleIndexGenSeries c) = cycleIndexGenSeries (fun j ↦ f (c j)) := by
  ext m
  simp [Nat.Partition.map_cycleIndexSum]

/-- **Logarithmic-derivative differential equation** for `PowerSeries.cycleIndexGenSeries`:
$$\frac{d}{dX} Z(c; X) = \Bigl(\sum_{j = 0}^{\infty} c_{j + 1} X^j\Bigr) Z(c; X).$$ -/
theorem derivative_cycleIndexGenSeries (c : ℕ → A) :
    d⁄dX (cycleIndexGenSeries c) = (mk fun j ↦ c (j + 1)) * cycleIndexGenSeries c := by
  ext m
  rw [coeff_derivative, coeff_cycleIndexGenSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (mk fun k ↦ c (k + 1)) * coeff j (cycleIndexGenSeries c))]
  simp only [coeff_mk, coeff_cycleIndexGenSeries]
  rw [← Nat.Partition.succ_mul_cycleIndexSum_eq_sum_range c m, mul_comm]
  push_cast
  rfl

/-- **Logarithmic-derivative uniqueness**: if $F \in A\llbracket X \rrbracket$ satisfies
`constantCoeff F = 1` and $F' = (\sum_{j \ge 0} c_{j + 1} X^j) F$, then for every
$m \in \mathbb{N}$, `coeff m F = Nat.Partition.cycleIndexSum c m`. -/
theorem eq_cycleIndexGenSeries_of_derivative (c : ℕ → A) {F : PowerSeries A}
    (h0 : constantCoeff F = 1)
    (hderiv : d⁄dX F = (mk fun j ↦ c (j + 1)) * F) (m : ℕ) :
    coeff m F = Nat.Partition.cycleIndexSum c m := by
  rw [← coeff_cycleIndexGenSeries c m]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, h0, constantCoeff_cycleIndexGenSeries]
    | succ k =>
      have hmul : coeff k ((mk fun j ↦ c (j + 1)) * F) =
          coeff k ((mk fun j ↦ c (j + 1)) * cycleIndexGenSeries c) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hlt : x.2 < k + 1 := by
          have hmem := Finset.mem_antidiagonal.mp hx
          omega
        rw [ih x.2 hlt]
      have hcd : coeff (k + 1) F * ((k + 1 : ℕ) : A) =
          coeff (k + 1) (cycleIndexGenSeries c) * ((k + 1 : ℕ) : A) := by
        have h1 := congrArg (coeff k) hderiv
        have h2 := congrArg (coeff k) (derivative_cycleIndexGenSeries c)
        rw [coeff_derivative] at h1 h2
        push_cast at h1 h2 ⊢
        exact h1.trans (hmul.trans h2.symm)
      have hinv : ((k + 1 : ℕ) : A) * algebraMap ℚ A ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
        rw [← map_natCast (algebraMap ℚ A) (k + 1), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), map_one]
      calc
        coeff (k + 1) F
          = coeff (k + 1) F * (((k + 1 : ℕ) : A) * algebraMap ℚ A ((k + 1 : ℕ) : ℚ)⁻¹) := by
            rw [hinv, mul_one]
        _ = (coeff (k + 1) F * ((k + 1 : ℕ) : A)) * algebraMap ℚ A ((k + 1 : ℕ) : ℚ)⁻¹ := by
            rw [mul_assoc]
        _ = (coeff (k + 1) (cycleIndexGenSeries c) * ((k + 1 : ℕ) : A)) *
              algebraMap ℚ A ((k + 1 : ℕ) : ℚ)⁻¹ := by
            rw [hcd]
        _ = coeff (k + 1) (cycleIndexGenSeries c) := by
            rw [mul_assoc, hinv, mul_one]

/-- Series form of logarithmic-derivative uniqueness: under `constantCoeff F = 1` and
$F' = (\sum_{j \ge 0} c_{j + 1} X^j) F$, one has $F = Z(c; X)$. -/
theorem cycleIndexGenSeries_eq_of_derivative (c : ℕ → A) {F : PowerSeries A}
    (h0 : constantCoeff F = 1)
    (hderiv : d⁄dX F = (mk fun j ↦ c (j + 1)) * F) :
    F = cycleIndexGenSeries c := by
  ext m
  rw [eq_cycleIndexGenSeries_of_derivative c h0 hderiv m, coeff_cycleIndexGenSeries]

end CycleIndexGenSeries

section RationalFactorProduct

private lemma derivative_one_add_smul_X {A : Type*} [CommRing A] (u : A) :
    d⁄dX (1 + u • (X : PowerSeries A)) =
      (mk fun j ↦ (-1 : A) ^ j * u ^ (j + 1)) * (1 + u • (X : PowerSeries A)) := by
  have hux : u • (X : PowerSeries A) = C u * X := by ext n; simp
  have hux_deriv : d⁄dX (u • (X : PowerSeries A)) = C u := by
    rw [Derivation.map_smul, derivative_X]
    ext n
    simp [coeff_C]
  rw [map_add, derivative_one, zero_add, hux_deriv, hux]
  ext (_ | m)
  · simp
  · rw [mul_add, mul_one, ← mul_assoc, mul_comm _ (C u), mul_assoc]
    simp only [map_add, coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      coeff_C_mul, coeff_succ_mul_X, coeff_mk]
    rw [pow_succ (-1 : A) m, pow_succ u (m + 1)]
    ring

private lemma derivative_invOfUnit_one_add_smul_X {A : Type*} [CommRing A] (v : A) :
    d⁄dX (invOfUnit (1 + v • (X : PowerSeries A)) 1) =
      -(mk fun j ↦ (-1 : A) ^ j * v ^ (j + 1)) *
        invOfUnit (1 + v • (X : PowerSeries A)) 1 := by
  set p : PowerSeries A := 1 + v • X
  set q : PowerSeries A := invOfUnit p 1
  have hp1 : constantCoeff p = ((1 : Aˣ) : A) := by simp [p]
  have hpq : p * q = 1 := mul_invOfUnit p 1 hp1
  have hqp : q * p = 1 := invOfUnit_mul p 1 hp1
  have hunit : IsUnit p := ⟨⟨p, q, hpq, hqp⟩, rfl⟩
  have hleib : p * d⁄dX q + q * d⁄dX p = 0 := by
    have h0 : d⁄dX (p * q) = 0 := by rw [hpq, derivative_one]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    exact h0
  refine hunit.mul_left_cancel ?_
  have hp_deriv : p * (mk fun j ↦ (-1 : A) ^ j * v ^ (j + 1)) = d⁄dX p := by
    rw [mul_comm, ← derivative_one_add_smul_X v]
  calc
    p * d⁄dX q
      = -(q * d⁄dX p) := eq_neg_of_add_eq_zero_left hleib
    _ = -(q * (p * (mk fun j ↦ (-1 : A) ^ j * v ^ (j + 1)))) := by rw [hp_deriv]
    _ = p * (-(mk fun j ↦ (-1 : A) ^ j * v ^ (j + 1)) * q) := by ring

private lemma derivative_finset_prod_logDeriv {ι A : Type*} [CommRing A]
    (s : Finset ι) (f h : ι → PowerSeries A)
    (hf : ∀ α ∈ s, d⁄dX (f α) = h α * f α) :
    d⁄dX (∏ α ∈ s, f α) = (∑ α ∈ s, h α) * ∏ α ∈ s, f α := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hf a (Finset.mem_insert_self a s),
      ih (fun α hα ↦ hf α (Finset.mem_insert_of_mem hα))]
    ring

/-- The rational-factor product $\prod_{\alpha \in s} (1 + u_\alpha X)(1 + v_\alpha X)^{-1}$ has
constant coefficient `1`. -/
theorem constantCoeff_prod_one_add_div_one_add {ι A : Type*} [CommRing A]
    (s : Finset ι) (u v : ι → A) :
    constantCoeff
        (∏ α ∈ s, (1 + u α • (X : PowerSeries A)) *
          invOfUnit (1 + v α • (X : PowerSeries A)) 1) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  simp

/-- Logarithmic-derivative differential equation for finite rational-factor products
$\prod_{\alpha \in s} (1 + u_\alpha X)(1 + v_\alpha X)^{-1}$. -/
theorem derivative_prod_one_add_div_one_add {ι A : Type*} [CommRing A]
    (s : Finset ι) (u v : ι → A) :
    d⁄dX
        (∏ α ∈ s, (1 + u α • (X : PowerSeries A)) *
          invOfUnit (1 + v α • (X : PowerSeries A)) 1) =
      (mk fun j ↦ (-1 : A) ^ j * ∑ α ∈ s, (u α ^ (j + 1) - v α ^ (j + 1))) *
        (∏ α ∈ s, (1 + u α • (X : PowerSeries A)) *
          invOfUnit (1 + v α • (X : PowerSeries A)) 1) := by
  have hfactor : ∀ α ∈ s,
      d⁄dX ((1 + u α • (X : PowerSeries A)) *
        invOfUnit (1 + v α • (X : PowerSeries A)) 1) =
      (mk fun j ↦ (-1 : A) ^ j * (u α ^ (j + 1) - v α ^ (j + 1))) *
        ((1 + u α • (X : PowerSeries A)) *
          invOfUnit (1 + v α • (X : PowerSeries A)) 1) := by
    intro α _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one_add_smul_X (u α),
      derivative_invOfUnit_one_add_smul_X (v α)]
    have hsub : (mk fun j ↦ (-1 : A) ^ j * u α ^ (j + 1)) -
        (mk fun j ↦ (-1 : A) ^ j * v α ^ (j + 1)) =
        mk fun j ↦ (-1 : A) ^ j * (u α ^ (j + 1) - v α ^ (j + 1)) := by
      ext j
      simp [mul_sub]
    rw [← hsub]
    ring
  rw [derivative_finset_prod_logDeriv s _ _ hfactor]
  congr 1
  ext j
  simp only [map_sum, coeff_mk, Finset.mul_sum]

/-- **Rational-Factor Cycle-Index Formula**: over any commutative $\mathbb{Q}$-algebra `A`, for
any finite set `s : Finset ι` and functions `u v : ι → A`, the $m$-th coefficient of
$$F(X) = \prod_{\alpha \in s} \frac{1 + u_\alpha X}{1 + v_\alpha X}$$
is the cycle-index partition sum
$$[X^m] F(X) =
  Z_m\Bigl(j \mapsto (-1)^{j - 1} \sum_{\alpha \in s} (u_\alpha^j - v_\alpha^j)\Bigr).$$ -/
theorem coeff_prod_one_add_div_one_add {ι A : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (u v : ι → A) (m : ℕ) :
    coeff m
        (∏ α ∈ s, (1 + u α • (X : PowerSeries A)) *
          invOfUnit (1 + v α • (X : PowerSeries A)) 1) =
      Nat.Partition.cycleIndexSum
        (fun j ↦ (-1 : A) ^ (j - 1) * ∑ α ∈ s, (u α ^ j - v α ^ j)) m := by
  refine eq_cycleIndexGenSeries_of_derivative
    (fun j ↦ (-1 : A) ^ (j - 1) * ∑ α ∈ s, (u α ^ j - v α ^ j))
    (constantCoeff_prod_one_add_div_one_add s u v) ?_ m
  simpa only [Nat.add_sub_cancel] using derivative_prod_one_add_div_one_add s u v

/-- Elementary symmetric specialization of the cycle-index formula:
$$[X^m] \prod_{\alpha \in s} (1 + u_\alpha X) =
  Z_m\Bigl(j \mapsto (-1)^{j - 1} \sum_{\alpha \in s} u_\alpha^j\Bigr).$$ -/
theorem coeff_prod_one_add_smul_X {ι A : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (u : ι → A) (m : ℕ) :
    coeff m (∏ α ∈ s, (1 + u α • (X : PowerSeries A))) =
      Nat.Partition.cycleIndexSum
        (fun j ↦ (-1 : A) ^ (j - 1) * ∑ α ∈ s, u α ^ j) m := by
  have hprod : (∏ α ∈ s, (1 + u α • (X : PowerSeries A))) =
      ∏ α ∈ s, (1 + u α • (X : PowerSeries A)) *
        invOfUnit (1 + (0 : A) • (X : PowerSeries A)) 1 := by
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have h1 : invOfUnit (1 + (0 : A) • (X : PowerSeries A)) 1 = 1 := by
      have hmul : (1 + (0 : A) • (X : PowerSeries A)) *
          invOfUnit (1 + (0 : A) • (X : PowerSeries A)) 1 = 1 :=
        mul_invOfUnit _ 1 (by simp)
      simpa using hmul
    rw [h1, mul_one]
  rw [hprod, coeff_prod_one_add_div_one_add s u (fun _ ↦ 0) m]
  refine Nat.Partition.cycleIndexSum_congr fun j hj1 _ ↦ ?_
  have hj0 : j ≠ 0 := by omega
  simp [zero_pow hj0]

/-- Complete homogeneous specialization of the cycle-index formula:
$$[X^m] \prod_{\alpha \in s} (1 - w_\alpha X)^{-1} =
  Z_m\Bigl(j \mapsto \sum_{\alpha \in s} w_\alpha^j\Bigr).$$ -/
theorem coeff_prod_inv_one_sub_smul_X {ι A : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (w : ι → A) (m : ℕ) :
    coeff m (∏ α ∈ s, invOfUnit (1 - w α • (X : PowerSeries A)) 1) =
      Nat.Partition.cycleIndexSum (fun j ↦ ∑ α ∈ s, w α ^ j) m := by
  have hprod : (∏ α ∈ s, invOfUnit (1 - w α • (X : PowerSeries A)) 1) =
      ∏ α ∈ s, (1 + (0 : A) • (X : PowerSeries A)) *
        invOfUnit (1 + (-w α) • (X : PowerSeries A)) 1 := by
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [hprod, coeff_prod_one_add_div_one_add s (fun _ ↦ 0) (fun α ↦ -w α) m]
  refine Nat.Partition.cycleIndexSum_congr fun j hj1 _ ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel, zero_pow (Nat.succ_ne_zero k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsq : (-1 : A) ^ 2 = 1 := by ring
  have hkk : (-1 : A) ^ k * (-1 : A) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, hsq, one_pow]
  rw [neg_eq_neg_one_mul (w α), mul_pow, pow_succ (-1 : A) k]
  calc
    (-1 : A) ^ k * (0 - (-1 : A) ^ k * -1 * w α ^ (k + 1))
      = ((-1 : A) ^ k * (-1 : A) ^ k) * w α ^ (k + 1) := by ring
    _ = w α ^ (k + 1) := by rw [hkk, one_mul]

end RationalFactorProduct

end PowerSeries

/-! ### Finite $q$-binomial product expansions -/

namespace QAnalogue

section FiniteQBinomialProducts

open scoped Polynomial

/-- **Finite $q$-binomial theorem (rising product form)** over any commutative ring `R`:
$$\prod_{r = 0}^{n - 1} (1 + q^r w X) =
  \sum_{j = 0}^{n} q^{j(j - 1)/2} \binom{n}{j}_q w^j X^j \in R[X].$$ -/
theorem prod_one_add_qPow_mul_X {R : Type*} [CommRing R] (q w : R) (n : ℕ) :
    ∏ r ∈ Finset.range n, (Polynomial.C 1 + Polynomial.C (q ^ r * w) * Polynomial.X) =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (q ^ (j * (j - 1) / 2) * qBinom q n j * w ^ j) * Polynomial.X ^ j := by
  have h := qFallingFactorial_eq_sum_qBinom
    (Polynomial.C q) (1 : R[X]) (-(Polynomial.C w * Polynomial.X)) n
  rw [qFallingFactorial_def] at h
  have hlhs :
      (∏ r ∈ Finset.range n,
        ((1 : R[X]) - (Polynomial.C q) ^ r * (-(Polynomial.C w * Polynomial.X)))) =
      ∏ r ∈ Finset.range n, (Polynomial.C 1 + Polynomial.C (q ^ r * w) * Polynomial.X) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← Polynomial.C_pow, map_one, mul_neg, sub_neg_eq_add, ← mul_assoc, ← Polynomial.C_mul]
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsign : (-1 : R[X]) ^ j * (-(Polynomial.C w * Polynomial.X)) ^ j =
      Polynomial.C (w ^ j) * Polynomial.X ^ j := by
    rw [← mul_pow, neg_one_mul, neg_neg, mul_pow, Polynomial.C_pow]
  have hqb : qBinom (Polynomial.C q) n j = Polynomial.C (qBinom q n j) :=
    (map_qBinom (Polynomial.C : R →+* R[X]) q n j).symm
  rw [Nat.choose_two_right, ← Polynomial.C_pow, hqb, one_pow, mul_one]
  calc
    (-1 : R[X]) ^ j * Polynomial.C (q ^ (j * (j - 1) / 2)) * Polynomial.C (qBinom q n j) *
        (-(Polynomial.C w * Polynomial.X)) ^ j
      = Polynomial.C (q ^ (j * (j - 1) / 2)) * Polynomial.C (qBinom q n j) *
          ((-1 : R[X]) ^ j * (-(Polynomial.C w * Polynomial.X)) ^ j) := by ring
    _ = Polynomial.C (q ^ (j * (j - 1) / 2) * qBinom q n j * w ^ j) * Polynomial.X ^ j := by
        rw [hsign, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]

/-- Coefficient extraction for the reciprocal finite $q$-Pochhammer product
$\prod_{r = 0}^{n - 1} (1 - q^r w X)^{-1}$ over any commutative ring `R`:
$$[X^k] \prod_{r = 0}^{n - 1} (1 - q^r w X)^{-1} = \binom{n + k - 1}{k}_q w^k.$$ -/
theorem coeff_prod_inv_one_sub_qPow_mul_X {R : Type*} [CommRing R] (q w : R) (n k : ℕ) :
    PowerSeries.coeff k
        (∏ r ∈ Finset.range n, PowerSeries.invOfUnit (1 - (q ^ r * w) • PowerSeries.X) 1) =
      qBinom q (n + k - 1) k * w ^ k := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, zero_add]
    cases k with
    | zero => simp
    | succ j =>
      simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self j), zero_mul]
  | succ n ihn =>
    induction k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp
    | succ j ihj =>
      set P : ℕ → PowerSeries R := fun m ↦
        ∏ r ∈ Finset.range m, PowerSeries.invOfUnit (1 - (q ^ r * w) • PowerSeries.X) 1
      have hP_succ : P (n + 1) =
          P n * PowerSeries.invOfUnit (1 - (q ^ n * w) • PowerSeries.X) 1 :=
        Finset.prod_range_succ _ n
      have hinv : PowerSeries.invOfUnit (1 - (q ^ n * w) • (PowerSeries.X : PowerSeries R)) 1 *
          (1 - (q ^ n * w) • PowerSeries.X) = 1 :=
        PowerSeries.invOfUnit_mul _ 1 (by simp)
      have hmul : P (n + 1) * (1 - (q ^ n * w) • PowerSeries.X) = P n := by
        rw [hP_succ, mul_assoc, hinv, mul_one]
      have hcoeff : PowerSeries.coeff (j + 1) (P (n + 1)) -
          (q ^ n * w) * PowerSeries.coeff j (P (n + 1)) =
          PowerSeries.coeff (j + 1) (P n) := by
        have h := congrArg (PowerSeries.coeff (j + 1)) hmul
        rw [mul_sub, mul_one, mul_smul_comm, map_sub, map_smul, PowerSeries.coeff_succ_mul_X,
          smul_eq_mul] at h
        exact h
      have hstep : PowerSeries.coeff (j + 1) (P (n + 1)) =
          PowerSeries.coeff (j + 1) (P n) + (q ^ n * w) * PowerSeries.coeff j (P (n + 1)) := by
        linear_combination hcoeff
      change PowerSeries.coeff (j + 1) (P (n + 1)) =
        qBinom q (n + 1 + (j + 1) - 1) (j + 1) * w ^ (j + 1)
      rw [hstep, ihn (j + 1), ihj]
      have hexp1 : n + (j + 1) - 1 = n + j := by omega
      have hexp2 : n + 1 + j - 1 = n + j := by omega
      have hexp3 : n + 1 + (j + 1) - 1 = (n + j) + 1 := by omega
      have hq : q ^ n = q ^ ((n + j) - j) := by rw [Nat.add_sub_cancel]
      rw [hexp1, hexp2, hexp3]
      calc
        qBinom q (n + j) (j + 1) * w ^ (j + 1) +
            q ^ n * w * (qBinom q (n + j) j * w ^ j)
          = (qBinom q (n + j) (j + 1) + q ^ ((n + j) - j) * qBinom q (n + j) j) *
              w ^ (j + 1) := by
            rw [hq, pow_succ w j]
            ring
        _ = qBinom q ((n + j) + 1) (j + 1) * w ^ (j + 1) := by
            rw [← qBinom_succ_succ' q (n + j) j]

/-- **Finite $q$-binomial theorem (reciprocal power series form)** over any commutative ring `R`:
$$\prod_{r = 0}^{n - 1} (1 - q^r w X)^{-1} =
  \sum_{k = 0}^{\infty} \binom{n + k - 1}{k}_q w^k X^k \in R\llbracket X \rrbracket.$$ -/
theorem prod_inv_one_sub_qPow_mul_X {R : Type*} [CommRing R] (q w : R) (n : ℕ) :
    (∏ r ∈ Finset.range n, PowerSeries.invOfUnit (1 - (q ^ r * w) • PowerSeries.X) 1) =
      PowerSeries.mk fun k ↦ qBinom q (n + k - 1) k * w ^ k := by
  ext k
  simp [coeff_prod_inv_one_sub_qPow_mul_X]

/-- Coefficient extraction for the reciprocal finite $q$-Pochhammer product
$\prod_{r = 0}^{n - 1} (1 - C(q^r w) X)^{-1}$ using `PowerSeries.C` directly (avoiding scalar-action
diamonds when `R` itself is a polynomial ring). -/
theorem coeff_prod_inv_one_sub_C_mul_X {R : Type*} [CommRing R] (q w : R) (n k : ℕ) :
    PowerSeries.coeff k
        (∏ r ∈ Finset.range n,
          PowerSeries.invOfUnit (1 - PowerSeries.C (q ^ r * w) * PowerSeries.X) 1) =
      qBinom q (n + k - 1) k * w ^ k := by
  have h := coeff_prod_inv_one_sub_qPow_mul_X q w n k
  have hsmul : ∀ a : R,
      a • (PowerSeries.X : PowerSeries R) = PowerSeries.C a * PowerSeries.X := by
    intro a
    ext m
    simp
  simp_rw [hsmul] at h
  exact h

end FiniteQBinomialProducts

section CycleIndexQBinomBridge

/-- Cycle-index representation of the rising $q$-binomial coefficients over any commutative
$\mathbb{Q}$-algebra `A`: for $j \le n$,
$$Z_j\bigl(k \mapsto (-1)^{k - 1} w^k [n]_{q^k}\bigr) = q^{j(j - 1)/2} \binom{n}{j}_q w^j.$$ -/
theorem cycleIndexSum_neg_one_pow_mul_qInt_eq_qBinom {A : Type*} [CommRing A] [Algebra ℚ A]
    (q w : A) {n j : ℕ} (hjn : j ≤ n) :
    Nat.Partition.cycleIndexSum (fun k ↦ (-1 : A) ^ (k - 1) * w ^ k * qInt (q ^ k) n) j =
      q ^ (j * (j - 1) / 2) * qBinom q n j * w ^ j := by
  have hpoly := congrArg (fun p : Polynomial A ↦ PowerSeries.coeff j (p : PowerSeries A))
    (prod_one_add_qPow_mul_X q w n)
  have hcoe : ∀ m : ℕ,
      ((∏ r ∈ Finset.range m,
        (Polynomial.C 1 + Polynomial.C (q ^ r * w) * Polynomial.X) : Polynomial A) :
        PowerSeries A) =
      ∏ r ∈ Finset.range m, (1 + (q ^ r * w) • (PowerSeries.X : PowerSeries A)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Polynomial.coe_mul, ih, Finset.prod_range_succ]
      simp [Algebra.smul_def]
  have hrhs :
      PowerSeries.coeff j
        ((∑ i ∈ Finset.range (n + 1),
          Polynomial.C (q ^ (i * (i - 1) / 2) * qBinom q n i * w ^ i) * Polynomial.X ^ i :
          Polynomial A) : PowerSeries A) =
      q ^ (j * (j - 1) / 2) * qBinom q n j * w ^ j := by
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))]
  rw [hcoe n, PowerSeries.coeff_prod_one_add_smul_X] at hpoly
  have hcongr :
      Nat.Partition.cycleIndexSum
        (fun k ↦ (-1 : A) ^ (k - 1) * ∑ r ∈ Finset.range n, (q ^ r * w) ^ k) j =
      Nat.Partition.cycleIndexSum
        (fun k ↦ (-1 : A) ^ (k - 1) * w ^ k * qInt (q ^ k) n) j := by
    refine Nat.Partition.cycleIndexSum_congr fun k _ _ ↦ ?_
    have hsum : (∑ r ∈ Finset.range n, (q ^ r * w) ^ k) = w ^ k * qInt (q ^ k) n := by
      rw [qInt_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r k, mul_comm _ (w ^ k)]
    rw [hsum, mul_assoc]
  exact hcongr.symm.trans (hpoly.trans hrhs)

/-- Cycle-index representation of the complete homogeneous $q$-binomial coefficients over any
commutative $\mathbb{Q}$-algebra `A`: for all $n, k \in \mathbb{N}$,
$$Z_k\bigl(j \mapsto w^j [n]_{q^j}\bigr) = \binom{n + k - 1}{k}_q w^k.$$ -/
theorem cycleIndexSum_mul_qInt_eq_qBinom {A : Type*} [CommRing A] [Algebra ℚ A]
    (q w : A) (n k : ℕ) :
    Nat.Partition.cycleIndexSum (fun j ↦ w ^ j * qInt (q ^ j) n) k =
      qBinom q (n + k - 1) k * w ^ k := by
  have h := PowerSeries.coeff_prod_inv_one_sub_smul_X
    (Finset.range n) (fun r ↦ q ^ r * w) k
  rw [coeff_prod_inv_one_sub_qPow_mul_X] at h
  have hcongr :
      Nat.Partition.cycleIndexSum (fun j ↦ ∑ r ∈ Finset.range n, (q ^ r * w) ^ j) k =
      Nat.Partition.cycleIndexSum (fun j ↦ w ^ j * qInt (q ^ j) n) k := by
    refine Nat.Partition.cycleIndexSum_congr fun j _ _ ↦ ?_
    rw [qInt_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r j, mul_comm _ (w ^ j)]
  exact hcongr.symm.trans h.symm

end CycleIndexQBinomBridge

section Witnesses

/-- Concrete rational evaluation witness: $Z_2(j \mapsto j) = \frac{3}{2}$ in $\mathbb{Q}$. -/
theorem cycleIndexSum_two_rat_witness :
    Nat.Partition.cycleIndexSum (fun j : ℕ ↦ (j : ℚ)) 2 = 3 / 2 := by
  rw [Nat.Partition.cycleIndexSum_two]
  norm_num

/-- Concrete integer evaluation witness on canonical `QAnalogue.polyQBinom`:
$\binom{3}{2}_2 = 7 \ne 3 = \binom{3}{2}$. -/
theorem polyQBinom_three_two_eval_two_witness :
    (polyQBinom ℤ 3 2).eval 2 = 7 ∧ (polyQBinom ℤ 3 2).eval 2 ≠ (Nat.choose 3 2 : ℤ) := by
  simp only [eval_polyQBinom, qBinom_succ_succ, qBinom_self, qBinom_zero_right,
    qBinom_eq_zero_of_lt (2 : ℤ) (by decide : 0 < 1)]
  norm_num

end Witnesses

end QAnalogue
