module

public import PaperLib.Geometry.Complex.HigherComplexStructure.Ideal
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Conjugated Higher Complex Structures and Lagrange Reversion

This module formalizes the Lagrange series-reversion formulas for conjugated higher Beltrami
differentials and conjugated deformed differentials:

- `Complex.conjMu`, `Complex.conjMu2`, `Complex.conjMu3`, `Complex.conjMu4`: the general
  Lagrange reversion formula `{}_k μ` in terms of integer partitions of `k - 2` and its
  closed-form specializations `conjMu_two`, `conjMu_three`, and `conjMu_four`.
- `Complex.conjIdeal_genericZeroFiberIdeal_two`,
  `Complex.conjIdeal_genericZeroFiberIdeal_three`: explicit ideal conjugation identities
  `conjIdeal (genericZeroFiberIdeal ℂ n μ) = genericZeroFiberIdeal ℂ n ({}_• μ)` in orders
  `n = 2, 3`.
- `Complex.conjT`, `Complex.conjT_self`, `Complex.conjT_two_two`, `Complex.conjT_two_three`:
  the conjugated deformed differentials `{}_k t` and low-order evaluations.
- `Complex.conjMu_witness_three`: concrete rational evaluation witness on `μ k = k`.
-/

public section

namespace Complex

open AlgebraicGeometry
open scoped BigOperators

/-! ### Lagrange reversion for conjugated higher Beltrami differentials -/

/-- Lagrange series-reversion formula for the `k`-th conjugated higher Beltrami differential
`{}_k μ` (`k ≥ 2`) in terms of `(μ_2, μ_3, …, μ_k)`:
`{}_k μ = μ̄_2^{-(2k-3)} ∑_{π ⊢ k-2} (-1)^{|π|} (|π| + k - 2)! / ((k - 1)! ∏ π_j!)
  μ̄_2^{k - 2 - |π|} ∏_{j=1}^{k-2} μ̄_{j+2}^{π_j}`. -/
@[expose] noncomputable def conjMu (k : ℕ) (μ : ℕ → ℂ) : ℂ :=
  if 2 ≤ k then
    ((star (μ 2)) ^ (2 * k - 3))⁻¹ *
      ∑ π : Nat.Partition (k - 2),
        ((-1 : ℂ) ^ π.parts.card * ((π.parts.card + (k - 2)).factorial : ℂ) /
          (((k - 1).factorial : ℂ) *
            ∏ j ∈ Finset.Icc 1 (k - 2), ((π.parts.count j).factorial : ℂ))) *
          (star (μ 2)) ^ (k - 2 - π.parts.card) *
          ∏ j ∈ Finset.Icc 1 (k - 2), (star (μ (j + 2))) ^ (π.parts.count j)
  else 0

/-- Unfolding equation for `conjMu`. -/
theorem conjMu_def (k : ℕ) (μ : ℕ → ℂ) :
    conjMu k μ =
      if 2 ≤ k then
        ((star (μ 2)) ^ (2 * k - 3))⁻¹ *
          ∑ π : Nat.Partition (k - 2),
            ((-1 : ℂ) ^ π.parts.card * ((π.parts.card + (k - 2)).factorial : ℂ) /
              (((k - 1).factorial : ℂ) *
                ∏ j ∈ Finset.Icc 1 (k - 2), ((π.parts.count j).factorial : ℂ))) *
              (star (μ 2)) ^ (k - 2 - π.parts.card) *
              ∏ j ∈ Finset.Icc 1 (k - 2), (star (μ (j + 2))) ^ (π.parts.count j)
      else 0 :=
  rfl

/-- `conjMu k μ` vanishes for `k < 2`. -/
@[simp]
theorem conjMu_of_lt_two {k : ℕ} (hk : k < 2) (μ : ℕ → ℂ) : conjMu k μ = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))

/-- Closed-form expression for `{}_2 μ = (μ̄_2)⁻¹`. -/
@[expose] noncomputable def conjMu2 (μ : ℕ → ℂ) : ℂ := (star (μ 2))⁻¹

/-- Unfolding equation for `conjMu2`. -/
theorem conjMu2_def (μ : ℕ → ℂ) : conjMu2 μ = (star (μ 2))⁻¹ :=
  rfl

/-- Evaluation of `conjMu2`. -/
@[simp]
theorem conjMu2_apply (μ : ℕ → ℂ) : conjMu2 μ = (star (μ 2))⁻¹ := rfl

/-- Closed-form expression for `{}_3 μ = -μ̄_3 / μ̄_2^3`. -/
@[expose] noncomputable def conjMu3 (μ : ℕ → ℂ) : ℂ := -star (μ 3) / (star (μ 2)) ^ 3

/-- Unfolding equation for `conjMu3`. -/
theorem conjMu3_def (μ : ℕ → ℂ) : conjMu3 μ = -star (μ 3) / (star (μ 2)) ^ 3 :=
  rfl

/-- Evaluation of `conjMu3`. -/
@[simp]
theorem conjMu3_apply (μ : ℕ → ℂ) : conjMu3 μ = -star (μ 3) / (star (μ 2)) ^ 3 := rfl

/-- Closed-form expression for `{}_4 μ = (-μ̄_2 μ̄_4 + 2 μ̄_3^2) / μ̄_2^5`. -/
@[expose] noncomputable def conjMu4 (μ : ℕ → ℂ) : ℂ :=
  (-star (μ 2) * star (μ 4) + 2 * (star (μ 3)) ^ 2) / (star (μ 2)) ^ 5

/-- Unfolding equation for `conjMu4`. -/
theorem conjMu4_def (μ : ℕ → ℂ) :
    conjMu4 μ = (-star (μ 2) * star (μ 4) + 2 * (star (μ 3)) ^ 2) / (star (μ 2)) ^ 5 :=
  rfl

/-- Evaluation of `conjMu4`. -/
@[simp]
theorem conjMu4_apply (μ : ℕ → ℂ) :
    conjMu4 μ = (-star (μ 2) * star (μ 4) + 2 * (star (μ 3)) ^ 2) / (star (μ 2)) ^ 5 := rfl

/-- For `k = 2`, the Lagrange reversion formula `conjMu 2 μ` reduces to `(μ̄_2)⁻¹`. -/
theorem conjMu_two (μ : ℕ → ℂ) : conjMu 2 μ = conjMu2 μ := by
  rw [conjMu_def, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 2) h), conjMu2_def]
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {default} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun p _ ↦ Subsingleton.elim p _⟩
  rw [huniv, Finset.sum_singleton]
  simp

/-- For `k = 3`, the Lagrange reversion formula `conjMu 3 μ` reduces to `-μ̄_3 / μ̄_2^3`. -/
theorem conjMu_three (μ : ℕ → ℂ) : conjMu 3 μ = conjMu3 μ := by
  rw [conjMu_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 ≤ 3) h), conjMu3_def]
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {default} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun p _ ↦ Subsingleton.elim p _⟩
  rw [huniv, Finset.sum_singleton]
  have hp : (default : Nat.Partition 1).parts = {1} :=
    Nat.Partition.partition_one_parts default
  have hIcc : Finset.Icc 1 (3 - 2) = {1} := by decide
  rw [hIcc]
  simp only [hp, Multiset.card_singleton, Nat.reduceSubDiff, Nat.factorial_two,
    Nat.cast_ofNat, Nat.reduceSub, Nat.factorial_one, Finset.prod_singleton,
    Multiset.count_singleton_self, pow_zero, mul_one, pow_one, Nat.reduceMul]
  ring

private def partitionTwoOnes : Nat.Partition 2 := ⟨{1, 1}, by decide, by decide⟩

private def partitionTwoTwo : Nat.Partition 2 := ⟨{2}, by decide, by decide⟩

private theorem partition_two_univ :
    (Finset.univ : Finset (Nat.Partition 2)) = {partitionTwoOnes, partitionTwoTwo} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : π.parts.sum = 2 := π.parts_sum
  by_cases hc2 : 2 ∈ π.parts
  · right
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hc2
    have htsum : t.sum = 0 := by
      have := congrArg Multiset.sum ht
      simp [hsum] at this
      omega
    have ht0 : t = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have xpos : 0 < x := π.parts_pos (ht ▸ Multiset.mem_cons_of_mem hx)
      have xle : x ≤ 0 := htsum ▸ Multiset.le_sum_of_mem hx
      omega
    ext1
    rw [ht, ht0]
    rfl
  · left
    ext1
    have hall1 : ∀ x ∈ π.parts, x = 1 := by
      intro x hx
      have xpos : 0 < x := π.parts_pos hx
      have xle : x ≤ 2 := hsum ▸ Multiset.le_sum_of_mem hx
      have xne2 : x ≠ 2 := fun h ↦ hc2 (h ▸ hx)
      omega
    have hrep : π.parts = Multiset.replicate π.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
    have hcard : π.parts.card = 2 := by
      have hsum' := congrArg Multiset.sum hrep
      simp [hsum] at hsum'
      exact hsum'.symm
    rw [hrep, hcard]
    rfl

/-- For `k = 4`, the Lagrange reversion formula `conjMu 4 μ` reduces to
`(-μ̄_2 μ̄_4 + 2 μ̄_3^2) / μ̄_2^5`. -/
theorem conjMu_four (μ : ℕ → ℂ) : conjMu 4 μ = conjMu4 μ := by
  rw [conjMu_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 ≤ 4) h),
    conjMu4_def, partition_two_univ]
  have hne : partitionTwoOnes ≠ partitionTwoTwo := by
    intro h
    have := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
    simp [partitionTwoOnes, partitionTwoTwo] at this
  rw [Finset.sum_pair hne]
  have hIcc : Finset.Icc 1 (4 - 2) = {1, 2} := by decide
  rw [hIcc]
  have hc11 : partitionTwoOnes.parts.count 1 = 2 := by decide
  have hc12 : partitionTwoOnes.parts.count 2 = 0 := by decide
  have hc21 : partitionTwoTwo.parts.count 1 = 0 := by decide
  have hc22 : partitionTwoTwo.parts.count 2 = 1 := by decide
  have hcard1 : partitionTwoOnes.parts.card = 2 := by decide
  have hcard2 : partitionTwoTwo.parts.card = 1 := by decide
  simp only [hcard1, hcard2, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, hc11, hc12, hc21, hc22, Nat.reduceSubDiff,
    Nat.reduceSub, Nat.factorial_two, Nat.factorial_zero, Nat.reduceMul, Nat.cast_ofNat,
    pow_zero, pow_one, mul_one, one_mul]
  have h4fact : ((4 : ℕ).factorial : ℂ) = 24 := by norm_num
  have h3fact : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num
  rw [h4fact, h3fact]
  ring

/-! ### Conjugate zero-fiber ideals in low orders -/

private theorem genericZeroFiberIdeal_two_le_conjIdeal {a : ℂ} (ha : a ≠ 0) :
    genericZeroFiberIdeal ℂ 2 ![0, (star a)⁻¹] ≤
      conjIdeal (genericZeroFiberIdeal ℂ 2 ![0, a]) := by
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  rw [conjIdeal_genericZeroFiberIdeal, genericZeroFiberIdeal_def]
  simp only [Fin.sum_univ_two, Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one,
    Nat.zero_lt_one, pow_one, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
  set J := Ideal.span {planeY ℂ ^ 2, -planeX ℂ + MvPolynomial.C (star a) * planeY ℂ}
  have hy2 : planeY ℂ ^ 2 ∈ J := Ideal.subset_span (by simp)
  have hg1 : -planeX ℂ + MvPolynomial.C (star a) * planeY ℂ ∈ J := Ideal.subset_span (by simp)
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · have hx2_eq : planeX ℂ ^ 2 =
        MvPolynomial.C (star a) ^ 2 * planeY ℂ ^ 2 -
          (2 * MvPolynomial.C (star a) * planeY ℂ -
            (-planeX ℂ + MvPolynomial.C (star a) * planeY ℂ)) *
            (-planeX ℂ + MvPolynomial.C (star a) * planeY ℂ) := by ring
    rw [hx2_eq]
    exact J.sub_mem (J.mul_mem_left _ hy2) (J.mul_mem_left _ hg1)
  · have hrel : -planeY ℂ + MvPolynomial.C (star a)⁻¹ * planeX ℂ =
        -MvPolynomial.C (star a)⁻¹ * (-planeX ℂ + MvPolynomial.C (star a) * planeY ℂ) := by
      have hinv : MvPolynomial.C (star a)⁻¹ * MvPolynomial.C (star a) = (1 : PlanePoly ℂ) := by
        rw [← map_mul, inv_mul_cancel₀ hsa, map_one]
      calc
        -planeY ℂ + MvPolynomial.C (star a)⁻¹ * planeX ℂ =
            -(MvPolynomial.C (star a)⁻¹ * MvPolynomial.C (star a)) * planeY ℂ +
              MvPolynomial.C (star a)⁻¹ * planeX ℂ := by
          rw [hinv]
          ring
        _ = -MvPolynomial.C (star a)⁻¹ * (-planeX ℂ + MvPolynomial.C (star a) * planeY ℂ) := by
          ring
    rw [hrel]
    exact J.mul_mem_left _ hg1

private theorem genericZeroFiberIdeal_two_eq (ν : HigherBeltramiDiff 2) :
    genericZeroFiberIdeal ℂ 2 ν = genericZeroFiberIdeal ℂ 2 ![0, ν 1] := by
  have hsum (w : HigherBeltramiDiff 2) :
      (∑ i : Fin 2, if 0 < i.1 then MvPolynomial.C (w i) * planeX ℂ ^ i.1 else 0) =
        MvPolynomial.C (w 1) * planeX ℂ := by
    simp [Fin.sum_univ_two]
  rw [genericZeroFiberIdeal_def, genericZeroFiberIdeal_def, hsum ν, hsum ![0, ν 1]]
  rfl

/-- Conjugate ideal identity in order `n = 2`: when `μ 1 ≠ 0`,
`conjIdeal ⟨p^2, -p̄ + μ_1 p⟩ = ⟨p^2, -p̄ + (μ̄_1)⁻¹ p⟩`. -/
theorem conjIdeal_genericZeroFiberIdeal_two {μ : HigherBeltramiDiff 2} (hμ : μ 1 ≠ 0) :
    conjIdeal (genericZeroFiberIdeal ℂ 2 μ) =
      genericZeroFiberIdeal ℂ 2 ![0, (star (μ 1))⁻¹] := by
  rw [genericZeroFiberIdeal_two_eq μ]
  set ν : HigherBeltramiDiff 2 := ![0, (star (μ 1))⁻¹]
  have h1 : genericZeroFiberIdeal ℂ 2 ν ≤ conjIdeal (genericZeroFiberIdeal ℂ 2 ![0, μ 1]) :=
    genericZeroFiberIdeal_two_le_conjIdeal hμ
  have hν1 : ν 1 ≠ 0 := inv_ne_zero (star_ne_zero.mpr hμ)
  have h2_raw := genericZeroFiberIdeal_two_le_conjIdeal (a := ν 1) hν1
  have hν_back : (![0, (star (ν 1))⁻¹] : HigherBeltramiDiff 2) = ![0, μ 1] := by
    ext i; fin_cases i <;> simp [ν]
  rw [hν_back] at h2_raw
  apply le_antisymm _ h1
  intro P hP
  rw [mem_conjIdeal_iff] at hP
  have hP' : cotangentConj P ∈ conjIdeal (genericZeroFiberIdeal ℂ 2 ν) := h2_raw hP
  rw [mem_conjIdeal_iff, cotangentConj_cotangentConj] at hP'
  exact hP'

private theorem genericZeroFiberIdeal_three_le_conjIdeal {a b : ℂ} (ha : a ≠ 0) :
    genericZeroFiberIdeal ℂ 3 ![0, (star a)⁻¹, -star b / (star a) ^ 3] ≤
      conjIdeal (genericZeroFiberIdeal ℂ 3 ![0, a, b]) := by
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  set c1 : ℂ := (star a)⁻¹
  set c2 : ℂ := -star b / (star a) ^ 3
  have hgenL :
      genericZeroFiberIdeal ℂ 3 ![0, c1, c2] =
        Ideal.span
          {planeX ℂ ^ 3,
            -planeY ℂ + (MvPolynomial.C c1 * planeX ℂ + MvPolynomial.C c2 * planeX ℂ ^ 2)} := by
    rw [genericZeroFiberIdeal_def]
    simp [Fin.sum_univ_three]
  have hconjR :
      conjIdeal (genericZeroFiberIdeal ℂ 3 ![0, a, b]) =
        Ideal.span
          {planeY ℂ ^ 3,
            -planeX ℂ + (MvPolynomial.C (star a) * planeY ℂ +
              MvPolynomial.C (star b) * planeY ℂ ^ 2)} := by
    rw [conjIdeal_genericZeroFiberIdeal]
    simp [Fin.sum_univ_three]
  rw [hgenL, hconjR]
  set P := MvPolynomial.C (star a) * planeY ℂ + MvPolynomial.C (star b) * planeY ℂ ^ 2
  set J := Ideal.span {planeY ℂ ^ 3, -planeX ℂ + P}
  have hy3 : planeY ℂ ^ 3 ∈ J := Ideal.subset_span (by simp)
  have hg' : -planeX ℂ + P ∈ J := Ideal.subset_span (by simp)
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · have hP3 : P ^ 3 ∈ J := by
      have hfac : P ^ 3 = planeY ℂ ^ 3 *
          (MvPolynomial.C (star a) + MvPolynomial.C (star b) * planeY ℂ) ^ 3 := by
        dsimp [P]; ring
      rw [hfac]
      exact J.mul_mem_right _ hy3
    have hx3 : planeX ℂ ^ 3 =
        P ^ 3 - (3 * P ^ 2 - 3 * P * (-planeX ℂ + P) + (-planeX ℂ + P) ^ 2) * (-planeX ℂ + P) := by
      ring
    rw [hx3]
    exact J.sub_mem hP3 (J.mul_mem_left _ hg')
  · have hc1a : c1 * star a = 1 := inv_mul_cancel₀ hsa
    have hc2a : c1 * star b + c2 * star a ^ 2 = 0 := by
      dsimp [c1, c2]
      field_simp [hsa]
      ring
    have hrem :
        -planeY ℂ + (MvPolynomial.C c1 * planeX ℂ + MvPolynomial.C c2 * planeX ℂ ^ 2) =
          planeY ℂ ^ 3 *
            (MvPolynomial.C (2 * c2 * star a * star b) +
              MvPolynomial.C (c2 * star b ^ 2) * planeY ℂ) +
          (-MvPolynomial.C c1 - 2 * MvPolynomial.C c2 * P + MvPolynomial.C c2 * (-planeX ℂ + P)) *
            (-planeX ℂ + P) := by
      have h1 : MvPolynomial.C (c1 * star a) = (1 : PlanePoly ℂ) := by rw [hc1a, map_one]
      have h2 : MvPolynomial.C (c1 * star b + c2 * star a ^ 2) = (0 : PlanePoly ℂ) := by
        rw [hc2a, map_zero]
      have hexp :
          (-planeY ℂ + (MvPolynomial.C c1 * planeX ℂ + MvPolynomial.C c2 * planeX ℂ ^ 2)) -
          (planeY ℂ ^ 3 *
            (MvPolynomial.C (2 * c2 * star a * star b) +
              MvPolynomial.C (c2 * star b ^ 2) * planeY ℂ) +
          (-MvPolynomial.C c1 - 2 * MvPolynomial.C c2 * P + MvPolynomial.C c2 * (-planeX ℂ + P)) *
            (-planeX ℂ + P)) =
          (MvPolynomial.C (c1 * star a) - 1) * planeY ℂ +
            MvPolynomial.C (c1 * star b + c2 * star a ^ 2) * planeY ℂ ^ 2 := by
        dsimp [P]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [h1, h2] at hexp
      exact sub_eq_zero.mp (by simpa using hexp)
    rw [hrem]
    exact J.add_mem (J.mul_mem_right _ hy3) (J.mul_mem_left _ hg')

private theorem genericZeroFiberIdeal_three_eq (ν : HigherBeltramiDiff 3) :
    genericZeroFiberIdeal ℂ 3 ν = genericZeroFiberIdeal ℂ 3 ![0, ν 1, ν 2] := by
  have hsum (w : HigherBeltramiDiff 3) :
      (∑ i : Fin 3, if 0 < i.1 then MvPolynomial.C (w i) * planeX ℂ ^ i.1 else 0) =
        MvPolynomial.C (w 1) * planeX ℂ + MvPolynomial.C (w 2) * planeX ℂ ^ 2 := by
    simp [Fin.sum_univ_three]
  rw [genericZeroFiberIdeal_def, genericZeroFiberIdeal_def, hsum ν, hsum ![0, ν 1, ν 2]]
  rfl

/-- Conjugate ideal identity in order `n = 3`: when `μ 1 ≠ 0`,
`conjIdeal ⟨p^3, -p̄ + μ_1 p + μ_2 p^2⟩ = ⟨p^3, -p̄ + (μ̄_1)⁻¹ p - (μ̄_2 / μ̄_1^3) p^2⟩`. -/
theorem conjIdeal_genericZeroFiberIdeal_three {μ : HigherBeltramiDiff 3} (hμ : μ 1 ≠ 0) :
    conjIdeal (genericZeroFiberIdeal ℂ 3 μ) =
      genericZeroFiberIdeal ℂ 3 ![0, (star (μ 1))⁻¹, -star (μ 2) / (star (μ 1)) ^ 3] := by
  rw [genericZeroFiberIdeal_three_eq μ]
  set ν : HigherBeltramiDiff 3 := ![0, (star (μ 1))⁻¹, -star (μ 2) / (star (μ 1)) ^ 3]
  have h1 : genericZeroFiberIdeal ℂ 3 ν ≤ conjIdeal (genericZeroFiberIdeal ℂ 3 ![0, μ 1, μ 2]) :=
    genericZeroFiberIdeal_three_le_conjIdeal hμ
  have hν1 : ν 1 ≠ 0 := inv_ne_zero (star_ne_zero.mpr hμ)
  have h2_raw := genericZeroFiberIdeal_three_le_conjIdeal (a := ν 1) (b := ν 2) hν1
  have hstar_ν1 : (star (ν 1))⁻¹ = μ 1 := by
    simp only [ν, Matrix.cons_val_one, Matrix.cons_val_zero, star_inv₀, star_star, inv_inv]
  have hstar_ν2 : -star (ν 2) / (star (ν 1)) ^ 3 = μ 2 := by
    have hν2_val : ν 2 = -star (μ 2) / (star (μ 1)) ^ 3 := rfl
    have hν1_val : ν 1 = (star (μ 1))⁻¹ := rfl
    rw [hν2_val, hν1_val, star_div₀, star_neg, star_pow, star_star, star_inv₀, star_star]
    field_simp [hμ]
  have hν_back : (![0, (star (ν 1))⁻¹, -star (ν 2) / (star (ν 1)) ^ 3] : HigherBeltramiDiff 3) =
      ![0, μ 1, μ 2] := by
    ext i
    fin_cases i
    · rfl
    · exact hstar_ν1
    · exact hstar_ν2
  rw [hν_back] at h2_raw
  apply le_antisymm _ h1
  intro P hP
  rw [mem_conjIdeal_iff] at hP
  have hP' : cotangentConj P ∈ conjIdeal (genericZeroFiberIdeal ℂ 3 ν) := h2_raw hP
  rw [mem_conjIdeal_iff, cotangentConj_cotangentConj] at hP'
  exact hP'

/-! ### Conjugated deformed differentials -/

/-- Conjugated deformed differential `{}_k t` in terms of `(t_k, …, t_n)` and
`(μ_2, …, μ_{n+1})`:
`{}_k t = ∑_{l=k}^n t̄_l ∑_{π ⊢ l, |π| = k}
  l * ((k - 1)! / ∏_{j=1}^l π_j!) ∏_{j=1}^l μ̄_{j+1}^{π_j}`. -/
@[expose] noncomputable def conjT (k n : ℕ) (t μ : ℕ → ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc k n,
    star (t l) *
      ∑ π : Nat.Partition l with π.parts.card = k,
        (l : ℂ) * (((k - 1).factorial : ℂ) /
          (∏ j ∈ Finset.Icc 1 l, ((π.parts.count j).factorial : ℂ))) *
          ∏ j ∈ Finset.Icc 1 l, (star (μ (j + 1))) ^ (π.parts.count j)

/-- Unfolding equation for `conjT`. -/
theorem conjT_def (k n : ℕ) (t μ : ℕ → ℂ) :
    conjT k n t μ =
      ∑ l ∈ Finset.Icc k n,
        star (t l) *
          ∑ π : Nat.Partition l with π.parts.card = k,
            (l : ℂ) * (((k - 1).factorial : ℂ) /
              (∏ j ∈ Finset.Icc 1 l, ((π.parts.count j).factorial : ℂ))) *
              ∏ j ∈ Finset.Icc 1 l, (star (μ (j + 1))) ^ (π.parts.count j) :=
  rfl

/-- Evaluation of `conjT`. -/
@[simp]
theorem conjT_apply (k n : ℕ) (t μ : ℕ → ℂ) :
    conjT k n t μ =
      ∑ l ∈ Finset.Icc k n,
        star (t l) *
          ∑ π : Nat.Partition l with π.parts.card = k,
            (l : ℂ) * (((k - 1).factorial : ℂ) /
              (∏ j ∈ Finset.Icc 1 l, ((π.parts.count j).factorial : ℂ))) *
              ∏ j ∈ Finset.Icc 1 l, (star (μ (j + 1))) ^ (π.parts.count j) :=
  rfl

private theorem partition_parts_eq_replicate_one_of_card_eq {n : ℕ} (π : Nat.Partition n)
    (hcard : π.parts.card = n) : π.parts = Multiset.replicate n 1 := by
  refine Multiset.eq_replicate.mpr ⟨hcard, fun x hx ↦ ?_⟩
  by_contra hne1
  have hx2 : 2 ≤ x := by
    have xpos : 0 < x := π.parts_pos hx
    omega
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  have h1le : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ π.parts_pos (ht ▸ Multiset.mem_cons_of_mem hy)
  have htcard_le : t.card ≤ t.sum := by
    simpa using Multiset.card_nsmul_le_sum h1le
  have hsum := π.parts_sum
  rw [ht, Multiset.sum_cons] at hsum
  rw [ht, Multiset.card_cons] at hcard
  omega

/-- Highest conjugated deformed differential `{}_n t = μ̄_2^n t̄_n` for `1 ≤ n`. -/
theorem conjT_self {n : ℕ} (hn : 1 ≤ n) (t μ : ℕ → ℂ) :
    conjT n n t μ = (star (μ 2)) ^ n * star (t n) := by
  rw [conjT_def, Finset.Icc_self, Finset.sum_singleton]
  let pOnes : Nat.Partition n :=
    ⟨Multiset.replicate n 1,
     fun hy ↦ by rw [Multiset.mem_replicate] at hy; omega,
     by simp⟩
  have hfilter :
      (Finset.univ.filter fun π : Nat.Partition n ↦ π.parts.card = n) = {pOnes} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      ext1
      exact partition_parts_eq_replicate_one_of_card_eq π hc
    · rintro rfl
      simp [pOnes]
  rw [hfilter, Finset.sum_singleton]
  have hprod_fact :
      (∏ j ∈ Finset.Icc 1 n, ((pOnes.parts.count j).factorial : ℂ)) = (n.factorial : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.left_mem_Icc.mpr hn)]
    have hc1 : pOnes.parts.count 1 = n := by simp [pOnes]
    have hrest : ∏ j ∈ (Finset.Icc 1 n).erase 1, ((pOnes.parts.count j).factorial : ℂ) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      have hcj : pOnes.parts.count j = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_replicate] at hmem
        exact hj1 hmem.2
      simp [hcj]
    rw [hc1, hrest, mul_one]
  have hprod_mu :
      (∏ j ∈ Finset.Icc 1 n, (star (μ (j + 1))) ^ (pOnes.parts.count j)) = (star (μ 2)) ^ n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.left_mem_Icc.mpr hn)]
    have hc1 : pOnes.parts.count 1 = n := by simp [pOnes]
    have hrest : ∏ j ∈ (Finset.Icc 1 n).erase 1,
        (star (μ (j + 1))) ^ (pOnes.parts.count j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      have hcj : pOnes.parts.count j = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_replicate] at hmem
        exact hj1 hmem.2
      simp [hcj]
    rw [hc1, hrest, mul_one]
  rw [hprod_fact, hprod_mu]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn_ne : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfact_eq : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.factorial_succ, Nat.cast_mul]
    rfl
  rw [hfact_eq]
  field_simp [hn_ne, hfn_ne]

/-- For `n = 2`, `{}_2 t = μ̄_2^2 t̄_2`. -/
theorem conjT_two_two (t μ : ℕ → ℂ) :
    conjT 2 2 t μ = (star (μ 2)) ^ 2 * star (t 2) :=
  conjT_self (by decide) t μ

private def partitionThreeOneTwo : Nat.Partition 3 := ⟨{1, 2}, by decide, by decide⟩

private theorem partition_three_card_two :
    (Finset.univ.filter fun π : Nat.Partition 3 ↦ π.parts.card = 2) = {partitionThreeOneTwo} := by
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hcard
    have hsum : π.parts.sum = 3 := π.parts_sum
    have hne3 : 3 ∉ π.parts := by
      intro h3
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h3
      have htsum : t.sum = 0 := by
        have := congrArg Multiset.sum ht
        simp [hsum] at this
        omega
      have ht0 : t = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        have xpos : 0 < x := π.parts_pos (ht ▸ Multiset.mem_cons_of_mem hx)
        have xle : x ≤ 0 := htsum ▸ Multiset.le_sum_of_mem hx
        omega
      have hc1 : π.parts.card = 1 := by simp [ht, ht0]
      omega
    have hmem2 : 2 ∈ π.parts := by
      by_contra h2
      have hall1 : ∀ x ∈ π.parts, x = 1 := by
        intro x hx
        have xpos : 0 < x := π.parts_pos hx
        have xle : x ≤ 3 := hsum ▸ Multiset.le_sum_of_mem hx
        have xne2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
        have xne3 : x ≠ 3 := fun h ↦ hne3 (h ▸ hx)
        omega
      have hrep : π.parts = Multiset.replicate π.parts.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
      have hsum' := congrArg Multiset.sum hrep
      simp [hsum, hcard] at hsum'
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem2
    have htcard : t.card = 1 := by
      have := congrArg Multiset.card ht
      simp [hcard] at this
      omega
    have htsum : t.sum = 1 := by
      have := congrArg Multiset.sum ht
      simp [hsum] at this
      omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp htcard
    have ha1 : a = 1 := by simpa [ha] using htsum
    ext1
    rw [ht, ha, ha1]
    exact Multiset.cons_swap 2 1 0
  · rintro rfl
    decide

/-- For `n = 3`, `{}_2 t = μ̄_2^2 t̄_2 + 3 μ̄_2 μ̄_3 t̄_3`. -/
theorem conjT_two_three (t μ : ℕ → ℂ) :
    conjT 2 3 t μ =
      (star (μ 2)) ^ 2 * star (t 2) + 3 * star (μ 2) * star (μ 3) * star (t 3) := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [conjT_def, hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  have h2 :
      star (t 2) *
        ∑ π : Nat.Partition 2 with π.parts.card = 2,
          ((2 : ℕ) : ℂ) * (((2 - 1).factorial : ℂ) /
            (∏ j ∈ Finset.Icc 1 2, ((π.parts.count j).factorial : ℂ))) *
            ∏ j ∈ Finset.Icc 1 2, (star (μ (j + 1))) ^ (π.parts.count j) =
        (star (μ 2)) ^ 2 * star (t 2) := by
    have := conjT_two_two t μ
    rwa [conjT_def, Finset.Icc_self, Finset.sum_singleton] at this
  rw [h2, partition_three_card_two, Finset.sum_singleton]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc3]
  have hc1 : partitionThreeOneTwo.parts.count 1 = 1 := by decide
  have hc2 : partitionThreeOneTwo.parts.count 2 = 1 := by decide
  have hc3 : partitionThreeOneTwo.parts.count 3 = 0 := by decide
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3,
    Nat.reduceSub, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    pow_one, pow_zero, Nat.cast_ofNat]
  ring

/-! ### Non-vacuity witness -/

/-- Concrete rational evaluation of `conjMu 2`, `conjMu 3`, and `conjMu 4` on the sequence
`μ k = k`. -/
theorem conjMu_witness_three :
    conjMu 2 (fun k : ℕ ↦ (k : ℂ)) = (2 : ℂ)⁻¹ ∧
      conjMu 3 (fun k : ℕ ↦ (k : ℂ)) = -(3 : ℂ) / 8 ∧
      conjMu 4 (fun k : ℕ ↦ (k : ℂ)) = (10 : ℂ) / 32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [conjMu_two, conjMu2_apply]
    norm_num
  · rw [conjMu_three, conjMu3_apply]
    norm_num
  · rw [conjMu_four, conjMu4_apply]
    norm_num

end Complex
