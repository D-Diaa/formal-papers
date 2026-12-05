module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.RangeKer

/-!
# Polynomial `𝔰𝔩₂`-Triples and Transvectants

This module develops the standard polynomial `𝔰𝔩₂`-representation on
`MvPolynomial (Fin (m + 1)) R` and the algebraic theory of transvectants for derivations
satisfying the `𝔰𝔩₂`-relations:

1. **Algebraic transvectants (`Derivation.transvectant`)**: given a derivation `N` on an
   `R`-algebra `A`, the `k`-th transvectant of weight-`(ωf, ωg)` elements `f, g ∈ A` is defined by
   the binomial formula
   `∑ j ∈ Finset.range (k + 1), (-1) ^ (k - j) • ... • (N^[k - j] f * N^[j] g)`.
   When `(H, M, N)` satisfy the `𝔰𝔩₂`-bracket relations `[M, N] = H`, `[H, M] = 2 • M`,
   `[H, N] = -(2 • N)`, and `f, g` are primitive vectors of weights `ωf, ωg ≥ k`, the `k`-th
   transvectant lies in `ker M` and has `H`-weight `ωf + ωg - 2 * k`. Odd self-transvectants
   vanish identically over any commutative ring.
2. **Standard polynomial `𝔰𝔩₂`-triple (`MvPolynomial.sl2PolyN`, `sl2PolyH`, `sl2PolyM`)**:
   explicit derivations on `MvPolynomial (Fin (m + 1)) R` satisfying the `𝔰𝔩₂`-bracket relations
   over every commutative ring `R`, forming an `IsSl2Triple` whenever `(m : R) ≠ 0`, preserving
   every homogeneous component `homogeneousSubmodule (Fin (m + 1)) R d`, and yielding the global
   direct-sum decomposition `range (sl2PolyN m K) ⊕ ker (sl2PolyM m K)` over every field `K` of
   characteristic zero.
3. **Quadratic kernel basis (`MvPolynomial.sl2QuadTransvectant`)**: the even self-transvectants
   `sl2QuadTransvectant m K (2 * l)` (`0 ≤ 2 * l ≤ m`) form an explicit basis of the quadratic
   kernel `(homogeneousSubmodule (Fin (m + 1)) K 2) ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap`.
4. **Nontriviality witnesses**: concrete evaluations for `m = 1, 2, 3`, non-kernel witness `X 1`,
   and vanishing odd transvectant witness `sl2QuadTransvectant 2 ℚ 1 = 0`.

## Main declarations

* `Derivation.transvectant`, `Derivation.transvectant_def`, `Derivation.transvectant_zero`,
  `Derivation.transvectant_self_two_mul_add_one`, `Derivation.apply_transvectant_eq_zero_of_sl2`,
  `Derivation.apply_h_transvectant_of_sl2`.
* `MvPolynomial.sl2PolyN`, `MvPolynomial.sl2PolyH`, `MvPolynomial.sl2PolyM`,
  `MvPolynomial.sl2PolyN_X`, `MvPolynomial.sl2PolyH_X`, `MvPolynomial.sl2PolyM_X`,
  `MvPolynomial.lie_sl2PolyM_sl2PolyN`, `MvPolynomial.lie_sl2PolyH_sl2PolyM`,
  `MvPolynomial.lie_sl2PolyH_sl2PolyN`, `MvPolynomial.isSl2Triple_sl2Poly`,
  `MvPolynomial.sl2PolyN_mem_homogeneousSubmodule`,
  `MvPolynomial.sl2PolyH_mem_homogeneousSubmodule`,
  `MvPolynomial.sl2PolyM_mem_homogeneousSubmodule`,
  `MvPolynomial.isCompl_range_sl2PolyN_ker_sl2PolyM_homogeneous`,
  `MvPolynomial.isCompl_range_sl2PolyN_ker_sl2PolyM`.
* `MvPolynomial.sl2QuadTransvectant`, `MvPolynomial.sl2QuadTransvectant_mem_homogeneousSubmodule`,
  `MvPolynomial.sl2PolyM_sl2QuadTransvectant`, `MvPolynomial.sl2PolyH_sl2QuadTransvectant`,
  `MvPolynomial.linearIndependent_sl2QuadTransvectant`,
  `MvPolynomial.span_sl2QuadTransvectant_eq`, `MvPolynomial.sl2QuadKernelBasis`.
* `MvPolynomial.sl2QuadTransvectant_one_zero`, `MvPolynomial.sl2QuadTransvectant_two_zero`,
  `MvPolynomial.sl2QuadTransvectant_two_two`, `MvPolynomial.sl2QuadTransvectant_three_two`,
  `MvPolynomial.X_one_notMem_ker_sl2PolyM`, `MvPolynomial.sl2QuadTransvectant_two_one`.
-/

@[expose] public section

namespace Derivation

section Transvectant

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The algebraic `k`-th transvectant of elements `f, g ∈ A` with weights `ωf, ωg : ℕ` with
respect to an `R`-derivation `N : Derivation R A A`. -/
def transvectant (N : Derivation R A A) (ωf ωg : ℕ) (f g : A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : R) ^ (k - j)) •
      (((ωf - (k - j)).choose j * (ωg - j).choose (k - j) : ℕ) : R) •
      (N^[k - j] f * N^[j] g)

theorem transvectant_def (N : Derivation R A A) (ωf ωg : ℕ) (f g : A) (k : ℕ) :
    transvectant N ωf ωg f g k =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - j)) •
          (((ωf - (k - j)).choose j * (ωg - j).choose (k - j) : ℕ) : R) •
          (N^[k - j] f * N^[j] g) :=
  rfl

@[simp]
theorem transvectant_zero (N : Derivation R A A) (ωf ωg : ℕ) (f g : A) :
    transvectant N ωf ωg f g 0 = f * g := by
  simp [transvectant]

theorem transvectant_one (N : Derivation R A A) (ωf ωg : ℕ) (f g : A) :
    transvectant N ωf ωg f g 1 =
      (ωf : R) • (f * N g) - (ωg : R) • (N f * g) := by
  rw [transvectant_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg, add_comm, neg_smul]

private lemma iterate_map_add (N : Derivation R A A) (n : ℕ) (x y : A) :
    N^[n] (x + y) = N^[n] x + N^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_map_smul (N : Derivation R A A) (n : ℕ) (r : R) (x : A) :
    N^[n] (r • x) = r • N^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Derivation.map_smul]

@[simp]
theorem transvectant_zero_left (N : Derivation R A A) (ωf ωg : ℕ) (g : A) (k : ℕ) :
    transvectant N ωf ωg 0 g k = 0 := by
  simp [transvectant_def]

@[simp]
theorem transvectant_zero_right (N : Derivation R A A) (ωf ωg : ℕ) (f : A) (k : ℕ) :
    transvectant N ωf ωg f 0 k = 0 := by
  simp [transvectant_def]

theorem transvectant_add_left (N : Derivation R A A) (ωf ωg : ℕ) (f₁ f₂ g : A) (k : ℕ) :
    transvectant N ωf ωg (f₁ + f₂) g k =
      transvectant N ωf ωg f₁ g k + transvectant N ωf ωg f₂ g k := by
  simp only [transvectant_def, iterate_map_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem transvectant_add_right (N : Derivation R A A) (ωf ωg : ℕ) (f g₁ g₂ : A) (k : ℕ) :
    transvectant N ωf ωg f (g₁ + g₂) k =
      transvectant N ωf ωg f g₁ k + transvectant N ωf ωg f g₂ k := by
  simp only [transvectant_def, iterate_map_add, mul_add, smul_add, Finset.sum_add_distrib]

theorem transvectant_smul_left (N : Derivation R A A) (ωf ωg : ℕ) (r : R) (f g : A) (k : ℕ) :
    transvectant N ωf ωg (r • f) g k = r • transvectant N ωf ωg f g k := by
  simp only [transvectant_def, iterate_map_smul, smul_mul_assoc, smul_comm _ r, Finset.smul_sum]

theorem transvectant_smul_right (N : Derivation R A A) (ωf ωg : ℕ) (r : R) (f g : A) (k : ℕ) :
    transvectant N ωf ωg f (r • g) k = r • transvectant N ωf ωg f g k := by
  simp only [transvectant_def, iterate_map_smul, mul_smul_comm, smul_comm _ r, Finset.smul_sum]

/-- Every odd self-transvectant vanishes over an arbitrary commutative ring. -/
theorem transvectant_self_two_mul_add_one (N : Derivation R A A) (ω : ℕ) (f : A) (l : ℕ) :
    transvectant N ω ω f f (2 * l + 1) = 0 := by
  rw [transvectant_def]
  let term : ℕ → A := fun j ↦
    ((-1 : R) ^ (2 * l + 1 - j)) •
      (((ω - (2 * l + 1 - j)).choose j * (ω - j).choose (2 * l + 1 - j) : ℕ) : R) •
      (N^[2 * l + 1 - j] f * N^[j] f)
  change ∑ j ∈ Finset.range (2 * l + 2), term j = 0
  rw [← Finset.sum_range_add_sum_Ico term (by omega : l + 1 ≤ 2 * l + 2)]
  have hbij : ∑ j ∈ Finset.Ico (l + 1) (2 * l + 2), term j =
      ∑ j ∈ Finset.range (l + 1), term (2 * l + 1 - j) := by
    refine Finset.sum_bij (fun j _ ↦ 2 * l + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨2 * l + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hneg : (-1 : R) ^ (2 * l + 1 - j) = -((-1 : R) ^ j) := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul, show 2 * l + 1 - 2 * k = 2 * (l - k) + 1 by omega, pow_add,
        pow_mul]; norm_num
    · rw [pow_add, pow_mul, show 2 * l + 1 - (2 * k + 1) = 2 * (l - k) by omega, pow_mul]
      norm_num
  dsimp [term]
  rw [show 2 * l + 1 - (2 * l + 1 - j) = j by omega, hneg, neg_smul, mul_comm (N^[j] f),
    mul_comm ((ω - j).choose (2 * l + 1 - j)), neg_add_cancel]

section Sl2Kernel

private lemma iterate_h_apply_of_eigen {H N : Derivation R A A} (hHN : ⁅H, N⁆ = -(2 • N))
    {f : A} {ω : ℕ} (hfH : H f = ω • f) (i : ℕ) :
    H (N^[i] f) = ((ω : R) - 2 * (i : R)) • (N^[i] f) := by
  induction i with
  | zero => simpa [← Nat.cast_smul_eq_nsmul R] using hfH
  | succ i ih =>
    have hcomm : H (N (N^[i] f)) = ⁅H, N⁆ (N^[i] f) + N (H (N^[i] f)) := by
      rw [commutator_apply, sub_add_cancel]
    rw [Function.iterate_succ_apply', hcomm, hHN, ih]
    simp only [neg_apply, two_nsmul, add_apply, Derivation.map_smul]
    rw [← two_smul R (N (N^[i] f)), ← neg_smul (2 : R), ← add_smul]
    congr 1; push_cast; ring

private lemma iterate_m_apply_of_primitive {H M N : Derivation R A A}
    (hMN : ⁅M, N⁆ = H) (hHN : ⁅H, N⁆ = -(2 • N))
    {f : A} {ω : ℕ} (hfM : M f = 0) (hfH : H f = ω • f) (i : ℕ) :
    M (N^[i + 1] f) = (((i : R) + 1) * ((ω : R) - (i : R))) • (N^[i] f) := by
  induction i with
  | zero =>
    have hcomm : M (N f) = ⁅M, N⁆ f + N (M f) := by
      rw [commutator_apply, sub_add_cancel]
    simp only [Function.iterate_one, Function.iterate_zero_apply, Nat.cast_zero, zero_add,
      sub_zero, one_mul]
    rw [hcomm, hMN, hfM, map_zero, add_zero, hfH, ← Nat.cast_smul_eq_nsmul R]
  | succ i ih =>
    have hcomm : M (N (N^[i + 1] f)) = ⁅M, N⁆ (N^[i + 1] f) + N (M (N^[i + 1] f)) := by
      rw [commutator_apply, sub_add_cancel]
    rw [Function.iterate_succ_apply' N (i + 1), hcomm, hMN,
      iterate_h_apply_of_eigen hHN hfH (i + 1), ih, Derivation.map_smul,
      ← Function.iterate_succ_apply' N i, ← add_smul]
    congr 1; push_cast; ring

/-- The Cartan element `H` acts on the `k`-th transvectant of weight-`(ωf, ωg)` elements by
the scalar `ωf + ωg - 2 * k`, provided `k ≤ ωf` and `k ≤ ωg`. -/
theorem apply_h_transvectant_of_sl2 {H N : Derivation R A A} (hHN : ⁅H, N⁆ = -(2 • N))
    {ωf ωg k : ℕ} (hkf : k ≤ ωf) (hkg : k ≤ ωg) {f g : A}
    (hfH : H f = ωf • f) (hgH : H g = ωg • g) :
    H (transvectant N ωf ωg f g k) = (ωf + ωg - 2 * k) • transvectant N ωf ωg f g k := by
  rw [transvectant_def, map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      H (((-1 : R) ^ (k - j)) •
        (((ωf - (k - j)).choose j * (ωg - j).choose (k - j) : ℕ) : R) •
        (N^[k - j] f * N^[j] g)) =
      (ωf + ωg - 2 * k) •
        (((-1 : R) ^ (k - j)) •
          (((ωf - (k - j)).choose j * (ωg - j).choose (k - j) : ℕ) : R) •
          (N^[k - j] f * N^[j] g)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Derivation.map_smul, Derivation.map_smul, Derivation.leibniz,
      iterate_h_apply_of_eigen hHN hfH (k - j), iterate_h_apply_of_eigen hHN hgH j,
      smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm (N^[j] g) (N^[k - j] f),
      ← add_smul, smul_smul, smul_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul]
    congr 1
    have hcast : ((ωf + ωg - 2 * k : ℕ) : R) = (ωf : R) + (ωg : R) - 2 * (k : R) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ ωf + ωg), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, Nat.cast_sub (Nat.lt_succ_iff.mp hj)]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]

/-- **General transvectant kernel theorem**: if derivations `(H, M, N)` satisfy the `𝔰𝔩₂`-bracket
relations `[M, N] = H`, `[H, N] = -(2 • N)`, and `f, g` are annihilated by `M` with `H`-weights
`ωf, ωg ≥ k`, then `transvectant N ωf ωg f g k` is annihilated by `M`. -/
theorem apply_transvectant_eq_zero_of_sl2 {H M N : Derivation R A A}
    (hMN : ⁅M, N⁆ = H) (hHN : ⁅H, N⁆ = -(2 • N))
    {ωf ωg k : ℕ} (hkf : k ≤ ωf) (hkg : k ≤ ωg) {f g : A}
    (hfM : M f = 0) (hgM : M g = 0) (hfH : H f = ωf • f) (hgH : H g = ωg • g) :
    M (transvectant N ωf ωg f g k) = 0 := by
  rw [transvectant_def, map_sum]
  let c : ℕ → R := fun j ↦
    (-1 : R) ^ (k - j) * (((ωf - (k - j)).choose j * (ωg - j).choose (k - j) : ℕ) : R)
  have hrewrite : ∀ j ∈ Finset.range (k + 1),
      M (((-1 : R) ^ (k - j)) •
        (((ωf - (k - j)).choose j * (ωg - j).choose (k - j) : ℕ) : R) •
        (N^[k - j] f * N^[j] g)) =
      c j • (M (N^[k - j] f) * N^[j] g) + c j • (N^[k - j] f * M (N^[j] g)) := fun j _ ↦ by
    simp only [Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_add, smul_smul,
      mul_comm (N^[j] g) (M (N^[k - j] f)), add_comm, c]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib]
  have hsum1 : ∑ j ∈ Finset.range (k + 1), c j • (M (N^[k - j] f) * N^[j] g) =
      ∑ j ∈ Finset.range k,
        ((-1 : R) ^ (k - j) *
          (((j + 1) * (ωf - (k - j) + 1).choose (j + 1) *
            (k - j) * (ωg - j).choose (k - j) : ℕ) : R)) •
          (N^[k - 1 - j] f * N^[j] g) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Function.iterate_zero_apply, hfM, zero_mul, smul_zero,
      add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hkj_pos : k - j = (k - 1 - j) + 1 := by omega
    rw [hkj_pos, iterate_m_apply_of_primitive hMN hHN hfM hfH (k - 1 - j), smul_mul_assoc,
      smul_smul]
    congr 1
    have hsub1 : ((k - 1 - j : ℕ) : R) + 1 = ((k - j : ℕ) : R) := by
      have h := congrArg (Nat.cast (R := R)) hkj_pos
      simpa [Nat.cast_add, Nat.cast_one] using h.symm
    have hsub2 : (ωf : R) - ((k - 1 - j : ℕ) : R) = ((ωf - (k - j) + 1 : ℕ) : R) := by
      have h := congrArg (Nat.cast (R := R)) (by omega : ωf = (k - 1 - j) + (ωf - (k - j) + 1))
      rw [Nat.cast_add] at h
      linear_combination h
    have hchooseR : (((ωf - (k - j) + 1) * (ωf - (k - j)).choose j : ℕ) : R) =
        (((j + 1) * (ωf - (k - j) + 1).choose (j + 1) : ℕ) : R) := by
      rw [Nat.add_one_mul_choose_eq (ωf - (k - j)) j, Nat.mul_comm]
    dsimp [c]
    rw [hsub1, hsub2, ← hkj_pos]
    push_cast at hchooseR ⊢
    linear_combination ((-1 : R) ^ (k - j) * ((k - j : ℕ) : R) * ((ωg - j).choose (k - j) : R)) *
      hchooseR
  have hsum2 : ∑ j ∈ Finset.range (k + 1), c j • (N^[k - j] f * M (N^[j] g)) =
      ∑ j ∈ Finset.range k,
        (-((-1 : R) ^ (k - j) *
          (((j + 1) * (ωf - (k - j) + 1).choose (j + 1) *
            (k - j) * (ωg - j).choose (k - j) : ℕ) : R))) •
          (N^[k - 1 - j] f * N^[j] g) := by
    rw [Finset.sum_range_succ', Function.iterate_zero_apply, hgM, mul_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [iterate_m_apply_of_primitive hMN hHN hgM hgH j, mul_smul_comm, smul_smul]
    have hsub_k : k - (j + 1) = k - 1 - j := by omega
    rw [hsub_k]
    congr 1
    have hsub_g : (ωg : R) - (j : R) = ((ωg - j : ℕ) : R) := (Nat.cast_sub (by omega : j ≤ ωg)).symm
    have hpow : (-1 : R) ^ (k - j) = -((-1 : R) ^ (k - 1 - j)) := by
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ', neg_one_mul]
    have hchoose := Nat.add_one_mul_choose_eq (ωg - (j + 1)) (k - 1 - j)
    rw [Nat.mul_comm _ ((k - 1 - j) + 1)] at hchoose
    rw [show ωg - (j + 1) + 1 = ωg - j by omega, show k - 1 - j + 1 = k - j by omega] at hchoose
    have hchooseR : (((ωg - j) * (ωg - (j + 1)).choose (k - 1 - j) : ℕ) : R) =
        (((k - j) * (ωg - j).choose (k - j) : ℕ) : R) := by rw [hchoose]
    dsimp [c]
    rw [hsub_k, show ωf - (k - 1 - j) = ωf - (k - j) + 1 by omega, hsub_g]
    push_cast at hchooseR ⊢
    rw [show (-1 : R) ^ (k - 1 - j) = -((-1 : R) ^ (k - j)) by rw [hpow, neg_neg]]
    linear_combination ((-1 : R) ^ (k - j) * ((j : R) + 1) *
      ((ωf - (k - j) + 1).choose (j + 1) : R)) * (-hchooseR)
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [neg_smul, add_neg_cancel]

end Sl2Kernel

end Transvectant

end Derivation

namespace MvPolynomial

section Sl2PolyTriple

variable (m : ℕ) (R : Type*) [CommRing R]

/-- The lowering derivation `N = ∑ i < m, X_{i+1} ∂_{X_i}` on `MvPolynomial (Fin (m + 1)) R`. -/
noncomputable def sl2PolyN :
    Derivation R (MvPolynomial (Fin (m + 1)) R) (MvPolynomial (Fin (m + 1)) R) :=
  ∑ i : Fin m, (X i.succ : MvPolynomial (Fin (m + 1)) R) • pderiv i.castSucc

/-- The Cartan derivation `H = ∑ i ≤ m, (m - 2i) X_i ∂_{X_i}` on
`MvPolynomial (Fin (m + 1)) R`. -/
noncomputable def sl2PolyH :
    Derivation R (MvPolynomial (Fin (m + 1)) R) (MvPolynomial (Fin (m + 1)) R) :=
  ∑ i : Fin (m + 1),
    ((m : R) - 2 * ((i : ℕ) : R)) • ((X i : MvPolynomial (Fin (m + 1)) R) • pderiv i)

/-- The raising derivation `M = ∑ i < m, (i + 1)(m - i) X_i ∂_{X_{i+1}}` on
`MvPolynomial (Fin (m + 1)) R`. -/
noncomputable def sl2PolyM :
    Derivation R (MvPolynomial (Fin (m + 1)) R) (MvPolynomial (Fin (m + 1)) R) :=
  ∑ i : Fin m,
    ((((i : ℕ) : R) + 1) * ((m : R) - ((i : ℕ) : R))) •
      ((X i.castSucc : MvPolynomial (Fin (m + 1)) R) • pderiv i.succ)

theorem sl2PolyN_def :
    sl2PolyN m R = ∑ i : Fin m, (X i.succ : MvPolynomial (Fin (m + 1)) R) • pderiv i.castSucc := rfl

theorem sl2PolyH_def :
    sl2PolyH m R = ∑ i : Fin (m + 1),
      ((m : R) - 2 * ((i : ℕ) : R)) • ((X i : MvPolynomial (Fin (m + 1)) R) • pderiv i) := rfl

theorem sl2PolyM_def :
    sl2PolyM m R = ∑ i : Fin m, ((((i : ℕ) : R) + 1) * ((m : R) - ((i : ℕ) : R))) •
      ((X i.castSucc : MvPolynomial (Fin (m + 1)) R) • pderiv i.succ) := rfl

@[simp] theorem sl2PolyN_zero : sl2PolyN 0 R = 0 := by simp [sl2PolyN_def]

@[simp] theorem sl2PolyH_zero : sl2PolyH 0 R = 0 := by simp [sl2PolyH_def]

@[simp] theorem sl2PolyM_zero : sl2PolyM 0 R = 0 := by simp [sl2PolyM_def]

private lemma derivation_sum_apply {σ ι : Type*} (s : Finset ι)
    (f : ι → Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem sl2PolyN_X (j : Fin (m + 1)) :
    sl2PolyN m R (X j) = if h : (j : ℕ) < m then X ⟨(j : ℕ) + 1, by omega⟩ else 0 := by
  rw [sl2PolyN_def, derivation_sum_apply]
  split_ifs with h
  · let i₀ : Fin m := ⟨(j : ℕ), h⟩
    refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · have hne : j ≠ i.castSucc := fun eq ↦ hi (Fin.ext (by
        simpa [i₀] using congrArg Fin.val eq.symm))
      simp [pderiv_X_of_ne hne]
    · have hcast : i₀.castSucc = j := Fin.ext rfl
      have hsucc : i₀.succ = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext rfl
      simp [hcast, hsucc]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact by simp [pderiv_X_of_ne (fun eq : j = i.castSucc ↦ h (eq ▸ i.isLt))]

@[simp]
theorem sl2PolyH_X (j : Fin (m + 1)) :
    sl2PolyH m R (X j) = ((m : R) - 2 * ((j : ℕ) : R)) • X j := by
  rw [sl2PolyH_def, derivation_sum_apply]
  refine (Finset.sum_eq_single j (fun i _ hi ↦ by simp [pderiv_X_of_ne hi.symm]) (by simp)).trans ?_
  simp [smul_eq_mul]

@[simp]
theorem sl2PolyM_X (j : Fin (m + 1)) :
    sl2PolyM m R (X j) =
      if h : 0 < (j : ℕ) then
        (((j : ℕ) : R) * ((m : R) - ((j : ℕ) : R) + 1)) • X ⟨(j : ℕ) - 1, by omega⟩
      else 0 := by
  rw [sl2PolyM_def, derivation_sum_apply]
  split_ifs with h
  · let i₀ : Fin m := ⟨(j : ℕ) - 1, by omega⟩
    refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · have hne : j ≠ i.succ := fun eq ↦ hi (Fin.ext (by
        have hv := congrArg Fin.val eq; simp only [Fin.val_succ] at hv; simp only [i₀]; omega))
      simp [pderiv_X_of_ne hne]
    · have hsucc : i₀.succ = j := Fin.ext (by simp [i₀]; omega)
      have hcast : i₀.castSucc = ⟨(j : ℕ) - 1, by omega⟩ := Fin.ext rfl
      simp only [smul_apply, smul_eq_mul, hsucc, pderiv_X_self, mul_one, hcast]
      congr 1
      have hsub : ((i₀ : ℕ) : R) = ((j : ℕ) : R) - 1 := by
        simp only [i₀, Nat.cast_sub h, Nat.cast_one]
      rw [hsub]; ring
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j ≠ i.succ := fun eq ↦ h (by
      have hv := congrArg Fin.val eq; simp only [Fin.val_succ] at hv; omega)
    simp [pderiv_X_of_ne hne]

/-- The `𝔰𝔩₂`-bracket relation `⁅M, N⁆ = H` for the polynomial derivations over any commutative
ring `R`. -/
theorem lie_sl2PolyM_sl2PolyN : ⁅sl2PolyM m R, sl2PolyN m R⁆ = sl2PolyH m R := by
  refine derivation_ext fun j ↦ ?_
  rw [Derivation.commutator_apply, sl2PolyH_X]
  by_cases hjm : (j : ℕ) < m <;> by_cases hj0 : 0 < (j : ℕ)
  · simp only [sl2PolyN_X, hjm, ↓reduceDIte, sl2PolyM_X, hj0, Nat.succ_pos, Derivation.map_smul,
      add_tsub_cancel_right]
    have hm1 : (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)).val < m := by simp; omega
    simp only [hm1, ↓reduceDIte]
    have hfin1 : (⟨(j : ℕ), by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
    have hfin2 : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by simp; omega)
    rw [hfin1, hfin2, ← sub_smul]
    congr 1; push_cast; ring
  · have hjz : (j : ℕ) = 0 := by omega
    simp only [sl2PolyN_X, hjm, ↓reduceDIte, sl2PolyM_X, hj0, Nat.succ_pos, map_zero, sub_zero]
    have hfin : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by simp)
    rw [hfin, hjz]; simp
  · have hjeq : (j : ℕ) = m := by omega
    simp only [sl2PolyN_X, hjm, ↓reduceDIte, map_zero, sl2PolyM_X, hj0, zero_sub,
      Derivation.map_smul]
    have hm1 : (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)).val < m := by simp; omega
    simp only [hm1, ↓reduceDIte]
    have hfin : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by simp; omega)
    rw [hfin, ← neg_smul, hjeq]; congr 1; ring
  · have hm0 : m = 0 := by omega
    have hjz : (j : ℕ) = 0 := by omega
    simp [hm0, hjz]

/-- The `𝔰𝔩₂`-bracket relation `⁅H, M⁆ = 2 • M` for the polynomial derivations over any commutative
ring `R`. -/
theorem lie_sl2PolyH_sl2PolyM : ⁅sl2PolyH m R, sl2PolyM m R⁆ = 2 • sl2PolyM m R := by
  refine derivation_ext fun j ↦ ?_
  rw [Derivation.commutator_apply, two_nsmul, add_apply, ← two_nsmul]
  by_cases hj0 : 0 < (j : ℕ)
  · simp only [sl2PolyM_X, hj0, ↓reduceDIte, Derivation.map_smul, sl2PolyH_X, Nat.cast_sub hj0,
      Nat.cast_one, smul_smul, ← sub_smul]
    rw [← Nat.cast_smul_eq_nsmul R 2, smul_smul]; congr 1; ring
  · simp [hj0]

/-- The `𝔰𝔩₂`-bracket relation `⁅H, N⁆ = -(2 • N)` for the polynomial derivations over any
commutative ring `R`. -/
theorem lie_sl2PolyH_sl2PolyN : ⁅sl2PolyH m R, sl2PolyN m R⁆ = -(2 • sl2PolyN m R) := by
  refine derivation_ext fun j ↦ ?_
  rw [Derivation.commutator_apply, neg_apply, two_nsmul, add_apply, ← two_nsmul]
  by_cases hjm : (j : ℕ) < m
  · simp only [sl2PolyN_X, hjm, ↓reduceDIte, sl2PolyH_X, Nat.cast_add, Nat.cast_one,
      Derivation.map_smul, ← sub_smul, ← Nat.cast_smul_eq_nsmul R 2, ← neg_smul]
    congr 1; ring
  · simp [hjm]

/-- `(sl2PolyH m R, sl2PolyM m R, sl2PolyN m R)` forms an `IsSl2Triple` in `Derivation R _ _`
whenever `(m : R) ≠ 0`. -/
theorem isSl2Triple_sl2Poly (hm : (m : R) ≠ 0) :
    IsSl2Triple (sl2PolyH m R) (sl2PolyM m R) (sl2PolyN m R) where
  h_ne_zero hc := hm <| by
    have hx := congrArg (fun D : Derivation R (MvPolynomial (Fin (m + 1)) R)
      (MvPolynomial (Fin (m + 1)) R) ↦ (D (X 0)).coeff (Finsupp.single 0 1)) hc
    simp only [sl2PolyH_X, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, zero_apply,
      coeff_smul, smul_eq_mul, coeff_X] at hx
    simpa using hx
  lie_e_f := lie_sl2PolyM_sl2PolyN m R
  lie_h_e_nsmul := lie_sl2PolyH_sl2PolyM m R
  lie_h_f_nsmul := lie_sl2PolyH_sl2PolyN m R

theorem not_isSl2Triple_sl2Poly_zero :
    ¬ IsSl2Triple (sl2PolyH 0 R) (sl2PolyM 0 R) (sl2PolyN 0 R) := fun t ↦
  t.h_ne_zero (sl2PolyH_zero R)

/-! ### Preservation of homogeneous components and direct-sum decompositions -/

private lemma X_mul_pderiv_mem_homogeneousSubmodule {σ : Type*} {d : ℕ} (a b : σ)
    {p : MvPolynomial σ R} (hp : p ∈ homogeneousSubmodule σ R d) :
    X a * pderiv b p ∈ homogeneousSubmodule σ R d := by
  classical
  rw [mem_homogeneousSubmodule] at hp ⊢
  rw [← p.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [pderiv_monomial, X, monomial_mul_monomial, one_mul]
  by_cases hsb : s b = 0
  · simp [hsb, isHomogeneous_zero]
  · refine isHomogeneous_monomial _ ?_
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hs)
    have hle : Finsupp.single b 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hsb)
    have hsub : (s - Finsupp.single b 1).degree + 1 = s.degree := by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      simpa only [map_add, Finsupp.degree_single] using this
    rw [map_add, Finsupp.degree_single, ← hdeg]; omega

/-- `sl2PolyN m R` preserves every homogeneous component
`homogeneousSubmodule (Fin (m + 1)) R d`. -/
theorem sl2PolyN_mem_homogeneousSubmodule {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p ∈ homogeneousSubmodule (Fin (m + 1)) R d) :
    sl2PolyN m R p ∈ homogeneousSubmodule (Fin (m + 1)) R d := by
  rw [sl2PolyN_def, derivation_sum_apply]
  refine (homogeneousSubmodule (Fin (m + 1)) R d).sum_mem fun i _ ↦ ?_
  simpa only [smul_apply, smul_eq_mul] using
    X_mul_pderiv_mem_homogeneousSubmodule (R := R) i.succ i.castSucc hp

/-- `sl2PolyH m R` preserves every homogeneous component
`homogeneousSubmodule (Fin (m + 1)) R d`. -/
theorem sl2PolyH_mem_homogeneousSubmodule {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p ∈ homogeneousSubmodule (Fin (m + 1)) R d) :
    sl2PolyH m R p ∈ homogeneousSubmodule (Fin (m + 1)) R d := by
  rw [sl2PolyH_def, derivation_sum_apply]
  refine (homogeneousSubmodule (Fin (m + 1)) R d).sum_mem fun i _ ↦ ?_
  simpa only [smul_apply, smul_eq_mul] using
    (homogeneousSubmodule (Fin (m + 1)) R d).smul_mem _
      (X_mul_pderiv_mem_homogeneousSubmodule (R := R) i i hp)

/-- `sl2PolyM m R` preserves every homogeneous component
`homogeneousSubmodule (Fin (m + 1)) R d`. -/
theorem sl2PolyM_mem_homogeneousSubmodule {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p ∈ homogeneousSubmodule (Fin (m + 1)) R d) :
    sl2PolyM m R p ∈ homogeneousSubmodule (Fin (m + 1)) R d := by
  rw [sl2PolyM_def, derivation_sum_apply]
  refine (homogeneousSubmodule (Fin (m + 1)) R d).sum_mem fun i _ ↦ ?_
  simpa only [smul_apply, smul_eq_mul] using
    (homogeneousSubmodule (Fin (m + 1)) R d).smul_mem _
      (X_mul_pderiv_mem_homogeneousSubmodule (R := R) i.castSucc i.succ hp)

private lemma homogeneousComponent_map_of_mem_homogeneousSubmodule {σ : Type*}
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R)
    (hT : ∀ d {p}, p ∈ homogeneousSubmodule σ R d → T p ∈ homogeneousSubmodule σ R d)
    (d : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent d (T p) = T (homogeneousComponent d p) := by
  have hdecomp : p = ∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p :=
    (sum_homogeneousComponent p).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum, map_sum]
  by_cases hd : d < p.totalDegree + 1
  · rw [Finset.sum_eq_single d]
    · rw [homogeneousComponent_of_mem (hT d (homogeneousComponent_mem d p)), ite_eq_left rfl]
    · intro i _ hid
      rw [homogeneousComponent_of_mem (hT i (homogeneousComponent_mem i p)), ite_eq_right hid.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [homogeneousComponent_of_mem (hT i (homogeneousComponent_mem i p)),
      ite_eq_right (by omega)]

end Sl2PolyTriple

section Sl2Decomp

/-- For every degree `d : ℕ` and characteristic-zero field `K`, the homogeneous component of
degree `d` decomposes as `range (sl2PolyN m K) ⊕ ker (sl2PolyM m K)`. -/
theorem isCompl_range_sl2PolyN_ker_sl2PolyM_homogeneous (m d : ℕ) (K : Type*)
    [Field K] [CharZero K] :
    IsCompl
      (LinearMap.range ((sl2PolyN m K).toLinearMap.restrict
        (fun _ (hp : _ ∈ homogeneousSubmodule (Fin (m + 1)) K d) ↦
          sl2PolyN_mem_homogeneousSubmodule m K hp)))
      (LinearMap.ker ((sl2PolyM m K).toLinearMap.restrict
        (fun _ (hp : _ ∈ homogeneousSubmodule (Fin (m + 1)) K d) ↦
          sl2PolyM_mem_homogeneousSubmodule m K hp))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hN0 : (sl2PolyN 0 K).toLinearMap.restrict
        (fun _ (hp : _ ∈ homogeneousSubmodule (Fin 1) K d) ↦
          sl2PolyN_mem_homogeneousSubmodule 0 K hp) = 0 := by ext p; simp
    have hM0 : (sl2PolyM 0 K).toLinearMap.restrict
        (fun _ (hp : _ ∈ homogeneousSubmodule (Fin 1) K d) ↦
          sl2PolyM_mem_homogeneousSubmodule 0 K hp) = 0 := by ext p; simp
    rw [hN0, hM0, LinearMap.range_zero, LinearMap.ker_zero]
    exact isCompl_bot_top
  · let t := isSl2Triple_sl2Poly m K (Nat.cast_ne_zero.mpr hm.ne')
    let hN : ∀ p ∈ homogeneousSubmodule (Fin (m + 1)) K d,
        ⁅sl2PolyN m K, p⁆ ∈ homogeneousSubmodule (Fin (m + 1)) K d :=
      fun _ hp ↦ sl2PolyN_mem_homogeneousSubmodule m K hp
    let hM : ∀ p ∈ homogeneousSubmodule (Fin (m + 1)) K d,
        ⁅sl2PolyM m K, p⁆ ∈ homogeneousSubmodule (Fin (m + 1)) K d :=
      fun _ hp ↦ sl2PolyM_mem_homogeneousSubmodule m K hp
    let W := t.symm.lieSubmoduleOfStable (homogeneousSubmodule (Fin (m + 1)) K d) hN hM
    have _ : Module.Finite K (homogeneousSubmodule (Fin (m + 1)) K d) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (m + 1)) K d)
    let e : W ≃ₗ[K] homogeneousSubmodule (Fin (m + 1)) K d :=
      LinearEquiv.ofEq W.toSubmodule (homogeneousSubmodule (Fin (m + 1)) K d)
        (t.symm.lieSubmoduleOfStable_toSubmodule _ hN hM)
    have _ : Module.Finite K W := Module.Finite.equiv e.symm
    have hcomplW := (t.symm.isSl2Triple_restrict (K := K)).isCompl_range_toEnd_e_ker_toEnd_f
      (K := K) (M := W)
    have hW_mem_iff : ∀ p, p ∈ W ↔ p ∈ homogeneousSubmodule (Fin (m + 1)) K d :=
      fun _ ↦ t.symm.mem_lieSubmoduleOfStable _ hN hM
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, hy⟩ hxM
      have hW_mem : (⟨x.1, (hW_mem_iff x.1).mpr x.2⟩ : W) ∈
          LinearMap.range (LieModule.toEnd K (t.symm.toLieSubalgebra K) W
            ⟨sl2PolyN m K, t.symm.e_mem_toLieSubalgebra⟩) ⊓
          LinearMap.ker (LieModule.toEnd K (t.symm.toLieSubalgebra K) W
            ⟨sl2PolyM m K, t.symm.f_mem_toLieSubalgebra⟩) := by
        refine ⟨⟨⟨y.1, (hW_mem_iff y.1).mpr y.2⟩,
          Subtype.ext (by simpa using congrArg Subtype.val hy)⟩, ?_⟩
        rw [LinearMap.mem_ker] at hxM
        exact LinearMap.mem_ker.mpr (Subtype.ext (by simpa using congrArg Subtype.val hxM))
      rw [hcomplW.disjoint.eq_bot, Submodule.mem_bot] at hW_mem
      exact Subtype.ext (congrArg (fun z : W ↦ (z : MvPolynomial (Fin (m + 1)) K)) hW_mem)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hxW : (⟨x.1, (hW_mem_iff x.1).mpr x.2⟩ : W) ∈
          LinearMap.range (LieModule.toEnd K (t.symm.toLieSubalgebra K) W
            ⟨sl2PolyN m K, t.symm.e_mem_toLieSubalgebra⟩) ⊔
          LinearMap.ker (LieModule.toEnd K (t.symm.toLieSubalgebra K) W
            ⟨sl2PolyM m K, t.symm.f_mem_toLieSubalgebra⟩) := by
        rw [hcomplW.sup_eq_top]; trivial
      obtain ⟨u, ⟨w, hw⟩, v, hv, huv⟩ := Submodule.mem_sup.mp hxW
      have hv' : (v : MvPolynomial (Fin (m + 1)) K) ∈
          LinearMap.ker (sl2PolyM m K).toLinearMap := by
        have hv0 := congrArg (fun z : W ↦ (z : MvPolynomial (Fin (m + 1)) K))
          (LinearMap.mem_ker.mp hv)
        exact LinearMap.mem_ker.mpr (by simpa using hv0)
      refine Submodule.mem_sup.mpr ⟨⟨u.1, (hW_mem_iff u.1).mp u.2⟩,
        ⟨⟨w.1, (hW_mem_iff w.1).mp w.2⟩,
          Subtype.ext (by
            simpa using congrArg (fun z : W ↦ (z : MvPolynomial (Fin (m + 1)) K)) hw)⟩,
        ⟨v.1, (hW_mem_iff v.1).mp v.2⟩,
        LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hv')),
        Subtype.ext (congrArg (fun z : W ↦ (z : MvPolynomial (Fin (m + 1)) K)) huv)⟩

/-- Over any field `K` of characteristic zero, the full polynomial ring decomposes as
`range (sl2PolyN m K) ⊕ ker (sl2PolyM m K)`. -/
theorem isCompl_range_sl2PolyN_ker_sl2PolyM (m : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsCompl (LinearMap.range (sl2PolyN m K).toLinearMap)
      (LinearMap.ker (sl2PolyM m K).toLinearMap) := by
  have hcompN := homogeneousComponent_map_of_mem_homogeneousSubmodule (R := K)
    (sl2PolyN m K).toLinearMap (fun d _ hp ↦ sl2PolyN_mem_homogeneousSubmodule m K hp)
  have hcompM := homogeneousComponent_map_of_mem_homogeneousSubmodule (R := K)
    (sl2PolyM m K).toLinearMap (fun d _ hp ↦ sl2PolyM_mem_homogeneousSubmodule m K hp)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro p ⟨q, hq⟩ hpM
    rw [LinearMap.mem_ker] at hpM
    have hp_zero : ∀ d : ℕ, homogeneousComponent d p = 0 := fun d ↦ by
      have hcompl := isCompl_range_sl2PolyN_ker_sl2PolyM_homogeneous m d K
      have hmem : (⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩ :
          homogeneousSubmodule (Fin (m + 1)) K d) ∈
          LinearMap.range ((sl2PolyN m K).toLinearMap.restrict
            (fun _ (hp : _ ∈ homogeneousSubmodule (Fin (m + 1)) K d) ↦
              sl2PolyN_mem_homogeneousSubmodule m K hp)) ⊓
          LinearMap.ker ((sl2PolyM m K).toLinearMap.restrict
            (fun _ (hp : _ ∈ homogeneousSubmodule (Fin (m + 1)) K d) ↦
              sl2PolyM_mem_homogeneousSubmodule m K hp)) := by
        refine ⟨⟨⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩, Subtype.ext ?_⟩, ?_⟩
        · change (sl2PolyN m K).toLinearMap (homogeneousComponent d q) = homogeneousComponent d p
          rw [← hcompN d q, hq]
        · rw [SetLike.mem_coe, LinearMap.mem_ker]
          refine Subtype.ext ?_
          change (sl2PolyM m K).toLinearMap (homogeneousComponent d p) = 0
          rw [← hcompM d p, hpM, map_zero]
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    rw [← sum_homogeneousComponent p]
    exact Finset.sum_eq_zero fun d _ ↦ hp_zero d
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    have hdeg : ∀ d : ℕ, ∃ a b : MvPolynomial (Fin (m + 1)) K,
        sl2PolyN m K a + b = homogeneousComponent d p ∧ sl2PolyM m K b = 0 := fun d ↦ by
      have hcompl := isCompl_range_sl2PolyN_ker_sl2PolyM_homogeneous m d K
      have hmem : (⟨homogeneousComponent d p, homogeneousComponent_mem d p⟩ :
          homogeneousSubmodule (Fin (m + 1)) K d) ∈
          LinearMap.range ((sl2PolyN m K).toLinearMap.restrict
            (fun _ (hp : _ ∈ homogeneousSubmodule (Fin (m + 1)) K d) ↦
              sl2PolyN_mem_homogeneousSubmodule m K hp)) ⊔
          LinearMap.ker ((sl2PolyM m K).toLinearMap.restrict
            (fun _ (hp : _ ∈ homogeneousSubmodule (Fin (m + 1)) K d) ↦
              sl2PolyM_mem_homogeneousSubmodule m K hp)) := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u, ⟨a, ha⟩, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
      refine ⟨a.1, b.1, ?_, congrArg Subtype.val (LinearMap.mem_ker.mp hb)⟩
      have h1 : sl2PolyN m K a.1 = u.1 := congrArg Subtype.val ha
      have h2 : u.1 + b.1 = homogeneousComponent d p := congrArg Subtype.val hab
      rw [h1, h2]
    choose a b hab hMb using hdeg
    refine Submodule.mem_sup.mpr ⟨sl2PolyN m K (∑ d ∈ Finset.range (p.totalDegree + 1), a d),
      ⟨∑ d ∈ Finset.range (p.totalDegree + 1), a d, rfl⟩,
      ∑ d ∈ Finset.range (p.totalDegree + 1), b d,
      by rw [LinearMap.mem_ker, map_sum]; exact Finset.sum_eq_zero fun d _ ↦ hMb d, ?_⟩
    rw [map_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun d _ ↦ hab d).trans (sum_homogeneousComponent p)

end Sl2Decomp

section QuadTransvectant

variable (m : ℕ) (R : Type*) [CommRing R]

/-- The `k`-th quadratic transvectant `τ_k = (X_0, X_0)^{(k)}` with respect to `sl2PolyN m R`. -/
noncomputable def sl2QuadTransvectant (k : ℕ) : MvPolynomial (Fin (m + 1)) R :=
  Derivation.transvectant (sl2PolyN m R) m m (X 0) (X 0) k

theorem sl2QuadTransvectant_def (k : ℕ) :
    sl2QuadTransvectant m R k =
      Derivation.transvectant (sl2PolyN m R) m m (X 0) (X 0) k :=
  rfl

variable {m R}

theorem sl2PolyN_iterate_X_zero (i : ℕ) :
    (sl2PolyN m R)^[i] (X 0) =
      if h : i ≤ m then X ⟨i, by omega⟩ else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2 h2
    · rw [sl2PolyN_X]; simp [show i < m by omega]
    · rw [sl2PolyN_X]; simp [show ¬ i < m by omega]
    · omega
    · simp

theorem sl2QuadTransvectant_eq_sum {k : ℕ} (hk : k ≤ m) :
    sl2QuadTransvectant m R k =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - j)) •
          (((m - (k - j)).choose j * (m - j).choose (k - j) : ℕ) : R) •
          (X ⟨k - j, by omega⟩ * X ⟨min j m, by omega⟩) := by
  rw [sl2QuadTransvectant_def, Derivation.transvectant_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjm : j ≤ m := by omega
  have hmin : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨min j m, by omega⟩ :=
    Fin.ext (by simp [Nat.min_eq_left hjm])
  rw [sl2PolyN_iterate_X_zero (k - j), sl2PolyN_iterate_X_zero j,
    dite_eq_left (by omega : k - j ≤ m), dite_eq_left hjm, hmin]

/-- Every `sl2QuadTransvectant m R k` is homogeneous of degree `2`. -/
theorem sl2QuadTransvectant_mem_homogeneousSubmodule (k : ℕ) :
    sl2QuadTransvectant m R k ∈ homogeneousSubmodule (Fin (m + 1)) R 2 := by
  rw [sl2QuadTransvectant_def, Derivation.transvectant_def]
  refine (homogeneousSubmodule (Fin (m + 1)) R 2).sum_mem fun j _ ↦ ?_
  refine (homogeneousSubmodule (Fin (m + 1)) R 2).smul_mem _
    ((homogeneousSubmodule (Fin (m + 1)) R 2).smul_mem _ ?_)
  have hiter : ∀ i : ℕ,
      (sl2PolyN m R)^[i] (X 0) ∈ homogeneousSubmodule (Fin (m + 1)) R 1 := fun i ↦ by
    rw [sl2PolyN_iterate_X_zero]
    split_ifs
    · exact isHomogeneous_X R _
    · exact isHomogeneous_zero (Fin (m + 1)) R 1
  exact (hiter (k - j)).mul (hiter j)

/-- For `k ≤ m`, `sl2PolyM m R` annihilates `sl2QuadTransvectant m R k`. -/
theorem sl2PolyM_sl2QuadTransvectant {k : ℕ} (hk : k ≤ m) :
    sl2PolyM m R (sl2QuadTransvectant m R k) = 0 := by
  refine Derivation.apply_transvectant_eq_zero_of_sl2
    (lie_sl2PolyM_sl2PolyN m R) (lie_sl2PolyH_sl2PolyN m R) hk hk ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [← Nat.cast_smul_eq_nsmul R]
  · simp [← Nat.cast_smul_eq_nsmul R]

/-- For `k ≤ m`, `sl2PolyH m R` scales `sl2QuadTransvectant m R k` by `2 * m - 2 * k`. -/
theorem sl2PolyH_sl2QuadTransvectant {k : ℕ} (hk : k ≤ m) :
    sl2PolyH m R (sl2QuadTransvectant m R k) =
      (2 * m - 2 * k) • sl2QuadTransvectant m R k := by
  have h := Derivation.apply_h_transvectant_of_sl2
    (lie_sl2PolyH_sl2PolyN m R) hk hk
    (f := (X 0 : MvPolynomial (Fin (m + 1)) R)) (g := (X 0 : MvPolynomial (Fin (m + 1)) R))
    (by simp [← Nat.cast_smul_eq_nsmul R]) (by simp [← Nat.cast_smul_eq_nsmul R])
  simpa [two_mul, sl2QuadTransvectant_def] using h

/-- Every odd quadratic transvectant `sl2QuadTransvectant m R (2 * l + 1)` vanishes. -/
theorem sl2QuadTransvectant_two_mul_add_one (l : ℕ) :
    sl2QuadTransvectant m R (2 * l + 1) = 0 :=
  Derivation.transvectant_self_two_mul_add_one (sl2PolyN m R) m (X 0) l

private lemma single_add_single_eq_iff {σ : Type*} (x y u v : σ) :
    Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ) =
      Finsupp.single u (1 : ℕ) + Finsupp.single v (1 : ℕ) ↔
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  classical
  constructor
  · intro h
    have hx : (Finsupp.single u (1 : ℕ) + Finsupp.single v (1 : ℕ)) x ≠ 0 := by rw [← h]; simp
    by_cases hxu : u = x
    · subst hxu
      exact Or.inl ⟨rfl,
        Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) (add_left_cancel h)⟩
    · by_cases hxv : v = x
      · subst hxv
        rw [add_comm (Finsupp.single u (1 : ℕ))] at h
        exact Or.inr ⟨rfl,
          Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) (add_left_cancel h)⟩
      · exact absurd (by simp [hxu, hxv]) hx
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private lemma coeff_sl2QuadTransvectant_even {l : ℕ} (hl : 2 * l ≤ m) :
    (sl2QuadTransvectant m R (2 * l)).coeff
      (Finsupp.single 0 1 + Finsupp.single ⟨2 * l, by omega⟩ 1) =
      if l = 0 then 1 else 2 * ((m.choose (2 * l) : ℕ) : R) := by
  classical
  rw [sl2QuadTransvectant_eq_sum hl, coeff_sum]
  have hterm : ∀ j ∈ Finset.range (2 * l + 1),
      ((((-1 : R) ^ (2 * l - j)) •
        (((m - (2 * l - j)).choose j * (m - j).choose (2 * l - j) : ℕ) : R) •
        (X ⟨2 * l - j, by omega⟩ * X ⟨min j m, by omega⟩ : MvPolynomial (Fin (m + 1)) R)).coeff
          (Finsupp.single 0 1 + Finsupp.single ⟨2 * l, by omega⟩ 1)) =
      if j = 0 ∨ j = 2 * l then ((m.choose (2 * l) : ℕ) : R) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjm : min j m = j := Nat.min_eq_left (by omega)
    rw [coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, X, X, monomial_mul_monomial, one_mul,
      coeff_monomial]
    simp only [single_add_single_eq_iff, Fin.ext_iff, Fin.val_zero, hjm]
    split_ifs with h1 h2 h2
    · rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · have hjz : j = 2 * l := by omega
        subst hjz; simp [pow_zero]
      · have hjz : j = 0 := by omega
        subst hjz; simp [pow_mul]
    · exfalso; rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> omega
    · exfalso; rcases h2 with rfl | rfl <;> omega
    · simp
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp
  · rw [ite_eq_right hlpos.ne', ← Finset.sum_filter]
    have hfilt : Finset.filter (fun j ↦ j = 0 ∨ j = 2 * l) (Finset.range (2 * l + 1)) =
        {0, 2 * l} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hfilt, Finset.sum_pair (by omega : 0 ≠ 2 * l)]
    ring

/-- For `2 * l ≤ m` over a ring of characteristic zero, `sl2QuadTransvectant m R (2 * l)` is
nonzero. -/
theorem sl2QuadTransvectant_even_ne_zero [CharZero R] {l : ℕ} (hl : 2 * l ≤ m) :
    sl2QuadTransvectant m R (2 * l) ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (m + 1)) R ↦
    p.coeff (Finsupp.single 0 1 + Finsupp.single ⟨2 * l, by omega⟩ 1)) hzero
  rw [coeff_sl2QuadTransvectant_even hl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  split_ifs at hcoeff with hl0
  · exact one_ne_zero hcoeff
  · have hpos : 0 < 2 * m.choose (2 * l) := Nat.mul_pos (by decide) (Nat.choose_pos hl)
    have hcast : (2 : R) * ((m.choose (2 * l) : ℕ) : R) = ((2 * m.choose (2 * l) : ℕ) : R) := by
      push_cast; rfl
    rw [hcast] at hcoeff
    exact (Nat.cast_ne_zero.mpr hpos.ne') hcoeff

end QuadTransvectant

section QuadKernelBasis

/-- Over any field `K` of characteristic zero, the even quadratic transvectants
`sl2QuadTransvectant m K (2 * l)` (`l < m / 2 + 1`) are linearly independent. -/
theorem linearIndependent_sl2QuadTransvectant (m : ℕ) (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (fun l : Fin (m / 2 + 1) ↦ sl2QuadTransvectant m K (2 * (l : ℕ))) := by
  let HEnd : Module.End K (MvPolynomial (Fin (m + 1)) K) := (sl2PolyH m K).toLinearMap
  refine HEnd.eigenvectors_linearIndependent'
    (fun l : Fin (m / 2 + 1) ↦ ((2 * m - 2 * (2 * (l : ℕ)) : ℕ) : K)) ?_
    (fun l : Fin (m / 2 + 1) ↦ sl2QuadTransvectant m K (2 * (l : ℕ))) ?_
  · intro l₁ l₂ h
    have hl₁ : 2 * (2 * (l₁ : ℕ)) ≤ 2 * m := by omega
    have hl₂ : 2 * (2 * (l₂ : ℕ)) ≤ 2 * m := by omega
    have hnat : 2 * m - 2 * (2 * (l₁ : ℕ)) = 2 * m - 2 * (2 * (l₂ : ℕ)) := Nat.cast_injective h
    exact Fin.ext (by omega)
  · intro l
    have hl : 2 * (l : ℕ) ≤ m := by omega
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, sl2QuadTransvectant_even_ne_zero hl⟩
    change sl2PolyH m K (sl2QuadTransvectant m K (2 * (l : ℕ))) =
      ((2 * m - 2 * (2 * (l : ℕ)) : ℕ) : K) • sl2QuadTransvectant m K (2 * (l : ℕ))
    rw [sl2PolyH_sl2QuadTransvectant hl, Nat.cast_smul_eq_nsmul K]

private def polyWeight {m : ℕ} (d : Fin (m + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin (m + 1), (i : ℕ) * d i

private lemma polyWeight_add {m : ℕ} (a b : Fin (m + 1) →₀ ℕ) :
    polyWeight (a + b) = polyWeight a + polyWeight b := by
  simp [polyWeight, mul_add, Finset.sum_add_distrib]

private lemma polyWeight_single {m : ℕ} (j : Fin (m + 1)) :
    polyWeight (Finsupp.single j 1) = (j : ℕ) := by
  simp only [polyWeight, Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [ite_eq_right hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma polyWeight_le_two_mul {m : ℕ} {d : Fin (m + 1) →₀ ℕ} (hd : d.degree = 2) :
    polyWeight d ≤ 2 * m := by
  calc polyWeight d
      = ∑ i : Fin (m + 1), (i : ℕ) * d i := rfl
    _ ≤ ∑ i : Fin (m + 1), m * d i :=
      Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (d i) (Nat.lt_succ_iff.mp i.isLt)
    _ = m * ∑ i : Fin (m + 1), d i := (Finset.mul_sum Finset.univ _ m).symm
    _ = m * d.degree := by rw [Finsupp.degree_eq_sum]
    _ = 2 * m := by rw [hd, mul_comm]

private lemma sl2PolyH_monomial {m : ℕ} (R : Type*) [CommRing R] (d : Fin (m + 1) →₀ ℕ) (c : R) :
    sl2PolyH m R (monomial d c) =
      (((d.degree : R) * (m : R) - 2 * (polyWeight d : R))) • monomial d c := by
  rw [sl2PolyH_def, derivation_sum_apply]
  have hterm : ∀ i : Fin (m + 1),
      (((m : R) - 2 * ((i : ℕ) : R)) • ((X i : MvPolynomial (Fin (m + 1)) R) • pderiv i))
        (monomial d c) =
      (((m : R) - 2 * ((i : ℕ) : R)) * (d i : R)) • monomial d c := fun i ↦ by
    rw [smul_apply, smul_apply, smul_eq_mul, X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul R,
      smul_smul]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_smul]
  congr 1
  have hdeg : (∑ i : Fin (m + 1), (d i : R)) = (d.degree : R) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have hw : (∑ i : Fin (m + 1), ((i : ℕ) : R) * (d i : R)) = (polyWeight d : R) := by
    simp [polyWeight, Nat.cast_sum, Nat.cast_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc, hdeg, hw]
  ring

private lemma sl2PolyM_monomial_coeff_ne_zero {m : ℕ} (R : Type*) [CommRing R]
    {d d' : Fin (m + 1) →₀ ℕ} {c : R}
    (h : (sl2PolyM m R (monomial d c)).coeff d' ≠ 0) :
    polyWeight d' + 1 = polyWeight d := by
  classical
  rw [sl2PolyM_def, derivation_sum_apply, coeff_sum] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [smul_apply, smul_apply, smul_eq_mul, coeff_smul, smul_eq_mul, pderiv_monomial, X,
    monomial_mul_monomial, one_mul, coeff_monomial] at hi
  split_ifs at hi with hd'
  · subst hd'
    have hdisj : d i.succ ≠ 0 := fun hz ↦ by simp [hz] at hi
    have hle : Finsupp.single i.succ 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdisj)
    have hw1 := congrArg polyWeight (tsub_add_cancel_of_le hle)
    rw [polyWeight_add, polyWeight_single] at hw1
    rw [polyWeight_add, polyWeight_single, ← hw1]
    simp [Fin.val_castSucc, Fin.val_succ]; omega
  · simp at hi

private lemma deg_two_monomial_decomp {m : ℕ} {d : Fin (m + 1) →₀ ℕ} (hd : d.degree = 2) :
    ∃ a b : Fin (m + 1), (a : ℕ) ≤ (b : ℕ) ∧ d = Finsupp.single a 1 + Finsupp.single b 1 ∧
      polyWeight d = (a : ℕ) + (b : ℕ) := by
  classical
  have hd_pos : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hd_pos
  have hx1 : 1 ≤ d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  let d' := d - Finsupp.single x 1
  have hd_eq : d' + Finsupp.single x 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx1)
  have hd'_deg : d'.degree = 1 := by
    have := congrArg Finsupp.degree hd_eq
    rw [map_add, Finsupp.degree_single, hd] at this; omega
  have hd'_pos : d' ≠ 0 := fun h0 ↦ by simp [h0] at hd'_deg
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hd'_pos
  have hy1 : 1 ≤ d' y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
  let d'' := d' - Finsupp.single y 1
  have hd'_eq : d'' + Finsupp.single y 1 = d' :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hy1)
  have hd''_deg : d''.degree = 0 := by
    have := congrArg Finsupp.degree hd'_eq
    rw [map_add, Finsupp.degree_single, hd'_deg] at this; omega
  have hd''_zero : d'' = 0 := by
    ext z
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have hge : d'' z ≤ d''.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (f := fun i ↦ d'' i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z)
    omega
  have hd_eq2 : d = Finsupp.single x 1 + Finsupp.single y 1 := by
    calc d = d' + Finsupp.single x 1 := hd_eq.symm
      _ = (d'' + Finsupp.single y 1) + Finsupp.single x 1 := by rw [hd'_eq]
      _ = Finsupp.single y 1 + Finsupp.single x 1 := by rw [hd''_zero, zero_add]
      _ = Finsupp.single x 1 + Finsupp.single y 1 := add_comm _ _
  have hw : polyWeight d = (x : ℕ) + (y : ℕ) := by
    rw [hd_eq2, polyWeight_add, polyWeight_single, polyWeight_single]
  rcases le_total (x : ℕ) (y : ℕ) with hxy | hyx
  · exact ⟨x, y, hxy, hd_eq2, hw⟩
  · exact ⟨y, x, hyx, hd_eq2.trans (add_comm _ _), hw.trans (add_comm _ _)⟩

private lemma sl2PolyM_X_mul_X {m : ℕ} (R : Type*) [CommRing R] (a b : Fin (m + 1)) :
    sl2PolyM m R (X a * X b) =
      (if h : 0 < (a : ℕ) then
        (((a : ℕ) : R) * ((m : R) - ((a : ℕ) : R) + 1)) • (X ⟨(a : ℕ) - 1, by omega⟩ * X b)
      else 0) +
      (if h : 0 < (b : ℕ) then
        (((b : ℕ) : R) * ((m : R) - ((b : ℕ) : R) + 1)) • (X a * X ⟨(b : ℕ) - 1, by omega⟩)
      else 0) := by
  rw [(sl2PolyM m R).leibniz, smul_eq_mul, smul_eq_mul]
  rw [add_comm (X a * sl2PolyM m R (X b)), mul_comm (X b) (sl2PolyM m R (X a))]
  simp only [sl2PolyM_X]
  congr 1 <;> (split_ifs <;> simp)

private noncomputable def quadMono (m s b : ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.single ⟨min b m, Nat.lt_succ_of_le (Nat.min_le_right b m)⟩ 1 +
    Finsupp.single ⟨min (s - b) m, Nat.lt_succ_of_le (Nat.min_le_right (s - b) m)⟩ 1

private noncomputable def quadVar (m : ℕ) (K : Type*) [CommRing K] (s b : ℕ) :
    MvPolynomial (Fin (m + 1)) K :=
  X ⟨min b m, Nat.lt_succ_of_le (Nat.min_le_right b m)⟩ *
    X ⟨min (s - b) m, Nat.lt_succ_of_le (Nat.min_le_right (s - b) m)⟩

private lemma quadVar_eq_monomial (m : ℕ) (K : Type*) [CommRing K] (s b : ℕ) :
    quadVar m K s b = monomial (quadMono m s b) 1 := by
  simp [quadVar, quadMono, X, monomial_mul_monomial]

private lemma quad_weight_form {m s : ℕ} (hsm : s ≤ m) (K : Type*) [Field K]
    {q : MvPolynomial (Fin (m + 1)) K} (hq2 : q ∈ homogeneousSubmodule (Fin (m + 1)) K 2)
    (hqw : ∀ d ∈ q.support, polyWeight d = s) :
    q = ∑ b ∈ Finset.range (s / 2 + 1), q.coeff (quadMono m s b) • quadVar m K s b := by
  classical
  ext d
  rw [coeff_sum]
  have hsum : (∑ b ∈ Finset.range (s / 2 + 1),
      (q.coeff (quadMono m s b) • quadVar m K s b).coeff d) =
      if d.degree = 2 ∧ polyWeight d = s then q.coeff d else 0 := by
    split_ifs with hd
    · obtain ⟨a, b, hab, rfl, hw⟩ := deg_two_monomial_decomp hd.1
      have hbw : (b : ℕ) = s - (a : ℕ) := by omega
      rw [Finset.sum_eq_single (a : ℕ)]
      · have h1 : (⟨min (a : ℕ) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) = a :=
          Fin.ext (by simp [Nat.min_eq_left (by omega : (a : ℕ) ≤ m)])
        have h2 : (⟨min (s - (a : ℕ)) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
            Fin (m + 1)) = b :=
          Fin.ext (by simp [Nat.min_eq_left (by omega : s - (a : ℕ) ≤ m), hbw])
        rw [quadVar_eq_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
        have hmeq : quadMono m s (a : ℕ) = Finsupp.single a 1 + Finsupp.single b 1 := by
          simp [quadMono, h1, h2]
        rw [hmeq, ite_eq_left rfl, mul_one]
      · intro x hx hxa
        rw [Finset.mem_range] at hx
        rw [quadVar_eq_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
        simp only [quadMono, single_add_single_eq_iff, Fin.ext_iff,
          Nat.min_eq_left (by omega : x ≤ m), Nat.min_eq_left (by omega : s - x ≤ m)]
        split_ifs with heq
        · exfalso; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · simp
      · intro hna; exact absurd (Finset.mem_range.mpr (by omega)) hna
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [quadVar_eq_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
      split_ifs with heq
      · exfalso; apply hd; rw [← heq]
        refine ⟨by simp [quadMono], ?_⟩
        rw [quadMono, polyWeight_add, polyWeight_single, polyWeight_single]
        simp [Nat.min_eq_left (by omega : x ≤ m), Nat.min_eq_left (by omega : s - x ≤ m)]; omega
      · simp
  rw [hsum]
  split_ifs with hd
  · rfl
  · symm
    by_contra hq0
    apply hd
    exact ⟨by rw [Finsupp.degree_eq_weight_one]; exact hq2 (Ne.symm hq0),
      hqw d (mem_support_iff.mpr (Ne.symm hq0))⟩

private lemma sl2PolyM_quad_weight_eq_zero_imp {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (K : Type*) [Field K] [CharZero K] (c : ℕ → K) (h0 : c 0 = 0 ∨ Odd s)
    (hM : sl2PolyM m K (∑ b ∈ Finset.range (s / 2 + 1), c b • quadVar m K s b) = 0) :
    ∀ b ≤ s / 2, c b = 0 := by
  classical
  have hcoeff_eval : ∀ a : ℕ, 2 * a + 1 ≤ s →
      c a * (((s - a : ℕ) : K) * ((m : K) - ((s - a : ℕ) : K) + 1)) +
        (if a + 1 ≤ s / 2 then
          (if 2 * (a + 1) = s then (2 : K) else 1) *
            c (a + 1) * (((a + 1 : ℕ) : K) * ((m : K) - ((a + 1 : ℕ) : K) + 1))
        else 0) = 0 := by
    intro a ha
    let da : Fin (m + 1) →₀ ℕ := quadMono m (s - 1) a
    have hmina : min a m = a := Nat.min_eq_left (by omega)
    have hmins1a : min (s - 1 - a) m = s - 1 - a := Nat.min_eq_left (by omega)
    have hzero := congrArg (fun p : MvPolynomial (Fin (m + 1)) K ↦ p.coeff da) hM
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_sum, coeff_sum] at hzero
    have hterm : ∀ b ∈ Finset.range (s / 2 + 1),
        (sl2PolyM m K (c b • quadVar m K s b)).coeff da =
        (if b = a then c a * (((s - a : ℕ) : K) * ((m : K) - ((s - a : ℕ) : K) + 1)) else 0) +
        (if b = a + 1 then
          (if 2 * (a + 1) = s then (2 : K) else 1) *
            c (a + 1) * (((a + 1 : ℕ) : K) * ((m : K) - ((a + 1 : ℕ) : K) + 1))
        else 0) := by
      intro b hb
      rw [Finset.mem_range] at hb
      have hminb : min b m = b := Nat.min_eq_left (by omega)
      have hminsb : min (s - b) m = s - b := Nat.min_eq_left (by omega)
      rw [Derivation.map_smul, coeff_smul, smul_eq_mul, quadVar, sl2PolyM_X_mul_X,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hsb_pos : 0 < min (s - b) m := by omega
      have ht2 : ((if h : 0 < min (s - b) m then
          (((min (s - b) m : ℕ) : K) * ((m : K) - ((min (s - b) m : ℕ) : K) + 1)) •
            (X (⟨min b m, Nat.lt_succ_of_le (Nat.min_le_right b m)⟩ : Fin (m + 1)) *
              X (⟨min (s - b) m - 1, by omega⟩ : Fin (m + 1)))
          else (0 : MvPolynomial (Fin (m + 1)) K)).coeff da) =
          if b = a ∨ (2 * (a + 1) = s ∧ b = a + 1) then
            (((s - b : ℕ) : K) * ((m : K) - ((s - b : ℕ) : K) + 1))
          else 0 := by
        rw [dite_eq_left hsb_pos, coeff_smul, smul_eq_mul, X, X, monomial_mul_monomial, one_mul,
          coeff_monomial]
        simp only [da, quadMono, single_add_single_eq_iff, Fin.ext_iff, hmina, hmins1a, hminb,
          hminsb]
        split_ifs with h1 h2 h2
        · simp
        · exfalso; rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> apply h2 <;> [left; right] <;> omega
        · exfalso; apply h1
          rcases h2 with rfl | ⟨h2a, rfl⟩
          · left; exact ⟨rfl, by omega⟩
          · right; exact ⟨by omega, by omega⟩
        · simp
      have ht1 : ((if h : 0 < min b m then
          (((min b m : ℕ) : K) * ((m : K) - ((min b m : ℕ) : K) + 1)) •
            (X (⟨min b m - 1, by omega⟩ : Fin (m + 1)) *
              X (⟨min (s - b) m, Nat.lt_succ_of_le (Nat.min_le_right (s - b) m)⟩ : Fin (m + 1)))
          else (0 : MvPolynomial (Fin (m + 1)) K)).coeff da) =
          if b = a + 1 then (((b : ℕ) : K) * ((m : K) - ((b : ℕ) : K) + 1)) else 0 := by
        by_cases hb0 : 0 < b
        · rw [dite_eq_left (by omega : 0 < min b m), coeff_smul, smul_eq_mul, X, X,
            monomial_mul_monomial, one_mul, coeff_monomial]
          simp only [da, quadMono, single_add_single_eq_iff, Fin.ext_iff, hmina, hmins1a, hminb,
            hminsb]
          split_ifs with h1 h2 h2
          · simp
          · exfalso; rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> omega
          · exfalso; apply h1; left; exact ⟨by omega, by omega⟩
          · simp
        · have hbz : b = 0 := by omega
          subst hbz; simp
      rw [ht1, ht2]
      by_cases hba : b = a <;> by_cases hba1 : b = a + 1 <;> by_cases heven : 2 * (a + 1) = s
      · omega
      · omega
      · subst hba; simp [heven]
      · subst hba; simp [heven]
      · subst hba1; have hsb_eq : s - (a + 1) = a + 1 := by omega
        simp [heven, hsb_eq]; ring
      · subst hba1; simp [heven]
      · simp [hba, hba1, heven]
      · simp [hba, hba1, heven]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hzero
    have hs1_eq : ∑ b ∈ Finset.range (s / 2 + 1),
        (if b = a then c a * (((s - a : ℕ) : K) * ((m : K) - ((s - a : ℕ) : K) + 1)) else 0) =
        c a * (((s - a : ℕ) : K) * ((m : K) - ((s - a : ℕ) : K) + 1)) := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hs2_eq : ∑ b ∈ Finset.range (s / 2 + 1),
        (if b = a + 1 then
          (if 2 * (a + 1) = s then (2 : K) else 1) *
            c (a + 1) * (((a + 1 : ℕ) : K) * ((m : K) - ((a + 1 : ℕ) : K) + 1))
        else 0) =
        if a + 1 ≤ s / 2 then
          (if 2 * (a + 1) = s then (2 : K) else 1) *
            c (a + 1) * (((a + 1 : ℕ) : K) * ((m : K) - ((a + 1 : ℕ) : K) + 1))
        else 0 := by
      rw [Finset.sum_ite_eq']
      by_cases hle : a + 1 ≤ s / 2
      · rw [ite_eq_left (Finset.mem_range.mpr (by omega)), ite_eq_left hle]
      · rw [ite_eq_right (by rw [Finset.mem_range]; omega), ite_eq_right hle]
    rw [hs1_eq, hs2_eq] at hzero
    exact hzero
  have hnz : ∀ t : ℕ, 1 ≤ t → t ≤ m → ((t : K) * ((m : K) - (t : K) + 1)) ≠ 0 := fun t ht1 htm ↦ by
    have hcast : (m : K) - (t : K) + 1 = ((m - t + 1 : ℕ) : K) := by
      rw [Nat.cast_add, Nat.cast_sub htm, Nat.cast_one]
    rw [hcast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rcases h0 with hc0 | ⟨l, rfl⟩
  · intro b hb
    induction b with
    | zero => exact hc0
    | succ b ih =>
      have hrec := hcoeff_eval b (by omega)
      rw [ih (by omega), zero_mul, zero_add, ite_eq_left hb] at hrec
      have hfac1 : (if 2 * (b + 1) = s then (2 : K) else 1) ≠ 0 := by split_ifs <;> norm_num
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hrec).resolve_right
        (hnz (b + 1) (by omega) (by omega)))).resolve_left hfac1
  · have hdesc : ∀ d : ℕ, d ≤ l → c (l - d) = 0 := fun d ↦ by
      induction d with
      | zero =>
        intro _; rw [Nat.sub_zero]
        have hrec := hcoeff_eval l le_rfl
        rw [ite_eq_right (by omega : ¬ l + 1 ≤ (2 * l + 1) / 2), add_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_right (hnz (2 * l + 1 - l) (by omega) (by omega))
      | succ d ih =>
        intro hd
        have hrec := hcoeff_eval (l - (d + 1)) (by omega)
        rw [ite_eq_left (by omega : l - (d + 1) + 1 ≤ (2 * l + 1) / 2),
          show l - (d + 1) + 1 = l - d by omega, ih (by omega), mul_zero, zero_mul, add_zero]
          at hrec
        exact (mul_eq_zero.mp hrec).resolve_right
          (hnz (2 * l + 1 - (l - (d + 1))) (by omega) (by omega))
    intro b hb
    simpa [Nat.sub_sub_self (by omega : b ≤ l)] using hdesc (l - b) (by omega)

private lemma quad_ker_high_weight_eq_zero {m s : ℕ} (hsm : m < s) (K : Type*)
    [Field K] [CharZero K] {q : MvPolynomial (Fin (m + 1)) K}
    (hq2 : q ∈ homogeneousSubmodule (Fin (m + 1)) K 2)
    (hqw : ∀ d ∈ q.support, polyWeight d = s) (hqM : sl2PolyM m K q = 0) : q = 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · ext d; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; by_contra hne
    have hw := hqw d (mem_support_iff.mpr hne)
    have hle := polyWeight_le_two_mul (by rw [Finsupp.degree_eq_weight_one]; exact hq2 hne)
    omega
  · let t := isSl2Triple_sl2Poly m K (Nat.cast_ne_zero.mpr hmpos.ne')
    let hM : ∀ r ∈ homogeneousSubmodule (Fin (m + 1)) K 2,
        ⁅sl2PolyM m K, r⁆ ∈ homogeneousSubmodule (Fin (m + 1)) K 2 :=
      fun _ hr ↦ sl2PolyM_mem_homogeneousSubmodule m K hr
    let hN : ∀ r ∈ homogeneousSubmodule (Fin (m + 1)) K 2,
        ⁅sl2PolyN m K, r⁆ ∈ homogeneousSubmodule (Fin (m + 1)) K 2 :=
      fun _ hr ↦ sl2PolyN_mem_homogeneousSubmodule m K hr
    let W := t.lieSubmoduleOfStable (homogeneousSubmodule (Fin (m + 1)) K 2) hM hN
    have _ : Module.Finite K (homogeneousSubmodule (Fin (m + 1)) K 2) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (m + 1)) K 2)
    let e : W ≃ₗ[K] homogeneousSubmodule (Fin (m + 1)) K 2 :=
      LinearEquiv.ofEq W.toSubmodule (homogeneousSubmodule (Fin (m + 1)) K 2)
        (t.lieSubmoduleOfStable_toSubmodule _ hM hN)
    have _ : Module.Finite K W := Module.Finite.equiv e.symm
    have hqH : sl2PolyH m K q = ((2 * (m : K)) - 2 * (s : K)) • q := by
      conv_lhs => rw [← q.support_sum_monomial_coeff]
      conv_rhs => rw [← q.support_sum_monomial_coeff]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdeg : d.degree = 2 := by
        rw [Finsupp.degree_eq_weight_one]; exact hq2 (mem_support_iff.mp hd)
      rw [sl2PolyH_monomial, hdeg, hqw d hd]; push_cast; ring_nf
    by_contra hq0
    let v : W := ⟨q, (t.mem_lieSubmoduleOfStable _ hM hN).mpr hq2⟩
    have hv_prim : (t.isSl2Triple_restrict (K := K)).HasPrimitiveVectorWith v
        ((2 * (m : K)) - 2 * (s : K)) :=
      { ne_zero := fun h0 ↦ hq0 (congrArg Subtype.val h0)
        lie_h := Subtype.ext (by simpa [v] using hqH)
        lie_e := Subtype.ext (by simpa [v] using hqM) }
    obtain ⟨n, hn⟩ := hv_prim.exists_nat
    have hcontr : (2 * (m : ℤ) - 2 * (s : ℤ)) = (n : ℤ) := by exact_mod_cast hn
    omega

private lemma quad_ker_weight_eq_zero_of_c0_or_odd {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (K : Type*) [Field K] [CharZero K] {q : MvPolynomial (Fin (m + 1)) K}
    (hq2 : q ∈ homogeneousSubmodule (Fin (m + 1)) K 2)
    (hqw : ∀ d ∈ q.support, polyWeight d = s) (hqM : sl2PolyM m K q = 0)
    (h0 : q.coeff (quadMono m s 0) = 0 ∨ Odd s) : q = 0 := by
  have hq_form := quad_weight_form hsm K hq2 hqw
  have hMsum : sl2PolyM m K (∑ b ∈ Finset.range (s / 2 + 1),
      q.coeff (quadMono m s b) • quadVar m K s b) = 0 := by
    rw [← hq_form]; exact hqM
  have hc := sl2PolyM_quad_weight_eq_zero_imp hs1 hsm K (fun b ↦ q.coeff (quadMono m s b)) h0 hMsum
  rw [hq_form]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [hc b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)), zero_smul]

private lemma quad_ker_even_mem_span {m l : ℕ} (hlpos : 0 < l) (hlm : 2 * l ≤ m)
    (K : Type*) [Field K] [CharZero K] {r : MvPolynomial (Fin (m + 1)) K}
    (hr2 : r ∈ homogeneousSubmodule (Fin (m + 1)) K 2)
    (hrw : ∀ d ∈ r.support, polyWeight d = 2 * l) (hrM : sl2PolyM m K r = 0) :
    r ∈ Submodule.span K (Set.range (fun i : Fin (m / 2 + 1) ↦
      sl2QuadTransvectant m K (2 * (i : ℕ)))) := by
  classical
  have hdeq : quadMono m (2 * l) 0 = Finsupp.single 0 1 + Finsupp.single ⟨2 * l, by omega⟩ 1 := by
    have h1 : (⟨min 0 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (by simp)
    have h2 : (⟨min (2 * l - 0) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) =
        ⟨2 * l, by omega⟩ := Fin.ext (by simp [Nat.min_eq_left hlm])
    rw [quadMono, h1, h2]
  let d₀ := quadMono m (2 * l) 0
  have hτ_coeff : (sl2QuadTransvectant m K (2 * l)).coeff d₀ ≠ 0 := by
    dsimp [d₀]; rw [hdeq, coeff_sl2QuadTransvectant_even hlm, ite_eq_right hlpos.ne']
    have hpos : 0 < 2 * m.choose (2 * l) := Nat.mul_pos (by decide) (Nat.choose_pos hlm)
    have hcast : (2 : K) * ((m.choose (2 * l) : ℕ) : K) = ((2 * m.choose (2 * l) : ℕ) : K) := by
      push_cast; rfl
    rw [hcast]; exact Nat.cast_ne_zero.mpr hpos.ne'
  let α : K := r.coeff d₀ / (sl2QuadTransvectant m K (2 * l)).coeff d₀
  let q := r - α • sl2QuadTransvectant m K (2 * l)
  have hq2 : q ∈ homogeneousSubmodule (Fin (m + 1)) K 2 :=
    (homogeneousSubmodule (Fin (m + 1)) K 2).sub_mem hr2
      ((homogeneousSubmodule (Fin (m + 1)) K 2).smul_mem _
        (sl2QuadTransvectant_mem_homogeneousSubmodule (2 * l)))
  have hqM : sl2PolyM m K q = 0 := by
    dsimp [q]; rw [map_sub, Derivation.map_smul, hrM, sl2PolyM_sl2QuadTransvectant hlm, smul_zero,
      sub_zero]
  have hq_weight : ∀ d ∈ q.support, polyWeight d = 2 * l := fun d hd ↦ by
    rw [mem_support_iff] at hd
    have h1 : d ∈ r.support ∨ d ∈ (sl2QuadTransvectant m K (2 * l)).support := by
      by_contra hnot; push Not at hnot; apply hd
      simp only [q, coeff_sub, coeff_smul, smul_eq_mul,
        notMem_support_iff.mp hnot.1, notMem_support_iff.mp hnot.2, mul_zero, sub_zero]
    rcases h1 with h1 | h1
    · exact hrw d h1
    · rw [sl2QuadTransvectant_eq_sum hlm] at h1
      obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset support_sum h1)
      rw [Finset.mem_range] at hj
      have hmin : min j m = j := Nat.min_eq_left (by omega)
      rw [X, X, monomial_mul_monomial, one_mul, smul_monomial, smul_monomial,
        support_monomial] at hj'
      split_ifs at hj'
      · simp at hj'
      · rw [Finset.mem_singleton] at hj'; subst hj'
        rw [polyWeight_add, polyWeight_single, polyWeight_single]; simp [hmin]; omega
  have hq_c0 : q.coeff d₀ = 0 := by
    have hsub : q.coeff d₀ = r.coeff d₀ - α * (sl2QuadTransvectant m K (2 * l)).coeff d₀ := by
      simp only [q, coeff_sub, coeff_smul, smul_eq_mul]
    rw [hsub]; dsimp [α]; rw [div_mul_cancel₀ _ hτ_coeff, sub_self]
  have hq_zero : q = 0 :=
    quad_ker_weight_eq_zero_of_c0_or_odd (by omega : 1 ≤ 2 * l) hlm K hq2 hq_weight hqM
      (Or.inl hq_c0)
  rw [sub_eq_zero.mp hq_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, by omega⟩, by simp⟩)

/-- Over any field `K` of characteristic zero, the even quadratic transvectants
`sl2QuadTransvectant m K (2 * l)` (`l < m / 2 + 1`) span the quadratic kernel
`(homogeneousSubmodule (Fin (m + 1)) K 2) ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap`. -/
theorem span_sl2QuadTransvectant_eq (m : ℕ) (K : Type*) [Field K] [CharZero K] :
    Submodule.span K (Set.range (fun l : Fin (m / 2 + 1) ↦ sl2QuadTransvectant m K (2 * (l : ℕ)))) =
      homogeneousSubmodule (Fin (m + 1)) K 2 ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
    exact ⟨sl2QuadTransvectant_mem_homogeneousSubmodule (2 * (l : ℕ)),
      LinearMap.mem_ker.mpr (sl2PolyM_sl2QuadTransvectant (by omega))⟩
  · intro p ⟨hp2, hpM⟩
    have hpM' : sl2PolyM m K p = 0 := LinearMap.mem_ker.mp hpM
    let pW : ℕ → MvPolynomial (Fin (m + 1)) K := fun s ↦
      ∑ d ∈ p.support with polyWeight d = s, monomial d (p.coeff d)
    have hp_decomp : p = ∑ s ∈ Finset.range (2 * m + 1), pW s := by
      rw [← p.support_sum_monomial_coeff]; symm
      refine Finset.sum_fiberwise_of_maps_to (g := polyWeight) (t := Finset.range (2 * m + 1))
        (fun d hd ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (polyWeight_le_two_mul ?_)))
        (fun d ↦ monomial d (p.coeff d))
      rw [Finsupp.degree_eq_weight_one]; exact hp2 (mem_support_iff.mp hd)
    have hpW_hom : ∀ s, pW s ∈ homogeneousSubmodule (Fin (m + 1)) K 2 := fun s ↦
      (homogeneousSubmodule (Fin (m + 1)) K 2).sum_mem fun d hd ↦ isHomogeneous_monomial _ <| by
        rw [Finsupp.degree_eq_weight_one]
        exact hp2 (mem_support_iff.mp (Finset.mem_filter.mp hd).1)
    have hpW_weight : ∀ s, ∀ d ∈ (pW s).support, polyWeight d = s := fun s d hd ↦ by
      obtain ⟨d', hd', hd''⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset support_sum hd)
      rw [Finset.mem_filter] at hd'; rw [support_monomial] at hd''
      split_ifs at hd''
      · simp at hd''
      · rw [Finset.mem_singleton] at hd''; exact hd'' ▸ hd'.2
    have hcoeff_M_zero : ∀ s d', polyWeight d' + 1 ≠ s → (sl2PolyM m K (pW s)).coeff d' = 0 := by
      intro s d' hdw; by_contra hne
      dsimp [pW] at hne; rw [map_sum, coeff_sum] at hne
      obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_filter] at hd
      have hw := sl2PolyM_monomial_coeff_ne_zero K hcd; omega
    have hpW_M : ∀ s ∈ Finset.range (2 * m + 1), sl2PolyM m K (pW s) = 0 := fun s hs ↦ by
      rw [Finset.mem_range] at hs
      ext d'; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hdw : polyWeight d' + 1 = s
      · have htot := congrArg (fun q : MvPolynomial (Fin (m + 1)) K ↦ q.coeff d') hpM'
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at htot
        conv_lhs at htot => rw [hp_decomp, map_sum, coeff_sum]
        rw [← htot, Finset.sum_eq_single s]
        · intro s' _ hs'; exact hcoeff_M_zero s' d' (by omega)
        · intro hns; exact absurd (Finset.mem_range.mpr hs) hns
      · exact hcoeff_M_zero s d' hdw
    rw [hp_decomp]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    by_cases hsm : m < s
    · rw [quad_ker_high_weight_eq_zero hsm K (hpW_hom s) (hpW_weight s)
        (hpW_M s (Finset.mem_range.mpr hs))]; exact Submodule.zero_mem _
    · have hsm' : s ≤ m := by omega
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · have hpW_form := quad_weight_form hsm' K (hpW_hom 0) (hpW_weight 0)
        have hmem0 : sl2QuadTransvectant m K 0 ∈ Submodule.span K
            (Set.range (fun l : Fin (m / 2 + 1) ↦ sl2QuadTransvectant m K (2 * (l : ℕ)))) :=
          Submodule.subset_span ⟨⟨0, Nat.succ_pos _⟩, by simp⟩
        have hτ0 : sl2QuadTransvectant m K 0 = quadVar m K 0 0 := by
          simp [sl2QuadTransvectant_def, quadVar]
        rw [hpW_form]; simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton]
        rw [← hτ0]; exact Submodule.smul_mem _ _ hmem0
      · rcases Nat.even_or_odd s with ⟨l, rfl⟩ | hodd
        · rw [← two_mul] at *
          exact quad_ker_even_mem_span (by omega) hsm' K (hpW_hom (2 * l)) (hpW_weight (2 * l))
            (hpW_M (2 * l) (Finset.mem_range.mpr hs))
        · rw [quad_ker_weight_eq_zero_of_c0_or_odd hs1 hsm' K (hpW_hom s) (hpW_weight s)
            (hpW_M s (Finset.mem_range.mpr hs)) (Or.inr hodd)]; exact Submodule.zero_mem _

/-- Explicit basis of the quadratic kernel
`(homogeneousSubmodule (Fin (m + 1)) K 2) ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap`
formed by the even quadratic transvectants `sl2QuadTransvectant m K (2 * l)`. -/
noncomputable def sl2QuadKernelBasis (m : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.Basis (Fin (m / 2 + 1)) K
      ↥(homogeneousSubmodule (Fin (m + 1)) K 2 ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap) :=
  Module.Basis.mk
    (v := fun l : Fin (m / 2 + 1) ↦
      ⟨sl2QuadTransvectant m K (2 * (l : ℕ)),
        sl2QuadTransvectant_mem_homogeneousSubmodule (2 * (l : ℕ)),
        LinearMap.mem_ker.mpr (sl2PolyM_sl2QuadTransvectant (by omega))⟩)
    ((linearIndependent_sl2QuadTransvectant m K).of_comp
      (homogeneousSubmodule (Fin (m + 1)) K 2 ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap).subtype)
    (by
      let S := homogeneousSubmodule (Fin (m + 1)) K 2 ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap
      intro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span K (Set.range (fun l : Fin (m / 2 + 1) ↦
          sl2QuadTransvectant m K (2 * (l : ℕ)))) := by rwa [span_sl2QuadTransvectant_eq]
      have hsub : Submodule.map S.subtype (Submodule.span K (Set.range (fun l : Fin (m / 2 + 1) ↦
          (⟨sl2QuadTransvectant m K (2 * (l : ℕ)),
            sl2QuadTransvectant_mem_homogeneousSubmodule (2 * (l : ℕ)),
            LinearMap.mem_ker.mpr (sl2PolyM_sl2QuadTransvectant (by omega))⟩ : ↥S)))) =
          Submodule.span K (Set.range (fun l : Fin (m / 2 + 1) ↦
            sl2QuadTransvectant m K (2 * (l : ℕ)))) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hsub, Submodule.mem_map] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      have hy' : y = ⟨x, hx⟩ := Subtype.ext hyx
      exact hy' ▸ hy)

/-- The `l`-th element of `sl2QuadKernelBasis m K` coerces to `sl2QuadTransvectant m K (2 * l)`. -/
@[simp]
theorem sl2QuadKernelBasis_apply (m : ℕ) (K : Type*) [Field K] [CharZero K]
    (l : Fin (m / 2 + 1)) :
    (sl2QuadKernelBasis m K l : MvPolynomial (Fin (m + 1)) K) =
      sl2QuadTransvectant m K (2 * (l : ℕ)) := by
  simp [sl2QuadKernelBasis]

/-- Over a field `K` of characteristic zero, the quadratic kernel
`homogeneousSubmodule (Fin (m + 1)) K 2 ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap`
has `K`-dimension `m / 2 + 1`. -/
theorem finrank_homogeneousSubmodule_two_inf_ker_sl2PolyM (m : ℕ) (K : Type*)
    [Field K] [CharZero K] :
    Module.finrank K
        ↥(homogeneousSubmodule (Fin (m + 1)) K 2 ⊓ LinearMap.ker (sl2PolyM m K).toLinearMap) =
      m / 2 + 1 := by
  rw [Module.finrank_eq_card_basis (sl2QuadKernelBasis m K), Fintype.card_fin]

end QuadKernelBasis

section Witnesses

/-- Concrete evaluation for `m = 1`: `τ 1 0 = X 0 ^ 2`. -/
theorem sl2QuadTransvectant_one_zero (R : Type*) [CommRing R] :
    sl2QuadTransvectant 1 R 0 = (X 0 : MvPolynomial (Fin 2) R) ^ 2 := by
  simp [sl2QuadTransvectant_def, sq]

/-- Concrete evaluation for `m = 2`: `τ 2 0 = X 0 ^ 2`. -/
theorem sl2QuadTransvectant_two_zero (R : Type*) [CommRing R] :
    sl2QuadTransvectant 2 R 0 = (X 0 : MvPolynomial (Fin 3) R) ^ 2 := by
  simp [sl2QuadTransvectant_def, sq]

/-- Concrete evaluation for `m = 2`: `τ 2 2 = 2 * X 0 * X 2 - X 1 ^ 2`. -/
theorem sl2QuadTransvectant_two_two (R : Type*) [CommRing R] :
    sl2QuadTransvectant 2 R 2 = 2 * (X 0 : MvPolynomial (Fin 3) R) * X 2 - X 1 ^ 2 := by
  rw [sl2QuadTransvectant_eq_sum (m := 2) (R := R) (k := 2) (le_refl 2),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Fin.ext_iff, sq]; ring

/-- Concrete evaluation for `m = 3`: `τ 3 2 = 6 * X 0 * X 2 - 4 * X 1 ^ 2`. -/
theorem sl2QuadTransvectant_three_two (R : Type*) [CommRing R] :
    sl2QuadTransvectant 3 R 2 = 6 * (X 0 : MvPolynomial (Fin 4) R) * X 2 - 4 * X 1 ^ 2 := by
  rw [sl2QuadTransvectant_eq_sum (m := 3) (R := R) (k := 2) (by decide),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Fin.ext_iff, sq]
  simp only [Algebra.smul_def, algebraMap_eq, map_ofNat]; ring

/-- Negative witness: `X 1` does not lie in `ker (sl2PolyM 1 ℚ)`. -/
theorem X_one_notMem_ker_sl2PolyM :
    (X 1 : MvPolynomial (Fin 2) ℚ) ∉ LinearMap.ker (sl2PolyM 1 ℚ).toLinearMap := by
  rw [LinearMap.mem_ker]; change sl2PolyM 1 ℚ (X 1) ≠ 0
  rw [sl2PolyM_X]; simp [X_ne_zero]

/-- Negative witness: the odd transvectant `sl2QuadTransvectant 2 ℚ 1` vanishes. -/
theorem sl2QuadTransvectant_two_one : sl2QuadTransvectant 2 ℚ 1 = 0 :=
  sl2QuadTransvectant_two_mul_add_one 0

/-- Positive witness: `(sl2PolyH 1 ℚ, sl2PolyM 1 ℚ, sl2PolyN 1 ℚ)` is an `IsSl2Triple`. -/
theorem isSl2Triple_sl2Poly_one_rat :
    IsSl2Triple (sl2PolyH 1 ℚ) (sl2PolyM 1 ℚ) (sl2PolyN 1 ℚ) :=
  isSl2Triple_sl2Poly 1 ℚ one_ne_zero

/-- Negative witness: for `m = 0`, the polynomial triple fails to be an `IsSl2Triple`. -/
theorem not_isSl2Triple_sl2Poly_zero_rat :
    ¬ IsSl2Triple (sl2PolyH 0 ℚ) (sl2PolyM 0 ℚ) (sl2PolyN 0 ℚ) :=
  not_isSl2Triple_sl2Poly_zero ℚ

end Witnesses

end MvPolynomial
