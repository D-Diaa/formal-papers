module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MixedSumCore
import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Sharp Mixed Multiplicative-Additive Rational Character Sum Bounds over Finite Fields

This module packages the full suite of sharp Weil-type bounds for mixed multiplicative-additive
rational character sums over an arbitrary finite field $F$ (`[Field F] [Fintype F]`):
$$
  S(\chi, \psi_1, \psi_2; u, v)
    = \sum_{x \in F^\times} \chi(u x + v x^{-1}) \psi_1(x) \psi_2(x + x^{-1})
$$
combining the Curve-RH core bounds (`PaperLib.NumberTheory.ExponentialSum.MixedSumCore`),
Weil's sharp Kloosterman bound (`PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound`), and
Gauss-sum norm identities (`TauCeti.NumberTheory.GaussSum.Basic`), together with punctured
trivial-character bounds and concrete non-vacuity/sharpness witnesses over $\mathbb{F}_5$ and
$\mathbb{F}_4$.

## Main declarations

- **General mixed rational Kloosterman-type sums (`ψ ≠ 1`, `χ ≠ 1`)**:
  - `ExponentialSum.norm_sum_addChar_kloosterman_mul_mulChar_mul_add_inv_le`
  - `ExponentialSum.norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le`
  - `ExponentialSum.norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le_four`
- **Mixed linear-phase and inverse-phase sums (`ψ₁ ≠ 1 ∨ ψ₂ ≠ 1`)**:
  - `ExponentialSum.norm_sum_addChar_linear_mul_mulChar_mul_add_inv_le`
  - `ExponentialSum.norm_sum_mulChar_mul_add_inv_le`
  - `ExponentialSum.norm_sum_addChar_inv_mul_mulChar_add_inv_le`
- **Trivial and punctured character bounds**:
  - `ExponentialSum.norm_sum_addChar_kloosterman_mul_one_add_inv_le`
  - `ExponentialSum.norm_sum_addChar_linear_mul_one_add_inv_le`
  - `ExponentialSum.norm_sum_addChar_inv_mul_one_add_inv_le`
  - `ExponentialSum.sum_one_add_inv_eq`
  - `ExponentialSum.norm_sum_addChar_linear_mul_mulChar_mul_one_add_inv_le`
- **Non-vacuity and sharpness witnesses**:
  - `ExponentialSum.nonvacuity_mixed_sum_zmod_five`
  - `ExponentialSum.nonvacuity_mixed_sum_galoisField_four`
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators

namespace ExponentialSum

/-! ### 1. Punctured roots of `X ^ 2 + 1` and trivial/Gauss-sum bounds -/

section PuncturedBounds

private lemma norm_mulChar_le_one {F : Type*} [Field F] [Finite F] (ψ : MulChar F ℂ) (x : F) :
    ‖ψ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]; norm_num
  · have hd := orderOf_mulChar_pos ψ
    have hpow : (ψ x) ^ orderOf ψ = 1 := by
      have h := congrArg (fun ξ : MulChar F ℂ ↦ ξ x) (pow_orderOf_eq_one ψ)
      rwa [MulChar.pow_apply' ψ hd.ne' x, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at h
    have hn : ‖ψ x‖ ^ orderOf ψ = 1 := by rw [← norm_pow, hpow, norm_one]
    have h1 : ‖ψ x‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne hn
      · exact (one_lt_pow₀ hgt hd.ne').ne' hn
    exact h1.le

variable {F : Type*} [Field F] [Fintype F]

private lemma card_roots_X_sq_add_one_le [DecidableEq F] :
    ((univ.erase (0 : F)).filter fun x : F ↦ x + x⁻¹ = 0).card ≤
      if ringChar F = 2 then 1 else 2 := by
  have hiff : ∀ x ∈ univ.erase (0 : F), x + x⁻¹ = 0 ↔ x ^ 2 + 1 = 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := (mem_erase.mp hx).1
    constructor
    · intro h; have := congrArg (· * x) h
      rwa [add_mul, inv_mul_cancel₀ hx0, zero_mul, ← sq] at this
    · intro h; have := congrArg (· * x⁻¹) h
      rwa [add_mul, sq, mul_assoc, mul_inv_cancel₀ hx0, mul_one, one_mul, zero_mul] at this
  by_cases hc2 : ringChar F = 2
  · rw [ite_eq_left hc2]
    have _ : CharP F 2 := hc2 ▸ ringChar.charP F
    have hsub : ((univ.erase (0 : F)).filter fun x : F ↦ x + x⁻¹ = 0) ⊆ {1} := fun x hx ↦ by
      obtain ⟨hx0, hxeq⟩ := mem_filter.mp hx
      have h2 := (hiff x hx0).mp hxeq
      have hsq : (x + 1) ^ 2 = 0 := by
        rw [add_sq, one_pow, show (2 : F) * x * 1 = 0 by
          rw [show (2 : F) = (2 : ℕ) from by norm_num, CharP.cast_eq_zero F 2, zero_mul, zero_mul],
          add_zero, h2]
      have hx1 : x + 1 = 0 := eq_zero_of_pow_eq_zero hsq
      have hneg1 : (-1 : F) = 1 := by
        have h := CharP.cast_eq_zero F 2
        rw [Nat.cast_ofNat] at h
        linear_combination -h
      exact mem_singleton.mpr (by linear_combination hx1 + hneg1)
    exact (card_le_card hsub).trans (by simp)
  · rw [ite_eq_right hc2]
    have hsub : ((univ.erase (0 : F)).filter fun x : F ↦ x + x⁻¹ = 0) ⊆
        (X ^ 2 + 1 : F[X]).roots.toFinset := fun x hx ↦ by
      obtain ⟨hx0, hxeq⟩ := mem_filter.mp hx
      rw [Multiset.mem_toFinset, mem_roots monic_X_sq_add_one.ne_zero, IsRoot.def]
      simpa using (hiff x hx0).mp hxeq
    exact (card_le_card hsub).trans <|
      (Multiset.toFinset_card_le _).trans <|
        (card_roots' _).trans (by rw [natDegree_X_sq_add_one])

private lemma sum_mul_one_add_inv_eq_sub [DecidableEq F] (g : F → ℂ) :
    (∑ x ∈ univ.erase (0 : F), g x * (1 : MulChar F ℂ) (x + x⁻¹)) =
      (∑ x ∈ univ.erase (0 : F), g x) -
        ∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0), g x := by
  rw [← sum_filter_add_sum_filter_not (univ.erase (0 : F)) (fun x : F ↦ x + x⁻¹ = 0) g]
  have h1 : (∑ x ∈ univ.erase (0 : F), g x * (1 : MulChar F ℂ) (x + x⁻¹)) =
      ∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ ¬ x + x⁻¹ = 0), g x := by
    rw [← sum_filter_add_sum_filter_not (univ.erase (0 : F)) (fun x : F ↦ x + x⁻¹ = 0)
      (fun x ↦ g x * (1 : MulChar F ℂ) (x + x⁻¹))]
    have hzero : (∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
        g x * (1 : MulChar F ℂ) (x + x⁻¹)) = 0 :=
      sum_eq_zero fun x hx ↦ by rw [(mem_filter.mp hx).2, MulChar.map_zero, mul_zero]
    rw [hzero, zero_add]
    exact sum_congr rfl fun x hx ↦ by
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_filter.mp hx).2), mul_one]
  rw [h1]; ring

private lemma sum_addChar_kloosterman_eq_kloostermanSum [DecidableEq F]
    (χ : AddChar F ℂ) (u v : F) :
    let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
    ∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) = AddChar.kloostermanSum χ u v := by
  classical
  intro _
  rw [AddChar.kloostermanSum_def]
  exact Finset.sum_nbij (fun x ↦ if hx : x = 0 then 1 else Units.mk0 x hx)
    (fun _ _ ↦ mem_coe.mpr (mem_univ _))
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      have h1 : x₁ ≠ 0 := (mem_erase.mp (mem_coe.mp hx₁)).1
      have h2 : x₂ ≠ 0 := (mem_erase.mp (mem_coe.mp hx₂)).1
      simp only [h1, h2, ↓reduceDIte] at h; exact congrArg Units.val h)
    (fun u _ ↦ ⟨(u : F), mem_coe.mpr (mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩), by
      simp [u.ne_zero]⟩)
    (fun x hx ↦ by
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      simp [hx0, Units.val_inv_eq_inv_val])

/-- **Trivial multiplicative character punctured Kloosterman bound**: for $\chi \ne 1$,
$u \in F^\times$, and any $v \in F$,
$\|\sum_{x \ne 0} \chi(u x + v x^{-1}) \mathbf{1}_{x + x^{-1} \ne 0}\| \le 2\sqrt{|F|} +
(\mathrm{char}\,F = 2 ? 1 : 2)$. -/
theorem norm_sum_addChar_kloosterman_mul_one_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {u : F} (hu : u ≠ 0) (v : F) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * (1 : MulChar F ℂ) (x + x⁻¹)‖ ≤
      2 * Real.sqrt (Fintype.card F) + (if ringChar F = 2 then 1 else 2) := by
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  rw [sum_mul_one_add_inv_eq_sub, sum_addChar_kloosterman_eq_kloostermanSum]
  have hk := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card hχ (a := u) (b := v) (Or.inl hu)
  have hpunc : ‖∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
      (χ (u * x + v * x⁻¹) : ℂ)‖ ≤ (if ringChar F = 2 then 1 else 2 : ℝ) := by
    calc _ ≤ ∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
            ‖(χ (u * x + v * x⁻¹) : ℂ)‖ := norm_sum_le _ _
      _ = (((univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0)).card : ℝ) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ norm_addChar_eq_one χ _]; simp
      _ ≤ _ := by exact_mod_cast card_roots_X_sq_add_one_le (F := F)
  exact (norm_sub_le _ _).trans (add_le_add hk hpunc)

omit [Fintype F] in
private lemma mulShift_ne_one_of_ne_zero {χ : AddChar F ℂ} (hχ : χ ≠ 1) {u : F} (hu : u ≠ 0) :
    χ.mulShift u ≠ 1 := fun h ↦ hχ <| by
  ext x
  have hx := congrArg (fun ψ : AddChar F ℂ ↦ ψ (u⁻¹ * x)) h
  simpa [AddChar.mulShift_apply, ← mul_assoc, mul_inv_cancel₀ hu] using hx

/-- **Trivial multiplicative character punctured linear-phase bound**: for $\chi \ne 1$ and
$u \ne 0$,
$\|\sum_{x \ne 0} \chi(u x) \mathbf{1}_{x + x^{-1} \ne 0}\| \le (\mathrm{char}\,F = 2 ? 2 : 3)$. -/
theorem norm_sum_addChar_linear_mul_one_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {u : F} (hu : u ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ) * (1 : MulChar F ℂ) (x + x⁻¹)‖ ≤
      if ringChar F = 2 then 2 else 3 := by
  rw [sum_mul_one_add_inv_eq_sub]
  have hsum_er : (∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ)) = -1 := by
    have htot : (∑ x : F, (χ.mulShift u x : ℂ)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (mulShift_ne_one_of_ne_zero hχ hu)
    rw [← add_sum_erase _ _ (mem_univ (0 : F)), AddChar.map_zero_eq_one] at htot
    exact eq_neg_of_add_eq_zero_right (by simpa [AddChar.mulShift_apply] using htot)
  have hpunc : ‖∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
      (χ (u * x) : ℂ)‖ ≤ (if ringChar F = 2 then 1 else 2 : ℝ) := by
    calc _ ≤ ∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
            ‖(χ (u * x) : ℂ)‖ := norm_sum_le _ _
      _ = (((univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0)).card : ℝ) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ norm_addChar_eq_one χ _]; simp
      _ ≤ _ := by exact_mod_cast card_roots_X_sq_add_one_le (F := F)
  have htri : ‖(∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ)) -
      ∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0), (χ (u * x) : ℂ)‖ ≤
      1 + (if ringChar F = 2 then 1 else 2 : ℝ) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hpunc)
    rw [hsum_er, norm_neg, norm_one]
  split_ifs at htri ⊢ <;> linarith

/-- **Trivial multiplicative character punctured inverse-phase bound**: for $\chi \ne 1$ and
$v \ne 0$,
$\|\sum_{x \ne 0} \chi(v x^{-1}) \mathbf{1}_{x + x^{-1} \ne 0}\| \le
(\mathrm{char}\,F = 2 ? 2 : 3)$. -/
theorem norm_sum_addChar_inv_mul_one_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {v : F} (hv : v ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (v * x⁻¹) : ℂ) * (1 : MulChar F ℂ) (x + x⁻¹)‖ ≤
      if ringChar F = 2 then 2 else 3 := by
  have heq : (∑ x ∈ univ.erase (0 : F), (χ (v * x⁻¹) : ℂ) * (1 : MulChar F ℂ) (x + x⁻¹)) =
      ∑ x ∈ univ.erase (0 : F), (χ (v * x) : ℂ) * (1 : MulChar F ℂ) (x + x⁻¹) :=
    Finset.sum_nbij (fun x : F ↦ x⁻¹)
      (fun x hx ↦ mem_coe.mpr
        (mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp (mem_coe.mp hx)).1, mem_univ _⟩))
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun y hy ↦ ⟨y⁻¹, mem_coe.mpr (mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp (mem_coe.mp hy)).1,
        mem_univ _⟩), inv_inv y⟩)
      (fun x _ ↦ by simp only [inv_inv, add_comm x x⁻¹])
  rw [heq]
  exact norm_sum_addChar_linear_mul_one_add_inv_le hχ hv

/-- **Exact count for trivial characters at $u = v = 0$**:
$\sum_{x \in F^\times} \mathbf{1}_{x + x^{-1} \ne 0} =
|F| - 1 - \#\{x \in F^\times : x^2 + 1 = 0\}$. -/
theorem sum_one_add_inv_eq [DecidableEq F] :
    (∑ x ∈ univ.erase (0 : F), (1 : MulChar F ℂ) (x + x⁻¹)) =
      (Fintype.card F : ℂ) - 1 -
        (((univ.erase (0 : F)).filter (fun x : F ↦ x ^ 2 + 1 = 0)).card : ℂ) := by
  have h1 := sum_mul_one_add_inv_eq_sub (F := F) (fun _ ↦ (1 : ℂ))
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ (0 : F)),
    card_univ] at h1
  rw [h1, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  congr 1; congr 1; congr 1; ext x; simp only [mem_filter]
  refine and_congr_right fun hx ↦ ?_
  have hx0 : x ≠ 0 := (mem_erase.mp hx).1
  constructor
  · intro h; have := congrArg (· * x) h
    rwa [add_mul, inv_mul_cancel₀ hx0, zero_mul, ← sq] at this
  · intro h; have := congrArg (· * x⁻¹) h
    rwa [add_mul, sq, mul_assoc, mul_inv_cancel₀ hx0, mul_one, one_mul, zero_mul] at this

/-- **Punctured Gauss-sum bound ($\psi_1 \ne 1$, $\psi_2 = 1$)**: for any $u \in F$ and
$\chi \ne 1$,
$\|\sum_{x \ne 0} \chi(u x) \psi_1(x) \mathbf{1}_{x + x^{-1} \ne 0}\| \le
(u = 0 ? 0 : \sqrt{|F|}) + (\mathrm{char}\,F = 2 ? 1 : 2)$. -/
theorem norm_sum_addChar_linear_mul_mulChar_mul_one_add_inv_le [DecidableEq F]
    {ψ₁ : MulChar F ℂ} (hψ₁ : ψ₁ ≠ 1) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (u : F) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ) * ψ₁ x * (1 : MulChar F ℂ) (x + x⁻¹)‖ ≤
      (if u = 0 then 0 else Real.sqrt (Fintype.card F)) + (if ringChar F = 2 then 1 else 2) := by
  rw [sum_mul_one_add_inv_eq_sub]
  have hpunc : ‖∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
      (χ (u * x) : ℂ) * ψ₁ x‖ ≤ (if ringChar F = 2 then 1 else 2 : ℝ) := by
    calc _ ≤ ∑ x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0),
            ‖(χ (u * x) : ℂ) * ψ₁ x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ (univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0), (1 : ℝ) :=
            sum_le_sum fun x _ ↦ by
              rw [norm_mul, norm_addChar_eq_one, one_mul]; exact norm_mulChar_le_one ψ₁ x
      _ = (((univ.erase (0 : F)).filter (fun x : F ↦ x + x⁻¹ = 0)).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_roots_X_sq_add_one_le (F := F)
  have hmain : ‖∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ) * ψ₁ x‖ ≤
      if u = 0 then 0 else Real.sqrt (Fintype.card F) := by
    by_cases hu : u = 0
    · subst hu; simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, ↓reduceIte]
      have h0 : (∑ x ∈ univ.erase (0 : F), ψ₁ x) = 0 := by
        have hg := MulChar.sum_eq_zero_of_ne_one hψ₁
        rw [← add_sum_erase _ _ (mem_univ (0 : F)), MulChar.map_zero, zero_add] at hg
        exact hg
      rw [h0, norm_zero]
    · simp only [hu, ↓reduceIte]
      have hprim : (χ.mulShift u).IsPrimitive :=
        AddChar.IsPrimitive.of_ne_one (mulShift_ne_one_of_ne_zero hχ hu)
      have heq : (∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ) * ψ₁ x) =
          gaussSum ψ₁ (χ.mulShift u) := by
        rw [gaussSum, ← add_sum_erase _ _ (mem_univ (0 : F)), MulChar.map_zero, zero_mul, zero_add]
        exact sum_congr rfl fun _ _ ↦ by rw [AddChar.mulShift_apply, mul_comm]
      rw [heq, TauCeti.norm_gaussSum hψ₁ hprim]
  exact (norm_sub_le _ _).trans (add_le_add hmain hpunc)

end PuncturedBounds

/-! ### 2. Main public theorems for mixed rational character sums -/

section PublicTheorems

variable {F : Type*} [Field F] [Fintype F]

/-- **General two-character mixed rational sum bound**: for any finite field $F$, nontrivial
additive character $\chi \ne 1$, multiplicative characters $\psi_1, \psi_2$ with $\psi_2 \ne 1$,
and $u, v \in F^\times$,
$$
  \left\|\sum_{x \in F^\times} \chi(u x + v x^{-1}) \psi_1(x) \psi_2(x + x^{-1})\right\|
    \le (\text{if } \mathrm{char}(F) = 2 \text{ then } 3 \text{ else } 4)\,\sqrt{|F|}.
$$ -/
theorem norm_sum_addChar_kloosterman_mul_mulChar_mul_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (ψ₁ : MulChar F ℂ) {ψ₂ : MulChar F ℂ} (hψ₂ : ψ₂ ≠ 1)
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹)‖ ≤
      (if ringChar F = 2 then 3 else 4) * Real.sqrt (Fintype.card F) := by
  have h := norm_sum_addChar_kloosterman_mul_mulChar_le_of_ne_one ψ₁ hψ₂ hχ hu v
  simpa [hv] using h

/-- **General mixed rational Kloosterman-type sum bound**: for any finite field $F$, nontrivial
additive character $\chi \ne 1$, nontrivial multiplicative character $\psi \ne 1$, and
$u, v \in F^\times$,
$$
  \left\|\sum_{x \in F^\times} \chi(u x + v x^{-1}) \psi(x + x^{-1})\right\|
    \le (\text{if } \mathrm{char}(F) = 2 \text{ then } 3 \text{ else } 4)\,\sqrt{|F|}.
$$ -/
theorem norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {ψ : MulChar F ℂ} (hψ : ψ ≠ 1)
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ (x + x⁻¹)‖ ≤
      (if ringChar F = 2 then 3 else 4) * Real.sqrt (Fintype.card F) := by
  have h := norm_sum_addChar_kloosterman_mul_mulChar_mul_add_inv_le hχ 1 hψ hu hv
  have heq : (∑ x ∈ univ.erase (0 : F),
        (χ (u * x + v * x⁻¹) : ℂ) * (1 : MulChar F ℂ) x * ψ (x + x⁻¹)) =
      ∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ (x + x⁻¹) :=
    sum_congr rfl fun x hx ↦ by
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1), mul_one]
  rwa [heq] at h

/-- **Uniform $4\sqrt{|F|}$ corollary** for mixed Kloosterman-type sums over arbitrary finite
fields. -/
theorem norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le_four [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {ψ : MulChar F ℂ} (hψ : ψ ≠ 1)
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x + v * x⁻¹) : ℂ) * ψ (x + x⁻¹)‖ ≤
      4 * Real.sqrt (Fintype.card F) := by
  refine (norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le hχ hψ hu hv).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  split_ifs <;> norm_num

/-- **Purely multiplicative two-character sum bound**: for any finite field $F$ and multiplicative
characters $\psi_1, \psi_2$ with $\psi_1 \ne 1 \lor \psi_2 \ne 1$,
$$
  \left\|\sum_{x \in F^\times} \psi_1(x) \psi_2(x + x^{-1})\right\|
    \le (\text{if } \mathrm{char}(F) = 2 \text{ then } 1 \text{ else } 2)\,\sqrt{|F|}.
$$ -/
theorem norm_sum_mulChar_mul_add_inv_le [DecidableEq F]
    {ψ₁ ψ₂ : MulChar F ℂ} (hψ : ψ₁ ≠ 1 ∨ ψ₂ ≠ 1) :
    ‖∑ x ∈ univ.erase (0 : F), ψ₁ x * ψ₂ (x + x⁻¹)‖ ≤
      (if ringChar F = 2 then 1 else 2) * Real.sqrt (Fintype.card F) := by
  by_cases hψ₂ : ψ₂ ≠ 1
  · simpa using norm_sum_mulChar_mul_add_inv_le_of_ne_one ψ₁ hψ₂
  · push Not at hψ₂; subst hψ₂
    have hψ₁ : ψ₁ ≠ 1 := hψ.resolve_right (not_not.mpr rfl)
    set p := ringChar F
    have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    have _ : CharP F p := ringChar.charP F
    have hχ : FiniteField.traceAddChar p F ≠ 1 := by
      have h := FiniteField.isPrimitive_traceAddChar p F (one_ne_zero : (1 : F) ≠ 0)
      rwa [AddChar.mulShift_one] at h
    have h := norm_sum_addChar_linear_mul_mulChar_mul_one_add_inv_le hψ₁ hχ 0
    simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, ↓reduceIte, zero_add] at h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
    refine h.trans ?_
    split_ifs <;> linarith

/-- **Mixed linear-phase two-character sum bound**: for any finite field $F$, nontrivial additive
character $\chi \ne 1$, $u \in F$, and multiplicative characters $\psi_1, \psi_2$ with
$\psi_1 \ne 1 \lor \psi_2 \ne 1$,
$$
  \left\|\sum_{x \in F^\times} \chi(u x) \psi_1(x) \psi_2(x + x^{-1})\right\|
    \le (\text{if } \mathrm{char}(F) = 2 \text{ then } 2 \text{ else } 3)\,\sqrt{|F|}.
$$ -/
theorem norm_sum_addChar_linear_mul_mulChar_mul_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {ψ₁ ψ₂ : MulChar F ℂ} (hψ : ψ₁ ≠ 1 ∨ ψ₂ ≠ 1) (u : F) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (u * x) : ℂ) * ψ₁ x * ψ₂ (x + x⁻¹)‖ ≤
      (if ringChar F = 2 then 2 else 3) * Real.sqrt (Fintype.card F) := by
  by_cases hu : u = 0
  · subst hu; simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
    refine (norm_sum_mulChar_mul_add_inv_le hψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    split_ifs <;> norm_num
  · by_cases hψ₂ : ψ₂ ≠ 1
    · have h := norm_sum_addChar_kloosterman_mul_mulChar_le_of_ne_one ψ₁ hψ₂ hχ hu 0
      simpa using h
    · push Not at hψ₂; subst hψ₂
      have hψ₁ : ψ₁ ≠ 1 := hψ.resolve_right (not_not.mpr rfl)
      have h := norm_sum_addChar_linear_mul_mulChar_mul_one_add_inv_le hψ₁ hχ u
      simp only [hu, ↓reduceIte] at h
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
      refine h.trans ?_
      split_ifs <;> linarith

/-- **Mixed inverse-phase rational character sum bound** (by $x \mapsto x^{-1}$ symmetry):
for any finite field $F$, $\chi \ne 1$, $\psi \ne 1$, and $v \in F$,
$$
  \left\|\sum_{x \in F^\times} \chi(v x^{-1}) \psi(x + x^{-1})\right\|
    \le (\text{if } \mathrm{char}(F) = 2 \text{ then } 2 \text{ else } 3)\,\sqrt{|F|}.
$$ -/
theorem norm_sum_addChar_inv_mul_mulChar_add_inv_le [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {ψ : MulChar F ℂ} (hψ : ψ ≠ 1) (v : F) :
    ‖∑ x ∈ univ.erase (0 : F), (χ (v * x⁻¹) : ℂ) * ψ (x + x⁻¹)‖ ≤
      (if ringChar F = 2 then 2 else 3) * Real.sqrt (Fintype.card F) := by
  have heq : (∑ x ∈ univ.erase (0 : F), (χ (v * x⁻¹) : ℂ) * ψ (x + x⁻¹)) =
      ∑ x ∈ univ.erase (0 : F), (χ (v * x) : ℂ) * (1 : MulChar F ℂ) x * ψ (x + x⁻¹) :=
    Finset.sum_nbij (fun x : F ↦ x⁻¹)
      (fun x hx ↦ mem_coe.mpr
        (mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp (mem_coe.mp hx)).1, mem_univ _⟩))
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun y hy ↦ ⟨y⁻¹, mem_coe.mpr (mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp (mem_coe.mp hy)).1,
        mem_univ _⟩), inv_inv y⟩)
      (fun x hx ↦ by
        have hx0 : x⁻¹ ≠ 0 := inv_ne_zero (mem_erase.mp hx).1
        rw [inv_inv, add_comm x x⁻¹, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0), mul_one])
  rw [heq]
  exact norm_sum_addChar_linear_mul_mulChar_mul_add_inv_le hχ (Or.inr hψ) v

end PublicTheorems

/-! ### 3. Non-vacuity and sharpness witnesses over $\mathbb{F}_5$ and $\mathbb{F}_4$ -/

section Witnesses

private def legMod5 (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

/-- **Non-vacuity witness over $\mathbb{F}_5$ (odd characteristic)**: with the Legendre character
$\psi$ on $\mathbb{Z}/5\mathbb{Z}$ and the standard additive character $\chi = e_5$, all
hypotheses hold simultaneously, the pure multiplicative sum evaluates to $-2$, and the general
mixed Kloosterman sum satisfies the $4\sqrt{5}$ bound. -/
theorem nonvacuity_mixed_sum_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (χ : AddChar (ZMod 5) ℂ) (ψ : MulChar (ZMod 5) ℂ),
      χ ≠ 1 ∧ ψ ≠ 1 ∧
      (∑ x ∈ univ.erase (0 : ZMod 5), (1 : MulChar (ZMod 5) ℂ) x * ψ (x + x⁻¹)) = -2 ∧
      ‖∑ x ∈ univ.erase (0 : ZMod 5), (χ (1 * x + 1 * x⁻¹) : ℂ) * ψ (x + x⁻¹)‖ ≤
        4 * Real.sqrt (Fintype.card (ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul5 : ∀ a b : ZMod 5, legMod5 (a * b) = legMod5 a * legMod5 b := by decide
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have hl2 : legMod5 2 = -1 := by decide
  let ψ : MulChar (ZMod 5) ℂ :=
    { toFun := fun x ↦ (legMod5 x : ℂ)
      map_one' := by simp [legMod5]
      map_mul' := fun a b ↦ by rw [hmul5 a b, Int.cast_mul]
      map_nonunit' := fun a ha ↦ by
        have h0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)
        simp [h0, legMod5] }
  have hψ : ψ ≠ 1 := fun h ↦ by
    have h2 : ψ 2 = (1 : MulChar (ZMod 5) ℂ) 2 := congrArg (fun ξ ↦ ξ 2) h
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h2ne)] at h2
    change (legMod5 2 : ℂ) = 1 at h2; rw [hl2] at h2; norm_num at h2
  have hχ : (ZMod.stdAddChar (N := 5)) ≠ 1 := by
    have h := ZMod.isPrimitive_stdAddChar 5 (one_ne_zero : (1 : ZMod 5) ≠ 0)
    rwa [AddChar.mulShift_one] at h
  have hsum_val : ∑ x ∈ univ.erase (0 : ZMod 5), legMod5 (x + x⁻¹) = -2 := by
    have her : (univ.erase (0 : ZMod 5) : Finset (ZMod 5)) = {1, 2, 3, 4} := by decide
    rw [her]
    simp only [sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
      sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
      sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))), sum_singleton]
    have h1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
    have h2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    have h3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    have h4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    rw [h1, h2, h3, h4]; decide
  refine ⟨ZMod.stdAddChar, ψ, hχ, hψ, ?_,
    norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le_four hχ hψ one_ne_zero one_ne_zero⟩
  calc ∑ x ∈ univ.erase (0 : ZMod 5), (1 : MulChar (ZMod 5) ℂ) x * ψ (x + x⁻¹)
      = ∑ x ∈ univ.erase (0 : ZMod 5), (legMod5 (x + x⁻¹) : ℂ) :=
          sum_congr rfl fun x hx ↦ by
            rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1), one_mul]; rfl
    _ = ((∑ x ∈ univ.erase (0 : ZMod 5), legMod5 (x + x⁻¹) : ℤ) : ℂ) := by push_cast; rfl
    _ = -2 := by rw [hsum_val]; norm_num

/-- **Non-vacuity witness over $\mathbb{F}_4$ (`GaloisField 2 2`, characteristic $2$)**: there
exist nontrivial $\chi : \mathbb{F}_4 \to \mathbb{C}^\times$ and
$\psi : \mathbb{F}_4^\times \to \mathbb{C}^\times$ satisfying the characteristic-$2$ bounds
$3\sqrt{4} = 6$, $2\sqrt{4} = 4$, and $1 \cdot \sqrt{4} = 2$. -/
theorem nonvacuity_mixed_sum_galoisField_four :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ := Classical.decEq (GaloisField 2 2)
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    ∃ (χ : AddChar (GaloisField 2 2) ℂ) (ψ : MulChar (GaloisField 2 2) ℂ),
      χ ≠ 1 ∧ ψ ≠ 1 ∧
      ‖∑ x ∈ univ.erase (0 : GaloisField 2 2), (χ (1 * x + 1 * x⁻¹) : ℂ) * ψ (x + x⁻¹)‖ ≤ 6 ∧
      ‖∑ x ∈ univ.erase (0 : GaloisField 2 2), (χ (1 * x) : ℂ) * ψ (x + x⁻¹)‖ ≤ 4 ∧
      ‖∑ x ∈ univ.erase (0 : GaloisField 2 2), (1 : MulChar (GaloisField 2 2) ℂ) x * ψ (x + x⁻¹)‖ ≤
        2 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set F4 := GaloisField 2 2
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by
    have h := GaloisField.card 2 2 (by norm_num); rwa [← Nat.card_eq_fintype_card]
  have hchar : ringChar F4 = 2 := ringChar.eq F4 2
  have hsqrt : Real.sqrt (Fintype.card F4) = 2 := by
    rw [hcard, Nat.cast_ofNat, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hχ : FiniteField.traceAddChar 2 F4 ≠ 1 := by
    have h := FiniteField.isPrimitive_traceAddChar 2 F4 (one_ne_zero : (1 : F4) ≠ 0)
    rwa [AddChar.mulShift_one] at h
  have hcard_mul : 1 < Nat.card (MulChar F4 ℂ) := by
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent F4ˣ) :=
      HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
    rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]; norm_num
  have _ : Nontrivial (MulChar F4 ℂ) := Finite.one_lt_card_iff_nontrivial.mp hcard_mul
  obtain ⟨ψ, hψ⟩ := exists_ne (1 : MulChar F4 ℂ)
  refine ⟨FiniteField.traceAddChar 2 F4, ψ, hχ, hψ, ?_, ?_, ?_⟩
  · have h := norm_sum_addChar_kloosterman_mul_mulChar_add_inv_le hχ hψ
      (one_ne_zero : (1 : F4) ≠ 0) (one_ne_zero : (1 : F4) ≠ 0)
    rw [hchar, ite_eq_left rfl, hsqrt] at h; linarith
  · have h := norm_sum_addChar_linear_mul_mulChar_mul_add_inv_le hχ (ψ₁ := (1 : MulChar F4 ℂ))
      (Or.inr hψ) (1 : F4)
    rw [hchar, ite_eq_left rfl, hsqrt] at h
    have heq : (∑ x ∈ univ.erase (0 : F4),
          (FiniteField.traceAddChar 2 F4 (1 * x) : ℂ) * (1 : MulChar F4 ℂ) x * ψ (x + x⁻¹)) =
        ∑ x ∈ univ.erase (0 : F4), (FiniteField.traceAddChar 2 F4 (1 * x) : ℂ) * ψ (x + x⁻¹) :=
      sum_congr rfl fun x hx ↦ by
        rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1), mul_one]
    rw [heq] at h; linarith
  · have h := norm_sum_mulChar_mul_add_inv_le (ψ₁ := (1 : MulChar F4 ℂ)) (Or.inr hψ)
    rw [hchar, ite_eq_left rfl, hsqrt] at h; linarith

end Witnesses

end ExponentialSum
