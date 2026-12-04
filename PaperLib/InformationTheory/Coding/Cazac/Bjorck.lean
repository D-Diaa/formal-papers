module

public import PaperLib.InformationTheory.Coding.Cazac.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Real.Irrational

/-!
# Björck CAZAC Sequences on `ZMod p`

For an odd prime $p$, the Björck constant-amplitude zero-autocorrelation (CAZAC) sequence
$x_p \colon \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$ is a unimodular Legendre-phase sequence
$x_p(k) = \exp(i\,\theta_p(k))$ whose phase angle $\theta_p(k)$ depends only on the Legendre
symbol $\bigl(\frac{k}{p}\bigr)$:
- when $p \equiv 1 \pmod 4$,
  $\theta_p(k) = \bigl(\frac{k}{p}\bigr) \arccos\bigl(\frac{1}{1 + \sqrt{p}}\bigr)$;
- when $p \equiv 3 \pmod 4$, $\theta_p(k) = \arccos\bigl(\frac{1 - p}{1 + p}\bigr)$ if
  $\bigl(\frac{k}{p}\bigr) = -1$ and $\theta_p(k) = 0$ otherwise.

Building on `PaperLib.InformationTheory.Coding.Cazac.Basic`, this module develops:

1. **Björck phase angles and sequences**:
   `PaperLib.ZMod.bjorckAngle` and `PaperLib.ZMod.bjorckSeq`, unit-modulus amplitude
   (`PaperLib.ZMod.norm_bjorckSeq`, `PaperLib.ZMod.isConstantAmplitude_bjorckSeq`), value at zero
   (`PaperLib.ZMod.bjorckSeq_zero`), and algebraic quadratic-character expansions
   `PaperLib.ZMod.bjorckSeq_of_mod_four_eq_one` and `PaperLib.ZMod.bjorckSeq_of_mod_four_eq_three`.
2. **Jacobsthal character sums and the CAZAC property**:
   character orthogonality `PaperLib.ZMod.quadraticChar_sum_zero` and shifted quadratic character
   sums (`PaperLib.ZMod.jacobsthal_sum_erase`), proving `PaperLib.ZMod.isCazac_bjorckSeq` for every
   odd prime $p$.
3. **Non-root-of-unity property for $p > 5$**:
   algebraic integrality and irrationality proof of `PaperLib.ZMod.not_isRootOfUnity_bjorckSeq`
   showing that non-residue entries $x_p(k)$ with $\bigl(\frac{k}{p}\bigr) = -1$ are not roots of
   unity whenever $p > 5$.
4. **Concrete length-$7$ witnesses**:
   the CAZAC witness `PaperLib.ZMod.isCazac_bjorckSeq_seven` on $\mathbb{Z}/7\mathbb{Z}$ and the
   positive-sign non-CAZAC counterexample `PaperLib.ZMod.not_isCazac_bjorckSeq_seven_posSign` using
   $\arccos(3/4)$ in place of $\arccos(-3/4)$.

## Main declarations

* `PaperLib.ZMod.bjorckAngle`, `PaperLib.ZMod.bjorckSeq`: Björck phase angle and complex CAZAC
  sequence on `ZMod p`.
* `PaperLib.ZMod.bjorckSeq_of_mod_four_eq_one`, `PaperLib.ZMod.bjorckSeq_of_mod_four_eq_three`:
  quadratic-character polynomial representations in the cases $p \equiv 1 \pmod 4$ and
  $p \equiv 3 \pmod 4$.
* `PaperLib.ZMod.quadraticChar_sum_zero`, `PaperLib.ZMod.jacobsthal_sum_erase`: character-sum
  identities on `ZMod p`.
* `PaperLib.ZMod.isCazac_bjorckSeq`: `bjorckSeq p` is CAZAC for every odd prime $p$.
* `PaperLib.ZMod.not_isRootOfUnity_bjorckSeq`: for prime $p > 5$ and $\bigl(\frac{k}{p}\bigr) = -1$,
  `(bjorckSeq p k) ^ m ≠ 1` for all $m > 0$.
* `PaperLib.ZMod.isCazac_bjorckSeq_seven`, `PaperLib.ZMod.not_isCazac_bjorckSeq_seven_posSign`:
  concrete length-$7$ witnesses.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Private Trigonometric and Arithmetic Helpers -/

section PrivateHelpers

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma exp_I_mul_add_inv (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by
    push_cast; ring, exp_I_mul_ofReal, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma legendreSym_val_eq_quadraticChar (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    legendreSym p (k.val : ℤ) = quadraticChar (ZMod p) k := by
  rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma odd_prime_mod_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h
    · exact absurd rfl hp
    · exact h
  omega

private lemma quadraticChar_sq_eq_one_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ≠ 0) : (quadraticChar (ZMod p) x : ℂ) ^ 2 = 1 := by
  exact_mod_cast quadraticChar_sq_one hx

private lemma one_div_one_add_sqrt_mem_Icc (p : ℕ) :
    -1 ≤ (1 : ℝ) / (1 + Real.sqrt p) ∧ (1 : ℝ) / (1 + Real.sqrt p) ≤ 1 := by
  have hsq : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hden : 0 < 1 + Real.sqrt p := by linarith
  refine ⟨?_, ?_⟩
  · exact le_trans (by norm_num) (div_nonneg zero_le_one hden.le)
  · rw [div_le_one hden]
    linarith

private lemma one_sub_div_one_add_mem_Icc (p : ℕ) :
    -1 ≤ (1 - (p : ℝ)) / (1 + (p : ℝ)) ∧ (1 - (p : ℝ)) / (1 + (p : ℝ)) ≤ 1 := by
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hden : 0 < 1 + (p : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_one hden]
    linarith

end PrivateHelpers

/-! ### Björck Phase Angles and Sequences -/

section DefinitionAndBasic

/-- Phase angle $\theta_p(k) \in \mathbb{R}$ of the Björck sequence of prime length $p$ at index
`k : ZMod p`:
$\theta_p(k) = \bigl(\frac{k}{p}\bigr) \arccos\bigl((1 + \sqrt{p})^{-1}\bigr)$ when
$p \equiv 1 \pmod 4$, and $\theta_p(k) = \arccos\bigl(\frac{1 - p}{1 + p}\bigr)$ if
$\bigl(\frac{k}{p}\bigr) = -1$ and $0$ otherwise when $p \not\equiv 1 \pmod 4$. -/
noncomputable def bjorckAngle (p : ℕ) [Fact p.Prime] (k : ZMod p) : ℝ :=
  if p % 4 = 1 then
    (legendreSym p (k.val : ℤ) : ℝ) * Real.arccos (1 / (1 + Real.sqrt p))
  else if legendreSym p (k.val : ℤ) = -1 then
    Real.arccos ((1 - (p : ℝ)) / (1 + (p : ℝ)))
  else
    0

/-- Definitional unfolding equation for `PaperLib.ZMod.bjorckAngle`. -/
theorem bjorckAngle_def (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    bjorckAngle p k =
      if p % 4 = 1 then
        (legendreSym p (k.val : ℤ) : ℝ) * Real.arccos (1 / (1 + Real.sqrt p))
      else if legendreSym p (k.val : ℤ) = -1 then
        Real.arccos ((1 - (p : ℝ)) / (1 + (p : ℝ)))
      else
        0 := by
  rfl

/-- Björck unimodular sequence $x_p(k) = \exp(i\,\theta_p(k))$ on `ZMod p` for a prime $p$. -/
noncomputable def bjorckSeq (p : ℕ) [Fact p.Prime] (k : ZMod p) : ℂ :=
  Complex.exp (Complex.I * (bjorckAngle p k : ℂ))

/-- Function-level definitional formula for `PaperLib.ZMod.bjorckSeq`. -/
theorem bjorckSeq_def (p : ℕ) [Fact p.Prime] :
    bjorckSeq p = fun k : ZMod p ↦ Complex.exp (Complex.I * (bjorckAngle p k : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.bjorckSeq`. -/
@[grind =]
theorem bjorckSeq_apply (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    bjorckSeq p k = Complex.exp (Complex.I * (bjorckAngle p k : ℂ)) := by
  rfl

/-- At index `0`, `PaperLib.ZMod.bjorckSeq` evaluates to `1`. -/
@[simp]
theorem bjorckSeq_zero (p : ℕ) [Fact p.Prime] :
    bjorckSeq p 0 = 1 := by
  rw [bjorckSeq_apply, bjorckAngle_def]
  have hval : ((0 : ZMod p).val : ℤ) = 0 := by simp
  rw [hval, legendreSym.at_zero]
  split_ifs with h1 h2
  · simp
  · norm_num at h2
  · simp

/-- Every entry of `PaperLib.ZMod.bjorckSeq` has unit complex modulus. -/
@[simp]
theorem norm_bjorckSeq (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    ‖bjorckSeq p k‖ = 1 := by
  rw [bjorckSeq_apply]
  exact Complex.norm_exp_I_mul_ofReal (bjorckAngle p k)

/-- Every Björck sequence has constant unit amplitude on `ZMod p`. -/
theorem isConstantAmplitude_bjorckSeq (p : ℕ) [Fact p.Prime] :
    IsConstantAmplitude (bjorckSeq p) :=
  isConstantAmplitude_iff.mpr (norm_bjorckSeq p)

/-- Algebraic representation of `PaperLib.ZMod.bjorckSeq` in terms of `quadraticChar (ZMod p) k`
when $p \equiv 1 \pmod 4$:
$x_p(k) = 1 + (c - 1)\,\chi(k)^2 + i\,s\,\chi(k)$ where $c = (1 + \sqrt{p})^{-1}$ and
$s = \sqrt{1 - c^2}$. -/
theorem bjorckSeq_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp1 : p % 4 = 1) (k : ZMod p) :
    let c : ℝ := 1 / (1 + Real.sqrt p)
    let s : ℝ := Real.sqrt (1 - c ^ 2)
    let χ : ℤ := quadraticChar (ZMod p) k
    bjorckSeq p k = (1 : ℂ) + (c - 1) * (χ : ℂ) ^ 2 + Complex.I * s * (χ : ℂ) := by
  intro c s χ
  rw [bjorckSeq_apply, bjorckAngle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h),
    legendreSym_val_eq_quadraticChar]
  change Complex.exp (Complex.I * ((χ : ℝ) * Real.arccos c : ℝ)) = _
  have hc_mem := one_div_one_add_sqrt_mem_Icc p
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_mem.1 hc_mem.2
  have hsin : Real.sin (Real.arccos c) = s := Real.sin_arccos c
  by_cases hk : k = 0
  · have hχ : χ = 0 := by simp [χ, hk]
    rw [hχ]
    simp
  · rcases quadraticChar_dichotomy hk with h1 | hm1
    · have hχ : χ = 1 := h1
      rw [hχ]
      simp only [Int.cast_one, one_mul, one_pow, mul_one]
      rw [exp_I_mul_ofReal, hcos, hsin]
      ring
    · have hχ : χ = -1 := hm1
      rw [hχ]
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_sq, mul_one, mul_neg]
      rw [exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg, hcos, hsin]
      push_cast
      ring

/-- Algebraic representation of `PaperLib.ZMod.bjorckSeq` in terms of `quadraticChar (ZMod p) k`
when $p \equiv 3 \pmod 4$:
$x_p(k) = 1 + w\,(\chi(k)^2 - \chi(k))$ where $w = (z - 1)/2$ and
$z = \exp\bigl(i \arccos\bigl(\frac{1 - p}{1 + p}\bigr)\bigr)$. -/
theorem bjorckSeq_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (k : ZMod p) :
    let z : ℂ := Complex.exp (Complex.I * Real.arccos ((1 - (p : ℝ)) / (1 + (p : ℝ))))
    let w : ℂ := (z - 1) / 2
    let χ : ℤ := quadraticChar (ZMod p) k
    bjorckSeq p k = (1 : ℂ) + w * ((χ : ℂ) ^ 2 - (χ : ℂ)) := by
  intro z w χ
  have hp1 : p % 4 ≠ 1 := by omega
  rw [bjorckSeq_apply, bjorckAngle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
    legendreSym_val_eq_quadraticChar]
  by_cases hk : k = 0
  · have hχ : χ = 0 := by simp [χ, hk]
    have hne : legendreSym p (k.val : ℤ) ≠ -1 := by
      rw [legendreSym_val_eq_quadraticChar]
      change χ ≠ -1
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (legendreSym_val_eq_quadraticChar p k ▸ h) hne), hχ]
    simp
  · rcases quadraticChar_dichotomy hk with h1 | hm1
    · have hχ : χ = 1 := h1
      have hne : quadraticChar (ZMod p) k ≠ -1 := by
        change χ ≠ -1
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hχ]
      simp
    · have hχ : χ = -1 := hm1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hχ h), hχ]
      dsimp only [w, z]
      norm_num

end DefinitionAndBasic

/-! ### Jacobsthal Character Sums and CAZAC Verification -/

section JacobsthalAndCazac

/-- The sum of the quadratic character `quadraticChar (ZMod p)` over `ZMod p` vanishes for every
odd prime `p`. -/
theorem quadraticChar_sum_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∑ k : ZMod p, quadraticChar (ZMod p) k = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  exact _root_.quadraticChar_sum_zero hchar

/-- Shifted Jacobsthal character sum over `(univ.erase 0).erase (-d)` for `d ≠ 0` in `ZMod p`
($p$ odd prime):
$\sum_{k \neq 0, -d} \chi(k + d)\,\chi(k) = -1$. -/
theorem jacobsthal_sum_erase (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {d : ZMod p} (hd : d ≠ 0) :
    ∑ k ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d),
      quadraticChar (ZMod p) (k + d) * quadraticChar (ZMod p) k = -1 := by
  let S : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d)
  let T : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase 0).erase 1
  have hrew : ∀ k ∈ S, quadraticChar (ZMod p) (k + d) * quadraticChar (ZMod p) k =
      quadraticChar (ZMod p) (1 + d * k⁻¹) := by
    intro k hk
    have hk_ne_zero : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hmul : (k + d) * k = k ^ 2 * (1 + d * k⁻¹) := by
      field_simp [hk_ne_zero]
    rw [← map_mul, hmul, map_mul, quadraticChar_sq_one' hk_ne_zero, one_mul]
  have hbij : ∑ k ∈ S, quadraticChar (ZMod p) (1 + d * k⁻¹) =
      ∑ t ∈ T, quadraticChar (ZMod p) t := by
    refine Finset.sum_bij (fun k _ ↦ 1 + d * k⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      have hk_ne_negd : k ≠ -d := (Finset.mem_erase.mp hk).1
      have hk_ne_zero : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hne1 : 1 + d * k⁻¹ ≠ 1 := by
        intro h1
        have hdk : d * k⁻¹ = 0 := by linear_combination h1
        rcases mul_eq_zero.mp hdk with hd0 | hk0
        · exact hd hd0
        · exact inv_ne_zero hk_ne_zero hk0
      have hne0 : 1 + d * k⁻¹ ≠ 0 := by
        intro h0
        have hk_eq : k = -d := by
          calc k = k * (1 + d * k⁻¹) - d := by field_simp [hk_ne_zero]; ring
            _ = k * 0 - d := by rw [h0]
            _ = -d := by ring
        exact hk_ne_negd hk_eq
      exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have hdk : d * k₁⁻¹ = d * k₂⁻¹ := by linear_combination heq
      exact inv_injective (mul_left_cancel₀ hd hdk)
    · intro t ht
      have ht_ne_one : t ≠ 1 := (Finset.mem_erase.mp ht).1
      have ht_ne_zero : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have htm1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht_ne_one
      refine ⟨d * (t - 1)⁻¹, ?_, ?_⟩
      · have hne_negd : d * (t - 1)⁻¹ ≠ -d := by
          intro heq
          have hinv : (t - 1)⁻¹ = -1 := mul_left_cancel₀ hd (by linear_combination heq)
          have htm1_eq : t - 1 = -1 := by
            calc t - 1 = ((t - 1)⁻¹)⁻¹ := (inv_inv (t - 1)).symm
              _ = (-1 : ZMod p)⁻¹ := by rw [hinv]
              _ = -1 := by norm_num
          exact ht_ne_zero (by linear_combination htm1_eq)
        have hne_zero : d * (t - 1)⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero htm1)
        exact Finset.mem_erase.mpr ⟨hne_negd, Finset.mem_erase.mpr ⟨hne_zero, Finset.mem_univ _⟩⟩
      · field_simp [hd, htm1]
        ring
  have hall := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun t : ZMod p ↦ quadraticChar (ZMod p) t) (Finset.mem_univ (0 : ZMod p))
  have h1mem : (1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  have herase1 := Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0)
    (fun t : ZMod p ↦ quadraticChar (ZMod p) t) h1mem
  rw [quadraticChar_sum_zero p hp, quadraticChar_zero, zero_add] at hall
  rw [hall, map_one] at herase1
  rw [Finset.sum_congr rfl hrew, hbij]
  change ∑ t ∈ T, quadraticChar (ZMod p) t = -1
  linarith

private lemma sum_zmod_split_zero_neg {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    (f : ZMod p → ℂ) :
    ∑ k : ZMod p, f k =
      f 0 + f (-d) + ∑ k ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d), f k := by
  have hmem : -d ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hd, Finset.mem_univ (-d)⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0) f hmem]
  ring

private lemma quadraticChar_sum_erase_complex (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    ∑ k ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d),
      (quadraticChar (ZMod p) k : ℂ) = -(quadraticChar (ZMod p) (-d) : ℂ) := by
  have hall : ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero p hp
  rw [sum_zmod_split_zero_neg hd, quadraticChar_zero, Int.cast_zero, zero_add] at hall
  exact eq_neg_of_add_eq_zero_right hall

private lemma quadraticChar_sum_add_erase_complex (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    ∑ k ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d),
      (quadraticChar (ZMod p) (k + d) : ℂ) = -(quadraticChar (ZMod p) d : ℂ) := by
  have hshift : ∑ k : ZMod p, (quadraticChar (ZMod p) (k + d) : ℂ) =
      ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) :=
    Equiv.sum_comp (Equiv.addRight d) (fun u : ZMod p ↦ (quadraticChar (ZMod p) u : ℂ))
  have hall : ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero p hp
  rw [← hshift] at hall
  rw [sum_zmod_split_zero_neg hd (fun k ↦ (quadraticChar (ZMod p) (k + d) : ℂ)),
    zero_add, neg_add_cancel, quadraticChar_zero, Int.cast_zero, add_zero] at hall
  exact eq_neg_of_add_eq_zero_right hall

private lemma quadraticChar_neg_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp1 : p % 4 = 1) (d : ZMod p) :
    quadraticChar (ZMod p) (-d) = quadraticChar (ZMod p) d := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hneg1 : quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_one_mod_four hp1]
  rw [show -d = (-1 : ZMod p) * d by ring, map_mul, hneg1, one_mul]

private lemma quadraticChar_neg_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (d : ZMod p) :
    quadraticChar (ZMod p) (-d) = -quadraticChar (ZMod p) d := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hneg1 : quadraticChar (ZMod p) (-1 : ZMod p) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_three_mod_four hp3]
  rw [show -d = (-1 : ZMod p) * d by ring, map_mul, hneg1, neg_one_mul]

private lemma card_erase_zero_erase_neg {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    ((((Finset.univ : Finset (ZMod p)).erase 0).erase (-d)).card : ℂ) = (p : ℂ) - 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by omega
  have hmem : -d ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hd, Finset.mem_univ (-d)⟩
  have hcard : (((Finset.univ : Finset (ZMod p)).erase 0).erase (-d)).card = p - 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card]
    omega
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_ofNat]

private lemma periodicAutoCorr_bjorckSeq_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hp1 : p % 4 = 1) {d : ZMod p} (hd : d ≠ 0) :
    periodicAutoCorr (bjorckSeq p) d = 0 := by
  let S : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d)
  let χ : ZMod p → ℤ := quadraticChar (ZMod p)
  let c : ℝ := 1 / (1 + Real.sqrt p)
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hseq : ∀ m : ZMod p, bjorckSeq p m =
      (1 : ℂ) + (c - 1) * (χ m : ℂ) ^ 2 + Complex.I * s * (χ m : ℂ) :=
    bjorckSeq_of_mod_four_eq_one hp1
  have hstar : ∀ m : ZMod p, star (bjorckSeq p m) =
      (1 : ℂ) + (c - 1) * (χ m : ℂ) ^ 2 - Complex.I * s * (χ m : ℂ) := by
    intro m
    rw [hseq m]
    simp only [star_add, star_sub, star_one, star_mul, star_pow, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have hd_sq : (χ d : ℂ) ^ 2 = 1 := quadraticChar_sq_eq_one_of_ne_zero hd
  have hnd_sq : (χ (-d) : ℂ) ^ 2 = 1 := quadraticChar_sq_eq_one_of_ne_zero (neg_ne_zero.mpr hd)
  have hnegd : (χ (-d) : ℂ) = (χ d : ℂ) := by
    exact_mod_cast quadraticChar_neg_of_mod_four_eq_one hp1 d
  have h0 : bjorckSeq p 0 * star (bjorckSeq p (0 + d)) =
      (c : ℂ) - Complex.I * s * (χ d : ℂ) := by
    rw [bjorckSeq_zero, one_mul, zero_add, hstar d, hd_sq]
    ring
  have hnd : bjorckSeq p (-d) * star (bjorckSeq p (-d + d)) =
      (c : ℂ) + Complex.I * s * (χ d : ℂ) := by
    rw [neg_add_cancel, bjorckSeq_zero, star_one, mul_one, hseq (-d), hnd_sq, hnegd]
    ring
  have hS_term : ∀ k ∈ S, bjorckSeq p k * star (bjorckSeq p (k + d)) =
      (c : ℂ) ^ 2 + Complex.I * (s : ℂ) * (c : ℂ) * ((χ k : ℂ) - (χ (k + d) : ℂ)) +
        (s : ℂ) ^ 2 * ((χ (k + d) : ℂ) * (χ k : ℂ)) := by
    intro k hk
    have hk_ne_negd : k ≠ -d := (Finset.mem_erase.mp hk).1
    have hk_ne_zero : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkd_ne_zero : k + d ≠ 0 := fun h ↦ hk_ne_negd (eq_neg_of_add_eq_zero_left h)
    rw [hseq k, hstar (k + d), quadraticChar_sq_eq_one_of_ne_zero hk_ne_zero,
      quadraticChar_sq_eq_one_of_ne_zero hkd_ne_zero]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((1 : ℂ) + (c - 1) * 1 + Complex.I * s * (χ k : ℂ)) *
          ((1 : ℂ) + (c - 1) * 1 - Complex.I * s * (χ (k + d) : ℂ))
        = (c : ℂ) ^ 2 + Complex.I * (s : ℂ) * (c : ℂ) * ((χ k : ℂ) - (χ (k + d) : ℂ)) -
            Complex.I ^ 2 * (s : ℂ) ^ 2 * ((χ (k + d) : ℂ) * (χ k : ℂ)) := by ring
      _ = (c : ℂ) ^ 2 + Complex.I * (s : ℂ) * (c : ℂ) * ((χ k : ℂ) - (χ (k + d) : ℂ)) +
            (s : ℂ) ^ 2 * ((χ (k + d) : ℂ) * (χ k : ℂ)) := by rw [hI]; ring
  have hsum_χ : ∑ k ∈ S, ((χ k : ℂ) - (χ (k + d) : ℂ)) = 0 := by
    rw [Finset.sum_sub_distrib, quadraticChar_sum_erase_complex p hp hd,
      quadraticChar_sum_add_erase_complex p hp hd, hnegd, sub_self]
  have hsum_jac : ∑ k ∈ S, (χ (k + d) : ℂ) * (χ k : ℂ) = -1 := by
    exact_mod_cast jacobsthal_sum_erase p hp hd
  have hS : ∑ k ∈ S, bjorckSeq p k * star (bjorckSeq p (k + d)) =
      ((p : ℂ) - 2) * (c : ℂ) ^ 2 - (s : ℂ) ^ 2 := by
    rw [Finset.sum_congr rfl hS_term, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, card_erase_zero_erase_neg hp hd,
      ← Finset.mul_sum, hsum_χ, mul_zero, add_zero, ← Finset.mul_sum, hsum_jac]
    ring
  rw [periodicAutoCorr_eq_sum, sum_zmod_split_zero_neg hd, h0, hnd]
  change ((c : ℂ) - Complex.I * s * (χ d : ℂ)) + ((c : ℂ) + Complex.I * s * (χ d : ℂ)) +
    ∑ k ∈ S, bjorckSeq p k * star (bjorckSeq p (k + d)) = 0
  rw [hS]
  have hc_mem := one_div_one_add_sqrt_mem_Icc p
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc_mem.1, hc_mem.2]
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hc_sq)
  have hden_real : (1 : ℝ) + Real.sqrt p ≠ 0 := by positivity
  have hsqrt_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have hreal : 2 * c + ((p : ℝ) - 2) * c ^ 2 - s ^ 2 = 0 := by
    rw [hs_sq]
    dsimp only [c]
    field_simp [hden_real]
    linarith [hsqrt_sq]
  calc ((c : ℂ) - Complex.I * s * (χ d : ℂ)) + ((c : ℂ) + Complex.I * s * (χ d : ℂ)) +
        (((p : ℂ) - 2) * (c : ℂ) ^ 2 - (s : ℂ) ^ 2)
      = ((2 * c + ((p : ℝ) - 2) * c ^ 2 - s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = 0 := by rw [hreal, Complex.ofReal_zero]

private lemma periodicAutoCorr_bjorckSeq_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hp3 : p % 4 = 3) {d : ZMod p} (hd : d ≠ 0) :
    periodicAutoCorr (bjorckSeq p) d = 0 := by
  let S : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase 0).erase (-d)
  let χ : ZMod p → ℤ := quadraticChar (ZMod p)
  let r : ℝ := (1 - (p : ℝ)) / (1 + (p : ℝ))
  let z : ℂ := Complex.exp (Complex.I * Real.arccos r)
  let w : ℂ := (z - 1) / 2
  have hseq : ∀ m : ZMod p, bjorckSeq p m =
      (1 : ℂ) + w * ((χ m : ℂ) ^ 2 - (χ m : ℂ)) :=
    bjorckSeq_of_mod_four_eq_three hp3
  have hstar : ∀ m : ZMod p, star (bjorckSeq p m) =
      (1 : ℂ) + star w * ((χ m : ℂ) ^ 2 - (χ m : ℂ)) := by
    intro m
    rw [hseq m]
    simp only [star_add, star_one, star_mul, star_sub, star_pow, Complex.star_def,
      map_intCast]
    ring
  have hd_sq : (χ d : ℂ) ^ 2 = 1 := quadraticChar_sq_eq_one_of_ne_zero hd
  have hnd_sq : (χ (-d) : ℂ) ^ 2 = 1 := quadraticChar_sq_eq_one_of_ne_zero (neg_ne_zero.mpr hd)
  have hnegd : (χ (-d) : ℂ) = -(χ d : ℂ) := by
    exact_mod_cast quadraticChar_neg_of_mod_four_eq_three hp3 d
  have h0 : bjorckSeq p 0 * star (bjorckSeq p (0 + d)) =
      1 + star w * (1 - (χ d : ℂ)) := by
    rw [bjorckSeq_zero, one_mul, zero_add, hstar d, hd_sq]
  have hnd : bjorckSeq p (-d) * star (bjorckSeq p (-d + d)) =
      1 + w * (1 + (χ d : ℂ)) := by
    rw [neg_add_cancel, bjorckSeq_zero, star_one, mul_one, hseq (-d), hnd_sq, hnegd]
    ring
  have hS_term : ∀ k ∈ S, bjorckSeq p k * star (bjorckSeq p (k + d)) =
      1 + w * (1 - (χ k : ℂ)) + star w * (1 - (χ (k + d) : ℂ)) +
        (w * star w) * (1 - (χ k : ℂ) - (χ (k + d) : ℂ) + (χ (k + d) : ℂ) * (χ k : ℂ)) := by
    intro k hk
    have hk_ne_negd : k ≠ -d := (Finset.mem_erase.mp hk).1
    have hk_ne_zero : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkd_ne_zero : k + d ≠ 0 := fun h ↦ hk_ne_negd (eq_neg_of_add_eq_zero_left h)
    rw [hseq k, hstar (k + d), quadraticChar_sq_eq_one_of_ne_zero hk_ne_zero,
      quadraticChar_sq_eq_one_of_ne_zero hkd_ne_zero]
    ring
  have hsum_k : ∑ k ∈ S, (1 - (χ k : ℂ)) = (p : ℂ) - 2 - (χ d : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_erase_zero_erase_neg hp hd, quadraticChar_sum_erase_complex p hp hd, hnegd]
    ring
  have hsum_kd : ∑ k ∈ S, (1 - (χ (k + d) : ℂ)) = (p : ℂ) - 2 + (χ d : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_erase_zero_erase_neg hp hd, quadraticChar_sum_add_erase_complex p hp hd]
    ring
  have hsum_prod : ∑ k ∈ S,
      (1 - (χ k : ℂ) - (χ (k + d) : ℂ) + (χ (k + d) : ℂ) * (χ k : ℂ)) = (p : ℂ) - 3 := by
    have hjac : ∑ k ∈ S, (χ (k + d) : ℂ) * (χ k : ℂ) = -1 := by
      exact_mod_cast jacobsthal_sum_erase p hp hd
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_zero_erase_neg hp hd,
      quadraticChar_sum_erase_complex p hp hd, quadraticChar_sum_add_erase_complex p hp hd,
      hnegd, hjac]
    ring
  have hS : ∑ k ∈ S, bjorckSeq p k * star (bjorckSeq p (k + d)) =
      ((p : ℂ) - 2) + w * ((p : ℂ) - 2 - (χ d : ℂ)) +
        star w * ((p : ℂ) - 2 + (χ d : ℂ)) + (w * star w) * ((p : ℂ) - 3) := by
    rw [Finset.sum_congr rfl hS_term, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_erase_zero_erase_neg hp hd, ← Finset.mul_sum, hsum_k,
      ← Finset.mul_sum, hsum_kd, ← Finset.mul_sum, hsum_prod]
  rw [periodicAutoCorr_eq_sum, sum_zmod_split_zero_neg hd, h0, hnd]
  change (1 + star w * (1 - (χ d : ℂ))) + (1 + w * (1 + (χ d : ℂ))) +
    ∑ k ∈ S, bjorckSeq p k * star (bjorckSeq p (k + d)) = 0
  rw [hS]
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal (Real.arccos r)
  have hz_mul_star : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
    simp
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    rw [hz0, zero_mul] at hz_mul_star
    exact zero_ne_one hz_mul_star
  have hz_inv : star z = z⁻¹ := by
    apply mul_left_cancel₀ hz_ne
    rw [hz_mul_star, mul_inv_cancel₀ hz_ne]
  have hr_mem := one_sub_div_one_add_mem_Icc p
  have hz_add_star : z + star z = 2 * (r : ℂ) := by
    rw [hz_inv, exp_I_mul_add_inv, Real.cos_arccos hr_mem.1 hr_mem.2]
    dsimp only [r]
    push_cast
    rfl
  have hstar_w : star w = (star z - 1) / 2 := by
    simp only [w, star_div₀, star_sub, star_one, Complex.star_def, map_ofNat]
  have hw_sum : w + star w = (z + star z - 2) / 2 := by
    rw [hstar_w]
    dsimp only [w]
    ring
  have hw_prod : w * star w = (2 - (z + star z)) / 4 := by
    rw [hstar_w]
    dsimp only [w]
    calc ((z - 1) / 2) * ((star z - 1) / 2)
        = (z * star z - (z + star z) + 1) / 4 := by ring
      _ = (2 - (z + star z)) / 4 := by rw [hz_mul_star]; ring
  have hcomb : (1 + star w * (1 - (χ d : ℂ))) + (1 + w * (1 + (χ d : ℂ))) +
      (((p : ℂ) - 2) + w * ((p : ℂ) - 2 - (χ d : ℂ)) +
        star w * ((p : ℂ) - 2 + (χ d : ℂ)) + (w * star w) * ((p : ℂ) - 3)) =
      (p : ℂ) + ((p : ℂ) + 1) * (z + star z - 2) / 4 := by
    calc (1 + star w * (1 - (χ d : ℂ))) + (1 + w * (1 + (χ d : ℂ))) +
          (((p : ℂ) - 2) + w * ((p : ℂ) - 2 - (χ d : ℂ)) +
            star w * ((p : ℂ) - 2 + (χ d : ℂ)) + (w * star w) * ((p : ℂ) - 3))
        = (p : ℂ) + ((p : ℂ) - 1) * (w + star w) + ((p : ℂ) - 3) * (w * star w) := by ring
      _ = (p : ℂ) + ((p : ℂ) - 1) * ((z + star z - 2) / 2) +
            ((p : ℂ) - 3) * ((2 - (z + star z)) / 4) := by rw [hw_sum, hw_prod]
      _ = (p : ℂ) + ((p : ℂ) + 1) * (z + star z - 2) / 4 := by ring
  rw [hcomb, hz_add_star]
  have hp1_ne : (1 : ℂ) + (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + p ≠ 0)
  dsimp only [r]
  push_cast
  field_simp [hp1_ne]
  ring

/-- **Björck's CAZAC theorem**: for every odd prime `p`, the Björck sequence `bjorckSeq p` is a
CAZAC sequence on `ZMod p`. -/
theorem isCazac_bjorckSeq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsCazac (bjorckSeq p) := by
  refine isCazac_iff.mpr ⟨isConstantAmplitude_bjorckSeq p, isZeroAutoCorr_iff.mpr ?_⟩
  intro d hd
  rcases odd_prime_mod_four hp with hp1 | hp3
  · exact periodicAutoCorr_bjorckSeq_of_mod_four_eq_one hp hp1 hd
  · exact periodicAutoCorr_bjorckSeq_of_mod_four_eq_three hp hp3 hd

end JacobsthalAndCazac

/-! ### Non-Root-of-Unity Property for Primes `p > 5` -/

section NonRootOfUnity

private lemma isIntegral_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    IsIntegral ℤ z := by
  refine ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', ?_⟩
  simp [hz]

private lemma not_isRootOfUnity_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (hp3 : p % 4 = 3) {k : ZMod p} (hk : legendreSym p (k.val : ℤ) = -1)
    {m : ℕ} (hm : 0 < m) : (bjorckSeq p k) ^ m ≠ 1 := by
  intro hpow
  set z : ℂ := bjorckSeq p k
  have hz_int : IsIntegral ℤ z := isIntegral_of_pow_eq_one hm hpow
  have hzinv_int : IsIntegral ℤ z⁻¹ := by
    refine isIntegral_of_pow_eq_one hm ?_
    rw [inv_pow, hpow, inv_one]
  have hw_int : IsIntegral ℤ (z + z⁻¹) := hz_int.add hzinv_int
  have hp1 : p % 4 ≠ 1 := by omega
  have hang : bjorckAngle p k = Real.arccos ((1 - (p : ℝ)) / (1 + (p : ℝ))) := by
    rw [bjorckAngle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
      ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  have hr_mem := one_sub_div_one_add_mem_Icc p
  have hcos : Real.cos (bjorckAngle p k) = (1 - (p : ℝ)) / (1 + (p : ℝ)) := by
    rw [hang, Real.cos_arccos hr_mem.1 hr_mem.2]
  let t : ℕ := p / 4
  have hpt : 4 * t + 3 = p := by omega
  have ht1 : 1 ≤ t := by omega
  let q : ℚ := (-2 * (t : ℚ) - 1) / ((t : ℚ) + 1)
  have hw_eq : z + z⁻¹ = (q : ℂ) := by
    dsimp only [z, q]
    rw [bjorckSeq_apply, exp_I_mul_add_inv, hcos]
    have hp_real : (p : ℝ) = 4 * (t : ℝ) + 3 := by exact_mod_cast hpt.symm
    have hreal : 2 * ((1 - (p : ℝ)) / (1 + (p : ℝ))) =
        (-2 * (t : ℝ) - 1) / ((t : ℝ) + 1) := by
      rw [hp_real]
      have h1 : (1 : ℝ) + (4 * (t : ℝ) + 3) ≠ 0 := by positivity
      have h2 : (t : ℝ) + 1 ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_div_iff h1 h2]
      ring
    rw [hreal]
    push_cast
    rfl
  rw [hw_eq] at hw_int
  obtain ⟨n, hn⟩ := hw_int.mem_range_ratCast_iff.mp ⟨q, rfl⟩
  have hnq : (n : ℚ) = q := by
    apply Rat.cast_injective (α := ℂ)
    simpa using hn
  have hden_rat : (t : ℚ) + 1 ≠ 0 := by positivity
  have hmul_rat : ((n * ((t : ℤ) + 1) : ℤ) : ℚ) = ((-2 * (t : ℤ) - 1 : ℤ) : ℚ) := by
    push_cast
    dsimp only [q] at hnq
    field_simp [hden_rat] at hnq
    linarith
  have hmul_int : n * ((t : ℤ) + 1) = -2 * (t : ℤ) - 1 := Int.cast_injective hmul_rat
  have ht1_int : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht1
  rcases le_or_gt n (-2) with hn_le | hn_gt
  · nlinarith
  · have hn_ge : -1 ≤ n := by omega
    nlinarith

private lemma not_isRootOfUnity_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (hp1 : p % 4 = 1) {k : ZMod p} (hk : legendreSym p (k.val : ℤ) = -1)
    {m : ℕ} (hm : 0 < m) : (bjorckSeq p k) ^ m ≠ 1 := by
  intro hpow
  set z : ℂ := bjorckSeq p k
  have hz_int : IsIntegral ℤ z := isIntegral_of_pow_eq_one hm hpow
  have hzinv_int : IsIntegral ℤ z⁻¹ := by
    refine isIntegral_of_pow_eq_one hm ?_
    rw [inv_pow, hpow, inv_one]
  have hw_int : IsIntegral ℤ (z + z⁻¹) := hz_int.add hzinv_int
  have hang : bjorckAngle p k = -Real.arccos (1 / (1 + Real.sqrt p)) := by
    rw [bjorckAngle_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h), hk]
    ring
  have hc_mem := one_div_one_add_sqrt_mem_Icc p
  have hcos : Real.cos (bjorckAngle p k) = 1 / (1 + Real.sqrt p) := by
    rw [hang, Real.cos_neg, Real.cos_arccos hc_mem.1 hc_mem.2]
  let t : ℕ := p / 4
  have hpt : 4 * t + 1 = p := by omega
  have ht2 : 2 ≤ t := by omega
  let w : ℝ := (Real.sqrt p - 1) / (2 * (t : ℝ))
  have hp_real : (p : ℝ) = 4 * (t : ℝ) + 1 := by exact_mod_cast hpt.symm
  have hsqrt_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have ht_pos_real : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hden_sqrt : (1 : ℝ) + Real.sqrt p ≠ 0 := by positivity
  have hw_real_eq : 2 * Real.cos (bjorckAngle p k) = w := by
    rw [hcos]
    dsimp only [w]
    field_simp [hden_sqrt, ht_pos_real.ne']
    linarith [hsqrt_sq, hp_real]
  have hw_eq : z + z⁻¹ = (w : ℂ) := by
    dsimp only [z]
    rw [bjorckSeq_apply, exp_I_mul_add_inv, hw_real_eq]
  rw [hw_eq] at hw_int
  obtain ⟨P, hP, hPz⟩ := hw_int
  have hcomp : (algebraMap ℤ ℂ) = (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) :=
    Subsingleton.elim _ _
  have hPw : Polynomial.eval₂ (algebraMap ℤ ℝ) w P = 0 := by
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (Polynomial.eval₂ (algebraMap ℤ ℝ) w P) = algebraMap ℝ ℂ 0
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp]
    exact hPz
  let Pℚ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  let M : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (1 / (t : ℚ)) * Polynomial.X -
    Polynomial.C (1 / (t : ℚ))
  have hL_deg : (Polynomial.C (1 / (t : ℚ)) * Polynomial.X -
      Polynomial.C (1 / (t : ℚ))).degree < (Polynomial.X ^ 2 : ℚ[X]).degree := by
    have hdeg1 : (Polynomial.C (1 / (t : ℚ)) * Polynomial.X).degree ≤ 1 :=
      Polynomial.degree_C_mul_X_le _
    have hdeg0 : (Polynomial.C (1 / (t : ℚ))).degree ≤ 1 :=
      Polynomial.degree_C_le.trans (by norm_num)
    have hsub : (Polynomial.C (1 / (t : ℚ)) * Polynomial.X -
        Polynomial.C (1 / (t : ℚ))).degree ≤ 1 :=
      (Polynomial.degree_sub_le _ _).trans (max_le hdeg1 hdeg0)
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hsub (by norm_num)
  have hM_eq : M = Polynomial.X ^ 2 + (Polynomial.C (1 / (t : ℚ)) * Polynomial.X -
      Polynomial.C (1 / (t : ℚ))) := by
    dsimp only [M]
    ring
  have hM_deg : M.degree = 2 := by
    rw [hM_eq, Polynomial.degree_add_eq_left_of_degree_lt hL_deg, Polynomial.degree_X_pow]
    norm_num
  have hM : M.Monic := by
    rw [hM_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hL_deg
  let Q : ℚ[X] := Pℚ /ₘ M
  let R : ℚ[X] := Pℚ %ₘ M
  have hdiv : Q * M + R = Pℚ := by
    dsimp only [Q, R]
    rw [add_comm (Pℚ /ₘ M * M), mul_comm (Pℚ /ₘ M) M]
    exact Polynomial.modByMonic_add_div Pℚ M
  have hR_deg : R.degree < 2 := hM_deg ▸ Polynomial.degree_modByMonic_lt Pℚ hM
  have hR_le : R.degree ≤ 1 := by
    cases h : R.degree with
    | bot => simp
    | coe n =>
      simp only [h] at hR_deg
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hR_deg))
  have hR_form : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hR_le
  have hPℚ_eval : (Pℚ.map (algebraMap ℚ ℝ)).eval w = 0 := by
    have hcomp2 : (algebraMap ℤ ℝ) = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) :=
      Subsingleton.elim _ _
    dsimp only [Pℚ]
    rw [Polynomial.map_map, ← hcomp2, Polynomial.eval_map]
    exact hPw
  have hM_eval : (M.map (algebraMap ℚ ℝ)).eval w = 0 := by
    have halg : (algebraMap ℚ ℝ) (1 / (t : ℚ)) = 1 / (t : ℝ) := by simp
    dsimp only [M]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, halg]
    dsimp only [w]
    field_simp [ht_pos_real.ne']
    linarith [hsqrt_sq, hp_real]
  have hR_eval : ((R.coeff 1 : ℚ) : ℝ) * w + ((R.coeff 0 : ℚ) : ℝ) = 0 := by
    have hmap : (Q * M + R).map (algebraMap ℚ ℝ) = Pℚ.map (algebraMap ℚ ℝ) :=
      congrArg (Polynomial.map (algebraMap ℚ ℝ)) hdiv
    have hev := congrArg (Polynomial.eval w) hmap
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hM_eval, mul_zero, hPℚ_eval] at hev
    rw [zero_add] at hev
    conv_lhs at hev => rw [hR_form]
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using hev
  have hw_irr : Irrational w := by
    rintro ⟨q, hq⟩
    have hsq_rat : Real.sqrt p = ((2 * (t : ℚ) * q + 1 : ℚ) : ℝ) := by
      have hq' : (Real.sqrt p - 1) / (2 * (t : ℝ)) = (q : ℝ) := hq.symm
      push_cast
      field_simp [ht_pos_real.ne'] at hq'
      linarith
    exact (Fact.out : p.Prime).irrational_sqrt ⟨2 * (t : ℚ) * q + 1, hsq_rat.symm⟩
  have hR1 : R.coeff 1 = 0 := by
    by_contra hne
    have hne_real : ((R.coeff 1 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hq_eq : w = (((-R.coeff 0 / R.coeff 1 : ℚ)) : ℝ) := by
      push_cast
      field_simp [hne_real]
      linarith
    exact hw_irr ⟨-R.coeff 0 / R.coeff 1, hq_eq.symm⟩
  have hR0 : R.coeff 0 = 0 := by
    rw [hR1, Rat.cast_zero, zero_mul, zero_add] at hR_eval
    exact Rat.cast_eq_zero.mp hR_eval
  have hR_zero : R = 0 := by
    rw [hR_form, hR1, hR0]
    simp
  have hdvd : M ∣ P.map (algebraMap ℤ ℚ) := by
    refine ⟨Q, ?_⟩
    change Pℚ = M * Q
    rw [← hdiv, hR_zero, add_zero, mul_comm]
  obtain ⟨M', hM'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hdvd
  rw [hM.leadingCoeff, Polynomial.C_1, mul_one] at hM'
  have hcoeff1 := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hM'
  rw [Polynomial.coeff_map] at hcoeff1
  have hM_coeff1 : M.coeff 1 = 1 / (t : ℚ) := by
    dsimp only [M]
    simp
  rw [hM_coeff1] at hcoeff1
  change ((M'.coeff 1 : ℤ) : ℚ) = 1 / (t : ℚ) at hcoeff1
  have ht_pos_rat : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have hmul_rat : ((M'.coeff 1 * (t : ℤ) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [hcoeff1]
    field_simp [ht_pos_rat.ne']
  have hmul_int : M'.coeff 1 * (t : ℤ) = 1 := Int.cast_injective hmul_rat
  have ht_le_one : (t : ℤ) ≤ 1 :=
    Int.le_of_dvd zero_lt_one ⟨M'.coeff 1, by rw [mul_comm]; exact hmul_int.symm⟩
  have ht_ge_two : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht2
  omega

/-- For every prime $p > 5$, every index $k \in \mathbb{Z}/p\mathbb{Z}$ with Legendre symbol
$\bigl(\frac{k}{p}\bigr) = -1$, and every positive integer $m > 0$, the Björck entry
`bjorckSeq p k` is not an $m$-th root of unity. -/
theorem not_isRootOfUnity_bjorckSeq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hp5 : 5 < p)
    {k : ZMod p} (hk : legendreSym p (k.val : ℤ) = -1) {m : ℕ} (hm : 0 < m) :
    (bjorckSeq p k) ^ m ≠ 1 := by
  rcases odd_prime_mod_four hp with hp1 | hp3
  · exact not_isRootOfUnity_mod_four_eq_one hp5 hp1 hk hm
  · exact not_isRootOfUnity_mod_four_eq_three hp5 hp3 hk hm

end NonRootOfUnity

/-! ### Concrete Length-`7` Benchmark Witnesses -/

section Witnesses

local instance instBjorckFactNatPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The Björck sequence of length `7` on `ZMod 7` is a CAZAC sequence. -/
theorem isCazac_bjorckSeq_seven : IsCazac (bjorckSeq 7) :=
  isCazac_bjorckSeq 7 (by decide)

private lemma sum_zmod_seven (f : ZMod 7 → ℂ) :
    ∑ k : ZMod 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have huniv : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- Replacing `-3 / 4` by `+3 / 4` in the phase angle $\arccos(\pm 3/4)$ on `ZMod 7` destroys the
zero-autocorrelation property: the resulting constant-amplitude sequence has periodic
autocorrelation `6 ≠ 0` at lag `1`, hence is not CAZAC. -/
theorem not_isCazac_bjorckSeq_seven_posSign :
    ¬ IsCazac (fun k : ZMod 7 ↦
      Complex.exp (Complex.I *
        ((if legendreSym 7 (k.val : ℤ) = -1 then Real.arccos (3 / 4 : ℝ) else 0 : ℝ) : ℂ))) := by
  intro h
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have hcorr := (isZeroAutoCorr_iff.mp h.isZeroAutoCorr) 1 h10
  set x : ZMod 7 → ℂ := fun k : ZMod 7 ↦
    Complex.exp (Complex.I *
      ((if legendreSym 7 (k.val : ℤ) = -1 then Real.arccos (3 / 4 : ℝ) else 0 : ℝ) : ℂ))
  set z : ℂ := Complex.exp (Complex.I * (Real.arccos (3 / 4 : ℝ) : ℂ))
  have hx_val : ∀ k : ZMod 7, quadraticChar (ZMod 7) k ≠ -1 → x k = 1 := by
    intro k hk
    dsimp only [x]
    rw [legendreSym_val_eq_quadraticChar, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    simp
  have hx_neg : ∀ k : ZMod 7, quadraticChar (ZMod 7) k = -1 → x k = z := by
    intro k hk
    dsimp only [x, z]
    rw [legendreSym_val_eq_quadraticChar, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  have hneg1 : quadraticChar (ZMod 7) (-1 : ZMod 7) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide),
      ZMod.card, ZMod.χ₄_nat_three_mod_four rfl]
  have h2 : quadraticChar (ZMod 7) 2 = 1 := by
    rw [show (2 : ZMod 7) = 3 ^ 2 by decide, quadraticChar_sq_one' (by decide)]
  have h4 : quadraticChar (ZMod 7) 4 = 1 := by
    rw [show (4 : ZMod 7) = 2 ^ 2 by decide, quadraticChar_sq_one' (by decide)]
  have h3 : quadraticChar (ZMod 7) 3 = -1 := by
    rw [show (3 : ZMod 7) = (-1 : ZMod 7) * 4 by decide, map_mul, hneg1, h4, mul_one]
  have h5 : quadraticChar (ZMod 7) 5 = -1 := by
    rw [show (5 : ZMod 7) = (-1 : ZMod 7) * 2 by decide, map_mul, hneg1, h2, mul_one]
  have h6 : quadraticChar (ZMod 7) 6 = -1 := by
    rw [show (6 : ZMod 7) = -1 by decide, hneg1]
  have hx0 : x 0 = 1 := hx_val 0 (by rw [quadraticChar_zero]; decide)
  have hx1 : x 1 = 1 := hx_val 1 (by rw [map_one]; decide)
  have hx2 : x 2 = 1 := hx_val 2 (by rw [h2]; decide)
  have hx3 : x 3 = z := hx_neg 3 h3
  have hx4 : x 4 = 1 := hx_val 4 (by rw [h4]; decide)
  have hx5 : x 5 = z := hx_neg 5 h5
  have hx6 : x 6 = z := hx_neg 6 h6
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal (Real.arccos (3 / 4 : ℝ))
  have hz_mul_star : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
    simp
  have hz_inv : star z = z⁻¹ := by
    have hzne : z ≠ 0 := fun hz0 ↦ by
      rw [hz0, zero_mul] at hz_mul_star
      exact zero_ne_one hz_mul_star
    apply mul_left_cancel₀ hzne
    rw [hz_mul_star, mul_inv_cancel₀ hzne]
  have hz_add_star : z + star z = (3 / 2 : ℂ) := by
    rw [hz_inv, exp_I_mul_add_inv, Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  rw [periodicAutoCorr_eq_sum, sum_zmod_seven] at hcorr
  change x 0 * star (x (0 + 1)) + x 1 * star (x (1 + 1)) + x 2 * star (x (2 + 1)) +
      x 3 * star (x (3 + 1)) + x 4 * star (x (4 + 1)) + x 5 * star (x (5 + 1)) +
      x 6 * star (x (6 + 1)) = 0 at hcorr
  have e0 : (0 : ZMod 7) + 1 = 1 := by decide
  have e1 : (1 : ZMod 7) + 1 = 2 := by decide
  have e2 : (2 : ZMod 7) + 1 = 3 := by decide
  have e3 : (3 : ZMod 7) + 1 = 4 := by decide
  have e4 : (4 : ZMod 7) + 1 = 5 := by decide
  have e5 : (5 : ZMod 7) + 1 = 6 := by decide
  have e6 : (6 : ZMod 7) + 1 = 0 := by decide
  rw [e0, e1, e2, e3, e4, e5, e6, hx0, hx1, hx2, hx3, hx4, hx5, hx6, star_one] at hcorr
  have hsum6 : 1 * (1 : ℂ) + 1 * 1 + 1 * star z + z * 1 + 1 * star z + z * star z + z * 1 =
      (6 : ℂ) := by
    calc 1 * (1 : ℂ) + 1 * 1 + 1 * star z + z * 1 + 1 * star z + z * star z + z * 1
        = 2 + 2 * (z + star z) + z * star z := by ring
      _ = 2 + 2 * (3 / 2 : ℂ) + 1 := by rw [hz_add_star, hz_mul_star]
      _ = 6 := by norm_num
  rw [hsum6] at hcorr
  norm_num at hcorr

end Witnesses

end PaperLib.ZMod
