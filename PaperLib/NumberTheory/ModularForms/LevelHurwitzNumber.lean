module

public import PaperLib.NumberTheory.ModularForms.ProjLineZeros
public import TauCeti.GroupTheory.DoubleCoset.Fiber
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction
public import TauCeti.NumberTheory.HurwitzClassNumber

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Level-2, Level-4, and Level-8 Hurwitz Class-Number Reductions

This module defines the level-$N$ Hurwitz class number `ModularForm.levelHurwitzClassNumber`
($H_N^*(D)$) as the Hurwitz-weighted sum of projective modulo-$N$ quadratic zero counts
`ModularForm.projLineQuadZeros` ($\Phi_N(f)$) over `TauCeti.reducedForms D`, and proves its exact
reductions to the classical Hurwitz class number `TauCeti.hurwitzClassNumber` ($H(m)$):

* $H_N^*(D) = 0$ whenever $D \equiv 1, 2 \pmod 4$, or whenever $4 \mid N$ and
  $D \equiv 3 \pmod 8$;
* $H_2^*(m) = 2 H(m)$ for $m \equiv 7 \pmod 8$, $H_2^*(m) = 0$ for $m \equiv 3 \pmod 8$, and
  $H_2^*(4n) = H(4n) + 2 H(n)$ for $n \ge 1$;
* $H_4^*(4m) = 6 H(m)$ for all $m \ge 1$;
* $H_8^*(4m) = 4 H_2^*(m)$ for all $m \ge 1$.
-/

public section

open CongruenceSubgroup Finset Matrix Matrix.SpecialLinearGroup ModularGroup MulAction TauCeti
open scoped MatrixGroups

namespace ModularForm

/-- Level-`N` Hurwitz class number $H_N^*(D)$, defined for $D > 0$ as the Hurwitz-weighted sum of
projective modulo-`N` zero counts $\Phi_N(f)$ over `reducedForms D` (and `0` for `D = 0`). -/
@[expose]
def levelHurwitzClassNumber (N : ℕ) [NeZero N] (D : ℕ) : ℚ :=
  if D = 0 then 0 else ∑ f ∈ reducedForms D, reducedFormWeight f * (projLineQuadZeros N f : ℚ)

/-- Unfolding identity for `TauCeti.levelHurwitzClassNumber`. -/
theorem levelHurwitzClassNumber_def (N : ℕ) [NeZero N] (D : ℕ) :
    levelHurwitzClassNumber N D =
      if D = 0 then 0
      else ∑ f ∈ reducedForms D, reducedFormWeight f * (projLineQuadZeros N f : ℚ) :=
  rfl

@[simp]
theorem levelHurwitzClassNumber_zero (N : ℕ) [NeZero N] :
    levelHurwitzClassNumber N 0 = 0 := by
  rw [levelHurwitzClassNumber_def]; simp

theorem levelHurwitzClassNumber_of_ne_zero {N D : ℕ} [NeZero N] (hD : D ≠ 0) :
    levelHurwitzClassNumber N D =
      ∑ f ∈ reducedForms D, reducedFormWeight f * (projLineQuadZeros N f : ℚ) := by
  rw [levelHurwitzClassNumber_def, ite_eq_right hD]

@[simp]
theorem levelHurwitzClassNumber_eq_zero_of_mod_four {N D : ℕ} [NeZero N]
    (hD : D % 4 = 1 ∨ D % 4 = 2) :
    levelHurwitzClassNumber N D = 0 := by
  rw [levelHurwitzClassNumber_of_ne_zero (by omega),
    reducedForms_eq_empty_of_mod_four_eq_one_or_two hD, Finset.sum_empty]

private lemma sq_emod_eight (z : ℤ) :
    z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  have h : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
      z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
    (rw [sq, Int.mul_emod, h]; omega)

private lemma odd_int_sq_emod_eight {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; omega)

private lemma two_dvd_of_two_dvd_sq {b : ℤ} (h : (2 : ℤ) ∣ b ^ 2) : (2 : ℤ) ∣ b := by
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exact Int.dvd_of_emod_eq_zero hb
  · obtain ⟨k, hk⟩ := h
    have hm := congrArg (· % 2) hk
    rw [sq, Int.mul_emod, hb] at hm
    omega

private lemma zmod_two_diag_eq_one {g : SL(2, ℤ)} (hc0 : (g 1 0 : ZMod 2) = 0) :
    (g 0 0 : ZMod 2) = 1 ∧ (g 1 1 : ZMod 2) = 1 := by
  have hdet := congrArg (Int.cast : ℤ → ZMod 2) g.det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  rw [hc0, mul_zero, sub_zero] at hdet
  revert hdet
  generalize (g 0 0 : ZMod 2) = a, (g 1 1 : ZMod 2) = d
  decide +revert

private lemma not_four_dvd_quad_of_discrim_mod_eight_three {D : ℕ} (hD : D % 8 = 3)
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = -(D : ℤ)) {x y : ℤ}
    (hnot_even : ¬ ((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y))
    (hdvd4 : (4 : ℤ) ∣ f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2) : False := by
  rw [BinaryQuadraticForm.discrim_def, discrim] at hf
  obtain ⟨k, hk⟩ := hdvd4
  by_cases hy2 : (2 : ℤ) ∣ y
  · have hx_sq : x ^ 2 % 8 = 1 := odd_int_sq_emod_eight (by omega)
    have hid : (2 * f.c * y + f.b * x) ^ 2 = (-(D : ℤ)) * x ^ 2 + 16 * f.c * k := by
      linear_combination x ^ 2 * hf + 4 * f.c * hk
    have hmod8 : (2 * f.c * y + f.b * x) ^ 2 % 8 = 5 := by
      rw [hid, Int.add_emod, show 16 * f.c * k = 8 * (2 * f.c * k) by ring,
        Int.mul_emod_right, add_zero, Int.emod_emod, Int.mul_emod, hx_sq]
      omega
    rcases sq_emod_eight (2 * f.c * y + f.b * x) with h | h | h <;> omega
  · have hy_sq : y ^ 2 % 8 = 1 := odd_int_sq_emod_eight (by omega)
    have hid : (2 * f.a * x + f.b * y) ^ 2 = (-(D : ℤ)) * y ^ 2 + 16 * f.a * k := by
      linear_combination y ^ 2 * hf + 4 * f.a * hk
    have hmod8 : (2 * f.a * x + f.b * y) ^ 2 % 8 = 5 := by
      rw [hid, Int.add_emod, show 16 * f.a * k = 8 * (2 * f.a * k) by ring,
        Int.mul_emod_right, add_zero, Int.emod_emod, Int.mul_emod, hy_sq]
      omega
    rcases sq_emod_eight (2 * f.a * x + f.b * y) with h | h | h <;> omega

private lemma projLineQuadZeros_eq_zero_of_four_dvd_of_mod_eight_three {N D : ℕ} [NeZero N]
    (h4N : 4 ∣ N) (hD : D % 8 = 3) {f : BinaryQuadraticForm ℤ} (hf : f.discrim = -(D : ℤ)) :
    projLineQuadZeros N f = 0 := by
  rw [projLineQuadZeros_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro L _
  induction L using Quotient.inductionOn' with | h v =>
  rw [← ProjLineZMod.mk_def, ProjLineZMod.isQuadZero_mk]
  intro hzero
  obtain ⟨α, β, hαβ⟩ := v.2
  let x : ℤ := v.1.1.val
  let y : ℤ := v.1.2.val
  have hx_cast : (x : ZMod N) = v.1.1 := by simp [x]
  have hy_cast : (y : ZMod N) = v.1.2 := by simp [y]
  have hdvdN : (N : ℤ) ∣ f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rwa [hx_cast, hy_cast]
  have hdvd4 : (4 : ℤ) ∣ f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 :=
    (Int.natCast_dvd_natCast.mpr h4N).trans hdvdN
  have hnot_even : ¬ ((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
    rintro ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
    have hαβ_Z : (N : ℤ) ∣ (α.val : ℤ) * x + (β.val : ℤ) * y - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx_cast, hy_cast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hαβ, sub_self]
    have h2N : (2 : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr ((by decide : 2 ∣ 4).trans h4N)
    have h2_diff : (2 : ℤ) ∣ (α.val : ℤ) * x + (β.val : ℤ) * y - 1 := h2N.trans hαβ_Z
    have h2_sum : (2 : ℤ) ∣ (α.val : ℤ) * x + (β.val : ℤ) * y :=
      ⟨(α.val : ℤ) * x₀ + (β.val : ℤ) * y₀, by rw [hx₀, hy₀]; ring⟩
    have h2_one : (2 : ℤ) ∣ 1 := by
      have := dvd_sub h2_sum h2_diff; simp at this
    omega
  exact not_four_dvd_quad_of_discrim_mod_eight_three hD hf hnot_even hdvd4

/-- When `D ≡ 3 (mod 8)` and `4 ∣ N` (in particular for `N = 4` and `N = 8`), `H_N^*(D) = 0`. -/
theorem levelHurwitzClassNumber_eq_zero_of_four_dvd_of_mod_eight_three {N D : ℕ} [NeZero N]
    (h4N : 4 ∣ N) (hD : D % 8 = 3) :
    levelHurwitzClassNumber N D = 0 := by
  have hD0 : D ≠ 0 := by omega
  rw [levelHurwitzClassNumber_of_ne_zero hD0]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hf_disc := ((mem_reducedForms hD0).mp hf).1
  rw [projLineQuadZeros_eq_zero_of_four_dvd_of_mod_eight_three h4N hD hf_disc, Nat.cast_zero,
    mul_zero]

/-! ### Explicit evaluation of $H_2^*(m)$ on `reducedForms m` -/

private def mod2ZeroCount (a b c : ZMod 2) : ℕ :=
  (if a = 0 then 1 else 0) + (if c = 0 then 1 else 0) + (if a + b + c = 0 then 1 else 0)

private lemma projLineQuadZeros_two_eq_mod2ZeroCount (f : BinaryQuadraticForm ℤ) :
    projLineQuadZeros 2 f = mod2ZeroCount (f.a : ZMod 2) (f.b : ZMod 2) (f.c : ZMod 2) := by
  let p10 : ProjLineZMod 2 := ProjLineZMod.mk ⟨(1, 0), ⟨1, 0, by decide⟩⟩
  let p01 : ProjLineZMod 2 := ProjLineZMod.mk ⟨(0, 1), ⟨0, 1, by decide⟩⟩
  let p11 : ProjLineZMod 2 := ProjLineZMod.mk ⟨(1, 1), ⟨1, 0, by decide⟩⟩
  have huniv : (Finset.univ : Finset (ProjLineZMod 2)) = {p10, p01, p11} := by decide
  have h10_01 : p10 ≠ p01 := by decide
  have h10_11 : p10 ≠ p11 := by decide
  have h01_11 : p01 ≠ p11 := by decide
  have hz10 : p10.isQuadZero f ↔ (f.a : ZMod 2) = 0 := by
    simp [p10, ProjLineZMod.isQuadZero_mk]
  have hz01 : p01.isQuadZero f ↔ (f.c : ZMod 2) = 0 := by
    simp [p01, ProjLineZMod.isQuadZero_mk]
  have hz11 : p11.isQuadZero f ↔ (f.a : ZMod 2) + (f.b : ZMod 2) + (f.c : ZMod 2) = 0 := by
    simp [p11, ProjLineZMod.isQuadZero_mk]
  rw [projLineQuadZeros_def, Finset.card_filter, huniv,
    Finset.sum_insert (by simp [h10_01, h10_11]),
    Finset.sum_insert (by simp [h01_11]), Finset.sum_singleton]
  simp only [hz10, hz01, hz11, mod2ZeroCount]
  ring

private lemma intCast_zmod_two_of_odd {x : ℤ} (hx : x % 2 = 1) : (x : ZMod 2) = 1 := by
  have h : ((2 : ℕ) : ℤ) ∣ x - 1 := ⟨x / 2, by omega⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero] at h
  exact h

/-- When `m ≡ 7 (mod 8)`, every form of discriminant `-m` has `2` zeros in `ProjLineZMod 2`,
so `H_2^*(m) = 2 H(m)`. -/
theorem levelHurwitzClassNumber_two_of_mod_eight_seven {m : ℕ} (hm : m % 8 = 7) :
    levelHurwitzClassNumber 2 m = 2 * hurwitzClassNumber m := by
  have hm0 : m ≠ 0 := by omega
  rw [levelHurwitzClassNumber_of_ne_zero hm0, hurwitzClassNumber_of_ne_zero hm0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hdisc := ((mem_reducedForms hm0).mp hf).1
  rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
  have hb_odd : f.b % 2 = 1 := by
    by_contra hbe
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ f.b := Int.dvd_of_emod_eq_zero (by omega)
    have hsq : f.b ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    have h4 : (4 : ℤ) ∣ (m : ℤ) := ⟨f.a * f.c - k ^ 2, by linarith⟩
    omega
  have hb_sq : f.b ^ 2 % 8 = 1 := odd_int_sq_emod_eight hb_odd
  have hac_even : (2 : ℤ) ∣ f.a * f.c := by
    have h4ac : (4 * (f.a * f.c)) % 8 = 0 := by
      have : 4 * (f.a * f.c) = f.b ^ 2 + (m : ℤ) := by linarith
      rw [this, Int.add_emod, hb_sq]
      omega
    omega
  have hb2 : (f.b : ZMod 2) = 1 := intCast_zmod_two_of_odd hb_odd
  have hac2 : (f.a : ZMod 2) * (f.c : ZMod 2) = 0 := by
    rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hac_even
  have hcnt : mod2ZeroCount (f.a : ZMod 2) (f.b : ZMod 2) (f.c : ZMod 2) = 2 := by
    rw [hb2]
    revert hac2
    generalize (f.a : ZMod 2) = x, (f.c : ZMod 2) = z
    decide +revert
  rw [projLineQuadZeros_two_eq_mod2ZeroCount, hcnt]
  push_cast; ring

/-- When `m ≡ 3 (mod 8)`, no form of discriminant `-m` has a zero in `ProjLineZMod 2`,
so `H_2^*(m) = 0`. -/
theorem levelHurwitzClassNumber_two_of_mod_eight_three {m : ℕ} (hm : m % 8 = 3) :
    levelHurwitzClassNumber 2 m = 0 := by
  have hm0 : m ≠ 0 := by omega
  rw [levelHurwitzClassNumber_of_ne_zero hm0]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  have hdisc := ((mem_reducedForms hm0).mp hf).1
  rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
  have hb_odd : f.b % 2 = 1 := by
    by_contra hbe
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ f.b := Int.dvd_of_emod_eq_zero (by omega)
    have hsq : f.b ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    have h4 : (4 : ℤ) ∣ (m : ℤ) := ⟨f.a * f.c - k ^ 2, by linarith⟩
    omega
  have hb_sq : f.b ^ 2 % 8 = 1 := odd_int_sq_emod_eight hb_odd
  have hac_odd : ¬ (2 : ℤ) ∣ f.a * f.c := by
    rintro ⟨k, hk⟩
    have : (f.b ^ 2 + (m : ℤ)) % 8 = 0 := by
      have heq : f.b ^ 2 + (m : ℤ) = 8 * k := by linarith
      rw [heq]; omega
    rw [Int.add_emod, hb_sq] at this
    omega
  have hb2 : (f.b : ZMod 2) = 1 := intCast_zmod_two_of_odd hb_odd
  have hac2 : (f.a : ZMod 2) * (f.c : ZMod 2) ≠ 0 := by
    rw [← Int.cast_mul, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hac_odd
  have hcnt : mod2ZeroCount (f.a : ZMod 2) (f.b : ZMod 2) (f.c : ZMod 2) = 0 := by
    rw [hb2]
    revert hac2
    generalize (f.a : ZMod 2) = x, (f.c : ZMod 2) = z
    decide +revert
  rw [projLineQuadZeros_two_eq_mod2ZeroCount, hcnt, Nat.cast_zero, mul_zero]

/-- For `n ≠ 0`, `H_2^*(4 n) = H(4 n) + 2 H(n)`. -/
theorem levelHurwitzClassNumber_two_mul_four {n : ℕ} (hn : n ≠ 0) :
    levelHurwitzClassNumber 2 (4 * n) = hurwitzClassNumber (4 * n) + 2 * hurwitzClassNumber n := by
  have h4n : 4 * n ≠ 0 := by omega
  rw [levelHurwitzClassNumber_of_ne_zero h4n, hurwitzClassNumber_of_ne_zero h4n,
    hurwitzClassNumber_of_ne_zero hn]
  have hsplit : ∀ f ∈ reducedForms (4 * n),
      reducedFormWeight f * (projLineQuadZeros 2 f : ℚ) =
        reducedFormWeight f +
          if (2 : ℤ) ∣ f.a ∧ (2 : ℤ) ∣ f.b ∧ (2 : ℤ) ∣ f.c then 2 * reducedFormWeight f else 0 := by
    intro f hf
    have hdisc := ((mem_reducedForms h4n).mp hf).1
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
    have hb_even : (2 : ℤ) ∣ f.b :=
      two_dvd_of_two_dvd_sq ⟨2 * f.a * f.c - 2 * (n : ℤ), by push_cast at hdisc; linarith⟩
    have hb2 : (f.b : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd f.b 2).mpr hb_even
    have ha_iff : (2 : ℤ) ∣ f.a ↔ (f.a : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f.a 2).symm
    have hc_iff : (2 : ℤ) ∣ f.c ↔ (f.c : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f.c 2).symm
    have hcnt : mod2ZeroCount (f.a : ZMod 2) 0 (f.c : ZMod 2) =
        1 + if (f.a : ZMod 2) = 0 ∧ (f.c : ZMod 2) = 0 then 2 else 0 := by
      generalize (f.a : ZMod 2) = x, (f.c : ZMod 2) = z
      decide +revert
    rw [projLineQuadZeros_two_eq_mod2ZeroCount, hb2, hcnt]
    by_cases hac0 : (f.a : ZMod 2) = 0 ∧ (f.c : ZMod 2) = 0
    · have hdvd_all : (2 : ℤ) ∣ f.a ∧ (2 : ℤ) ∣ f.b ∧ (2 : ℤ) ∣ f.c :=
        ⟨ha_iff.mpr hac0.1, hb_even, hc_iff.mpr hac0.2⟩
      rw [ite_eq_left hac0, ite_eq_left hdvd_all]
      push_cast; ring
    · have hnot_all : ¬ ((2 : ℤ) ∣ f.a ∧ (2 : ℤ) ∣ f.b ∧ (2 : ℤ) ∣ f.c) := fun h ↦
        hac0 ⟨ha_iff.mp h.1, hc_iff.mp h.2.2⟩
      rw [ite_eq_right hac0, ite_eq_right hnot_all]
      push_cast; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.mul_sum]
  congr 1
  refine (Finset.sum_nbij' (fun h ↦ (2 : ℤ) • h)
    (fun f ↦ ⟨f.a / 2, f.b / 2, f.c / 2⟩)
    (fun h hh ↦ ?_) (fun f hf ↦ ?_) (fun h _ ↦ ?_) (fun f hf ↦ ?_) (fun h _ ↦ ?_)).symm
  · rw [Finset.mem_filter]
    rw [mem_reducedForms hn] at hh
    refine ⟨(mem_reducedForms h4n).mpr ⟨?_, (isReducedForm_smul_iff (by norm_num)).mpr hh.2⟩,
      ⟨h.a, rfl⟩, ⟨h.b, rfl⟩, ⟨h.c, rfl⟩⟩
    rw [BinaryQuadraticForm.discrim_smul', hh.1]; push_cast; ring
  · rw [Finset.mem_filter] at hf
    obtain ⟨hf_red, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩⟩ := hf
    obtain ⟨hf_disc, hf_isRed⟩ := (mem_reducedForms h4n).mp hf_red
    have hfeq : f = (2 : ℤ) • (⟨a₀, b₀, c₀⟩ : BinaryQuadraticForm ℤ) := by
      ext <;> simp [ha₀, hb₀, hc₀]
    have hdiv : (⟨f.a / 2, f.b / 2, f.c / 2⟩ : BinaryQuadraticForm ℤ) = ⟨a₀, b₀, c₀⟩ := by
      ext <;> simp [ha₀, hb₀, hc₀]
    rw [hdiv, mem_reducedForms hn]
    rw [hfeq] at hf_disc hf_isRed
    rw [BinaryQuadraticForm.discrim_smul'] at hf_disc
    rw [isReducedForm_smul_iff (by norm_num)] at hf_isRed
    refine ⟨?_, hf_isRed⟩
    push_cast at hf_disc ⊢
    omega
  · ext <;> simp [BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b',
      BinaryQuadraticForm.smul_c']
  · rw [Finset.mem_filter] at hf
    obtain ⟨_, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩⟩ := hf
    ext <;> simp [BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b',
      BinaryQuadraticForm.smul_c'] <;> omega
  · rw [reducedFormWeight_smul (by norm_num)]

/-! ### Subgroup Burnside & `doubleForm` reductions for $H_4^*(4m)$ and $H_8^*(4m)$ -/

section SubgroupBurnside

open BinaryQuadraticForm

/-- Finite-index subgroup Burnside splitting on `posDef D`: for any `H ≤ SL(2, ℤ)` of finite index
and any `H`-invariant predicate `P : posDef D → Prop`, the `2 / |Stab_H|`-weighted sum over
`H`-orbits satisfying `P` equals the sum over `f ∈ reducedForms D` of
`reducedFormWeight f * #{c : SL(2, ℤ) ⧸ H | P (c⁻¹ • f)}`. -/
private lemma finsum_subgroup_orbit_posDef {D : ℕ} [NeZero D] (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] (P : posDef D → Prop) [DecidablePred P]
    (hP : ∀ {h : SL(2, ℤ)}, h ∈ H → ∀ x : posDef D, P (h • x) ↔ P x) :
    (∑ᶠ o : orbitRel.Quotient H (posDef D),
      if Quotient.liftOn' o P (fun a b ⟨h, hh⟩ ↦ propext (by
          rw [← hh]; exact hP h.2 b)) then
        (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ)
      else 0) =
    ∑ f : reducedForms D,
      reducedFormWeight f.1 *
        (Nat.card {c : SL(2, ℤ) ⧸ H //
          Quotient.liftOn' c (fun g : SL(2, ℤ) ↦
            P (g⁻¹ • ⟨f.1, mem_posDef_of_mem_reducedForms f.2⟩))
            (fun g₁ g₂ hrel ↦ propext <| by
              have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
              have heq : g₁⁻¹ • (⟨f.1, mem_posDef_of_mem_reducedForms f.2⟩ : posDef D) =
                  (g₁⁻¹ * g₂) • (g₂⁻¹ • ⟨f.1, mem_posDef_of_mem_reducedForms f.2⟩) := by
                rw [mul_smul, smul_inv_smul]
              rw [heq]; exact hP hmem _)} : ℚ) := by
  classical
  let _ : Fintype (SL(2, ℤ) ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Finite (orbitRel.Quotient SL(2, ℤ) (posDef D)) := finite_orbitRel_quotient_posDef
  let eTopOrb : orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) (posDef D) ≃
      orbitRel.Quotient SL(2, ℤ) (posDef D) :=
    Quotient.congrRight fun _ _ ↦
      ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩, fun ⟨g, hg⟩ ↦ ⟨⟨g, Subgroup.mem_top g⟩, hg⟩⟩
  let eTop : ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤) ≃ (SL(2, ℤ) ⧸ H) :=
    { toFun := Quotient.lift (fun k : ↥(⊤ : Subgroup SL(2, ℤ)) ↦ (k.1 : SL(2, ℤ) ⧸ H))
        fun k₁ k₂ h ↦ QuotientGroup.eq.mpr
          (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (Quotient.sound h)))
      invFun := Quotient.lift (fun g : SL(2, ℤ) ↦
          ((⟨g, Subgroup.mem_top g⟩ : ↥(⊤ : Subgroup SL(2, ℤ))) :
            (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))
        fun g₁ g₂ h ↦ QuotientGroup.eq.mpr
          (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp (Quotient.sound h)))
      left_inv q := QuotientGroup.induction_on q fun _ ↦ rfl
      right_inv q := QuotientGroup.induction_on q fun _ ↦ rfl }
  let _ : Fintype ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤) := Fintype.ofEquiv _ eTop.symm
  have hfibre : ∀ x : posDef D,
      (∑ᶠ o : {o : orbitRel.Quotient H (posDef D) //
          Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (le_top : H ≤ ⊤)) o =
            Quotient.mk'' x},
        if Quotient.liftOn' o.1 P (fun a b ⟨h, hh⟩ ↦ propext (by rw [← hh]; exact hP h.2 b)) then
          (2 : ℚ) / (cardStabilizerOnOrbit o.1 : ℚ)
        else 0) =
      ((2 : ℚ) / (Nat.card (stabilizer SL(2, ℤ) x) : ℚ)) *
        (Nat.card {c : SL(2, ℤ) ⧸ H //
          Quotient.liftOn' c (fun g : SL(2, ℤ) ↦ P (g⁻¹ • x))
            (fun g₁ g₂ hrel ↦ propext <| by
              have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
              have heq : g₁⁻¹ • x = (g₁⁻¹ * g₂) • (g₂⁻¹ • x) := by rw [mul_smul, smul_inv_smul]
              rw [heq]; exact hP hmem _)} : ℚ) := by
    intro x
    let eFib := stabilizerOrbitRelQuotientEquivOrbitRelMapFiber (le_top : H ≤ ⊤) x
    let S_top := stabilizer (⊤ : Subgroup SL(2, ℤ)) x
    have hS_fin : Finite S_top := by
      have hrw_pos : ∀ f : BinaryQuadraticForm ℤ, 0 < reducedFormWeight f := fun f ↦ by
        by_cases h1 : f.b = 0 ∧ f.a = f.c
        · obtain ⟨hb, hac⟩ := h1
          have hf' : f = ⟨f.a, 0, f.a⟩ := by ext <;> simp [hb, hac]
          rw [hf', reducedFormWeight_self_zero_self]; norm_num
        · by_cases h2 : f.a = f.b ∧ f.b = f.c
          · obtain ⟨hab, hbc⟩ := h2
            have ha0 : f.a ≠ 0 := fun ha ↦ h1 ⟨by omega, by omega⟩
            have hf' : f = ⟨f.a, f.a, f.a⟩ := by ext <;> simp [hab, hbc]
            rw [hf', reducedFormWeight_self_self_self ha0]; norm_num
          · rw [reducedFormWeight_eq_one h1 h2]; norm_num
      have : Finite (stabilizer SL(2, ℤ) x) := by
        obtain ⟨γ, hγ⟩ := exists_smul_isReducedForm x
        have hpos : 0 < reducedFormWeight (γ • x).1 := hrw_pos _
        rw [reducedFormWeight_eq_two_div_card_stabilizer (γ • x) hγ] at hpos
        have hc : Nat.card (stabilizer SL(2, ℤ) (γ • x)) ≠ 0 := by
          intro h0; rw [h0] at hpos; norm_num at hpos
        rw [card_stabilizer_smul] at hc
        exact Nat.finite_of_card_ne_zero hc
      exact Finite.of_injective (fun s : S_top ↦ (⟨s.1.1, s.2⟩ : stabilizer SL(2, ℤ) x))
        fun s₁ s₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : stabilizer SL(2, ℤ) x ↦ z.1) h))
    let _ : Fintype S_top := Fintype.ofFinite S_top
    let _ : Fintype (orbitRel.Quotient S_top ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) :=
      Fintype.ofFinite _
    rw [← finsum_comp_equiv eFib, finsum_eq_sum_of_fintype]
    let Q : ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤) → Prop :=
      Quotient.lift (fun k : ↥(⊤ : Subgroup SL(2, ℤ)) ↦ P (k.1⁻¹ • x)) fun k₁ k₂ h ↦
        propext <| by
          have hmem : k₁.1⁻¹ * k₂.1 ∈ H :=
            Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (Quotient.sound h))
          have heq : k₁.1⁻¹ • x = (k₁.1⁻¹ * k₂.1) • (k₂.1⁻¹ • x) := by
            rw [mul_smul, smul_inv_smul]
          rw [heq]; exact hP hmem _
    have hS_card : Nat.card S_top = Nat.card (stabilizer SL(2, ℤ) x) :=
      Nat.card_congr
        { toFun s := ⟨s.1.1, s.2⟩
          invFun s := ⟨⟨s.1, Subgroup.mem_top s.1⟩, s.2⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    have hS_pos : 0 < Nat.card S_top := Nat.card_pos
    have hterm : ∀ z : orbitRel.Quotient S_top ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤),
        (if Quotient.liftOn' (eFib z).1 P
            (fun a b ⟨h, hh⟩ ↦ propext (by rw [← hh]; exact hP h.2 b)) then
          (2 : ℚ) / (cardStabilizerOnOrbit (eFib z).1 : ℚ)
        else 0) =
        ∑ c ∈ Finset.univ.filter (fun c ↦ (Quotient.mk'' c : orbitRel.Quotient S_top _) = z),
          if Q c then (2 : ℚ) / (Nat.card S_top : ℚ) else 0 := by
      intro z
      induction z using Quotient.inductionOn' with | h c₀ =>
      induction c₀ using QuotientGroup.induction_on with | H k₀ =>
      have heFib_mk : (eFib (Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))).1 =
          (Quotient.mk'' (k₀.1⁻¹ • x) : orbitRel.Quotient H (posDef D)) := by
        rw [stabilizerOrbitRelQuotientEquivOrbitRelMapFiber_mk, orbitOfCosetTranslate_mk]
      generalize hq : (eFib (Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))).1 = q₀
      rw [heFib_mk] at hq
      subst hq
      simp only [Quotient.liftOn'_mk'', cardStabilizerOnOrbit_mk]
      have hcard_eq : Nat.card (stabilizer H (k₀.1⁻¹ • x)) =
          Nat.card (stabilizer S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) := by
        rw [← card_stabilizer_subgroupOf (le_top : H ≤ ⊤) (k₀.1⁻¹ • x)]
        exact (card_stabilizer_coset_eq_card_stabilizer_inv_smul
          (H.subgroupOf ⊤) x k₀).symm
      have hQ_const : ∀ c,
          (Quotient.mk'' c : orbitRel.Quotient S_top _) =
            Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤) →
          (Q c ↔ P (k₀.1⁻¹ • x)) := by
        intro c hc
        obtain ⟨s, rfl⟩ := orbitRel_apply.mp (Quotient.exact' hc)
        change Q (((s.1 : ↥(⊤ : Subgroup SL(2, ℤ))) * k₀ : ↥(⊤ : Subgroup SL(2, ℤ)))) ↔ _
        dsimp [Q]
        have hsx : s.1.1⁻¹ • x = x := by
          have h1 : s.1.1 • x = x := s.2
          calc s.1.1⁻¹ • x = s.1.1⁻¹ • (s.1.1 • x) := by rw [h1]
            _ = x := inv_smul_smul _ _
        rw [_root_.mul_inv_rev, mul_smul, hsx]
      have horb_card :
          (Finset.univ.filter (fun c ↦
            (Quotient.mk'' c : orbitRel.Quotient S_top _) =
              Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))).card *
          Nat.card (stabilizer S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) =
          Nat.card S_top := by
        have hset : (Finset.univ.filter (fun c ↦
            (Quotient.mk'' c : orbitRel.Quotient S_top _) =
              Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))).card =
            Fintype.card (orbit S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun c := ⟨c.1, orbitRel_apply.mp (Quotient.exact' (Finset.mem_filter.mp c.2).2)⟩
              invFun c := ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Quotient.sound' (orbitRel_apply.mpr c.2)⟩⟩
              left_inv _ := rfl
              right_inv _ := rfl }
        rw [hset, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group S_top _
      by_cases hPx : P (k₀.1⁻¹ • x)
      · rw [ite_eq_left hPx]
        have hsum_const :
            (∑ c ∈ Finset.univ.filter (fun c ↦
                (Quotient.mk'' c : orbitRel.Quotient S_top _) =
                  Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)),
              if Q c then (2 : ℚ) / (Nat.card S_top : ℚ) else 0) =
            ((Finset.univ.filter (fun c ↦
                (Quotient.mk'' c : orbitRel.Quotient S_top _) =
                  Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))).card : ℚ) *
              ((2 : ℚ) / (Nat.card S_top : ℚ)) := by
          rw [Finset.sum_congr rfl fun c hc ↦
              ite_eq_left ((hQ_const c (Finset.mem_filter.mp hc).2).mpr hPx),
            Finset.sum_const, nsmul_eq_mul]
        rw [hsum_const, hcard_eq]
        have hstab_pos :
            0 < Nat.card (stabilizer S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) := by
          by_contra h0
          have h0' : Nat.card (stabilizer S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) =
              0 := by omega
          rw [h0', mul_zero] at horb_card
          exact hS_pos.ne horb_card
        have horbQ : ((Finset.univ.filter (fun c ↦
            (Quotient.mk'' c : orbitRel.Quotient S_top _) =
              Quotient.mk'' (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤))).card : ℚ) *
            (Nat.card (stabilizer S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) : ℚ) =
            (Nat.card S_top : ℚ) := by exact_mod_cast horb_card
        have hne1 :
            (Nat.card (stabilizer S_top (k₀ : (⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) : ℚ) ≠
              0 :=
          Nat.cast_ne_zero.mpr hstab_pos.ne'
        have hne2 : (Nat.card S_top : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
        field_simp [hne1, hne2]
        linarith [horbQ]
      · rw [ite_eq_right hPx]
        symm
        refine Finset.sum_eq_zero fun c hc ↦ ite_eq_right fun hQc ↦ hPx ?_
        exact (hQ_const c (Finset.mem_filter.mp hc).2).mp hQc
    rw [Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.sum_biUnion]
    · have hbi : Finset.univ.biUnion
          (fun z : orbitRel.Quotient S_top ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤) ↦
            Finset.univ.filter (fun c ↦
              (Quotient.mk'' c :
                orbitRel.Quotient S_top ((⊤ : Subgroup SL(2, ℤ)) ⧸ H.subgroupOf ⊤)) = z)) =
          Finset.univ := by
        ext c; simp
      rw [hbi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hS_card, mul_comm]
      congr 1
      apply Nat.cast_inj.mpr
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun c := ⟨eTop c.1, by
            have hc2 := (Finset.mem_filter.mp c.2).2
            obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective c.1
            rw [← hk] at hc2 ⊢
            exact hc2⟩
          invFun c := ⟨eTop.symm c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hc2 := c.2
            obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.1
            rw [← hg] at hc2 ⊢
            exact hc2⟩⟩
          left_inv c := Subtype.ext (eTop.symm_apply_apply c.1)
          right_inv c := Subtype.ext (eTop.apply_symm_apply c.1) }
    · intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
  have hfin_H : Finite (orbitRel.Quotient H (posDef D)) := by
    let _ : Finite (orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) (posDef D)) :=
      Finite.of_equiv _ eTopOrb.symm
    have hcov : ∀ q : orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) (posDef D),
        Finite {o : orbitRel.Quotient H (posDef D) //
          Setoid.map_of_le
            (TauCeti.MulAction.orbitRel_le_of_subgroup_le (le_top : H ≤ ⊤)) o = q} := by
      intro q
      induction q using Quotient.inductionOn' with | h x =>
      exact Finite.of_surjective (cosetToOrbitRelMapFiber (le_top : H ≤ ⊤) x)
        (cosetToOrbitRelMapFiber_surjective (le_top : H ≤ ⊤) x)
    exact Finite.of_equiv
      (Σ q : orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) (posDef D),
        {o : orbitRel.Quotient H (posDef D) //
          Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (le_top : H ≤ ⊤)) o = q})
      (Equiv.sigmaFiberEquiv _)
  let _ : Fintype (orbitRel.Quotient H (posDef D)) := Fintype.ofFinite _
  let eRed : reducedForms D ≃ orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) (posDef D) :=
    (Equiv.ofBijective _ orbit_mk_reducedForms_bijective).trans eTopOrb.symm
  let _ : Fintype (orbitRel.Quotient (⊤ : Subgroup SL(2, ℤ)) (posDef D)) :=
    Fintype.ofEquiv _ eRed
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (g := Setoid.map_of_le
      (TauCeti.MulAction.orbitRel_le_of_subgroup_le (le_top : H ≤ ⊤)))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [← Equiv.sum_comp eRed]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  set x : posDef D := ⟨f.1, mem_posDef_of_mem_reducedForms f.2⟩
  have heRed_f : eRed f = Quotient.mk'' x := rfl
  rw [heRed_f]
  have hrw := hfibre x
  rw [finsum_eq_sum_of_fintype] at hrw
  have hsub_sum :
      (∑ o ∈ Finset.univ.filter (fun o : orbitRel.Quotient H (posDef D) ↦
          Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (le_top : H ≤ ⊤)) o =
            Quotient.mk'' x),
        if Quotient.liftOn' o P (fun a b ⟨h, hh⟩ ↦ propext (by rw [← hh]; exact hP h.2 b)) then
          (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ)
        else 0) =
      ∑ o : {o : orbitRel.Quotient H (posDef D) //
          Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (le_top : H ≤ ⊤)) o =
            Quotient.mk'' x},
        if Quotient.liftOn' o.1 P (fun a b ⟨h, hh⟩ ↦ propext (by rw [← hh]; exact hP h.2 b)) then
          (2 : ℚ) / (cardStabilizerOnOrbit o.1 : ℚ)
        else 0 :=
    Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
  rw [hsub_sum, hrw, ← reducedFormWeight_eq_two_div_card_stabilizer x
    ((mem_reducedForms (NeZero.ne D)).mp f.2).2]

private lemma gamma0_dvd_a_smul_iff {N D : ℕ} [NeZero D] {h : SL(2, ℤ)} (hh : h ∈ Gamma0 N)
    (y : posDef D) : (N : ℤ) ∣ (h • y).1.a ↔ (N : ℤ) ∣ y.1.a := by
  have hc0 : (h 1 0 : ZMod N) = 0 := Gamma0_mem.mp hh
  have hdet := congrArg (Int.cast : ℤ → ZMod N) h.det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  rw [hc0, mul_zero, sub_zero] at hdet
  have hu : IsUnit (h 1 1 : ZMod N) :=
    IsUnit.of_mul_eq_one (h 0 0 : ZMod N) (by rw [mul_comm]; exact hdet)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((h • y.1).a : ZMod N) = 0 ↔ (y.1.a : ZMod N) = 0
  rw [smul_a]
  push_cast
  rw [hc0, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  exact ⟨fun h0 ↦ (hu.pow 2).mul_left_eq_zero.mp h0, fun h0 ↦ by rw [h0, zero_mul]⟩

private lemma card_gamma0_coset_dvd_a_eq_projLineQuadZeros {N D : ℕ} [NeZero N] [NeZero D]
    (x : posDef D) :
    Nat.card {c : SL(2, ℤ) ⧸ Gamma0 N //
      Quotient.liftOn' c (fun g : SL(2, ℤ) ↦ (N : ℤ) ∣ (g⁻¹ • x).1.a)
        (fun g₁ g₂ hrel ↦ propext <| by
          have hmem : g₁⁻¹ * g₂ ∈ Gamma0 N := QuotientGroup.leftRel_apply.mp hrel
          have heq : g₁⁻¹ • x = (g₁⁻¹ * g₂) • (g₂⁻¹ • x) := by rw [mul_smul, smul_inv_smul]
          rw [heq]; exact gamma0_dvd_a_smul_iff hmem _)} =
    projLineQuadZeros N x.1 := by
  rw [projLineQuadZeros_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hiff : ∀ g : SL(2, ℤ),
      (N : ℤ) ∣ (g⁻¹ • x).1.a ↔ (sl2FirstColProj (N := N) g).isQuadZero x.1 := by
    intro g
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sl2FirstColProj_def, ProjLineZMod.isQuadZero_mk]
    change ((g⁻¹ • x.1).a : ZMod N) = 0 ↔ _
    rw [smul_a, SL2_inv_expl]
    simp only [Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    exact ⟨fun h0 ↦ by linear_combination h0, fun h0 ↦ by linear_combination h0⟩
  refine Nat.card_congr
    { toFun c := ⟨gamma0CosetEquivProjLine N c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.1
        rw [← hg, gamma0CosetEquivProjLine_mk]
        have hc := c.2; rw [← hg] at hc
        exact (hiff g).mp hc⟩⟩
      invFun L := ⟨(gamma0CosetEquivProjLine N).symm L.1, by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((gamma0CosetEquivProjLine N).symm L.1)
        rw [← hg]
        have hL : sl2FirstColProj g = L.1 := by
          rw [← gamma0CosetEquivProjLine_mk, hg, Equiv.apply_symm_apply]
        exact (hiff g).mpr (hL ▸ (Finset.mem_filter.mp L.2).2)⟩
      left_inv c := Subtype.ext ((gamma0CosetEquivProjLine N).symm_apply_apply c.1)
      right_inv L := Subtype.ext ((gamma0CosetEquivProjLine N).apply_symm_apply L.1) }

private lemma levelHurwitzClassNumber_eq_finsum_gamma0 {N D : ℕ} [NeZero N] [NeZero D] :
    levelHurwitzClassNumber N D =
      ∑ᶠ o : orbitRel.Quotient (Gamma0 N) (posDef D),
        if Quotient.liftOn' o (fun y : posDef D ↦ (N : ℤ) ∣ y.1.a)
            (fun a b ⟨h, hh⟩ ↦ propext (by rw [← hh]; exact gamma0_dvd_a_smul_iff h.2 b)) then
          (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ)
        else 0 := by
  classical
  rw [finsum_subgroup_orbit_posDef (Gamma0 N) (fun y : posDef D ↦ (N : ℤ) ∣ y.1.a)
    (fun hh y ↦ gamma0_dvd_a_smul_iff hh y), levelHurwitzClassNumber_of_ne_zero (NeZero.ne D),
    ← Finset.sum_coe_sort (reducedForms D)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [card_gamma0_coset_dvd_a_eq_projLineQuadZeros]

/-- Group isomorphism `Gamma0 4 ≃* Gamma 2` given by `!![a, b; 4c, d] ↦ !![a, 2b; 2c, d]`. -/
private def gamma0FourMulEquivGammaTwo : Gamma0 4 ≃* Gamma 2 where
  toFun h :=
    have hdvd4 : (4 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp h.2)
    ⟨⟨!![(h : SL(2, ℤ)) 0 0, 2 * (h : SL(2, ℤ)) 0 1;
        (h : SL(2, ℤ)) 1 0 / 2, (h : SL(2, ℤ)) 1 1], by
        rw [Matrix.det_fin_two_of]
        have hdet := (h : SL(2, ℤ)).det_coe
        rw [Matrix.det_fin_two] at hdet
        have hdiv : 2 * ((h : SL(2, ℤ)) 1 0 / 2) = (h : SL(2, ℤ)) 1 0 :=
          Int.mul_ediv_cancel' ((by decide : (2 : ℤ) ∣ 4).trans hdvd4)
        linear_combination hdet - (h : SL(2, ℤ)) 0 1 * hdiv⟩,
      Gamma_mem.mpr <| by
        have hdvd2_c : (2 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 / 2 := by omega
        have hc2 : ((h : SL(2, ℤ)) 1 0 : ZMod 2) = 0 :=
          Gamma0_mem.mp (Gamma0_le_Gamma0_of_dvd (by decide : 2 ∣ 4) h.2)
        obtain ⟨ha1, hd1⟩ := zmod_two_diag_eq_one hc2
        refine ⟨ha1, ?_, ?_, hd1⟩
        · change ((2 * (h : SL(2, ℤ)) 0 1 : ℤ) : ZMod 2) = 0
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨(h : SL(2, ℤ)) 0 1, rfl⟩
        · change (((h : SL(2, ℤ)) 1 0 / 2 : ℤ) : ZMod 2) = 0
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd2_c⟩
  invFun γ :=
    have hm := Gamma_mem.mp γ.2
    have hb2 : (2 : ℤ) ∣ (γ : SL(2, ℤ)) 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hm.2.1
    have hc2 : (2 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hm.2.2.1
    ⟨⟨!![(γ : SL(2, ℤ)) 0 0, (γ : SL(2, ℤ)) 0 1 / 2;
        2 * (γ : SL(2, ℤ)) 1 0, (γ : SL(2, ℤ)) 1 1], by
        rw [Matrix.det_fin_two_of]
        have hdet := (γ : SL(2, ℤ)).det_coe
        rw [Matrix.det_fin_two] at hdet
        have hdiv : 2 * ((γ : SL(2, ℤ)) 0 1 / 2) = (γ : SL(2, ℤ)) 0 1 :=
          Int.mul_ediv_cancel' hb2
        linear_combination hdet - (γ : SL(2, ℤ)) 1 0 * hdiv⟩,
      Gamma0_mem.mpr <| by
        change ((2 * (γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        obtain ⟨k, hk⟩ := hc2
        exact ⟨k, by rw [hk]; ring⟩⟩
  left_inv h := by
    have hdvd4 : (4 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp h.2)
    ext i j; fin_cases i <;> fin_cases j <;> simp; omega
  right_inv γ := by
    have hb2 : (2 : ℤ) ∣ (γ : SL(2, ℤ)) 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (Gamma_mem.mp γ.2).2.1
    ext i j; fin_cases i <;> fin_cases j <;> simp; omega
  map_mul' h₁ h₂ := by
    have hd₁ : (2 : ℤ) ∣ (h₁ : SL(2, ℤ)) 1 0 := (by decide : (2 : ℤ) ∣ 4).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp h₁.2))
    have hd₂ : (2 : ℤ) ∣ (h₂ : SL(2, ℤ)) 1 0 := (by decide : (2 : ℤ) ∣ 4).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp h₂.2))
    obtain ⟨r₁, hr₁⟩ := hd₁
    obtain ⟨r₂, hr₂⟩ := hd₂
    have h10_mul : ((h₁ * h₂ : Gamma0 4) : SL(2, ℤ)) 1 0 =
        2 * (r₁ * (h₂ : SL(2, ℤ)) 0 0 + (h₁ : SL(2, ℤ)) 1 1 * r₂) := by
      rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, hr₁, hr₂]
      ring
    have hd_mul : ((h₁ * h₂ : Gamma0 4) : SL(2, ℤ)) 1 0 / 2 =
        r₁ * (h₂ : SL(2, ℤ)) 0 0 + (h₁ : SL(2, ℤ)) 1 1 * r₂ := by
      rw [h10_mul]; omega
    have hd1 : (h₁ : SL(2, ℤ)) 1 0 / 2 = r₁ := by omega
    have hd2 : (h₂ : SL(2, ℤ)) 1 0 / 2 = r₂ := by omega
    ext i j
    fin_cases i <;> fin_cases j
    · change !![(h₁ * h₂ : Gamma0 4).1 0 0, 2 * (h₁ * h₂ : Gamma0 4).1 0 1;
          (h₁ * h₂ : Gamma0 4).1 1 0 / 2, (h₁ * h₂ : Gamma0 4).1 1 1] 0 0 =
        (!![(h₁ : SL(2, ℤ)) 0 0, 2 * (h₁ : SL(2, ℤ)) 0 1;
            (h₁ : SL(2, ℤ)) 1 0 / 2, (h₁ : SL(2, ℤ)) 1 1] *
          !![(h₂ : SL(2, ℤ)) 0 0, 2 * (h₂ : SL(2, ℤ)) 0 1;
            (h₂ : SL(2, ℤ)) 1 0 / 2, (h₂ : SL(2, ℤ)) 1 1]) 0 0
      simp [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, hr₂]; ring
    · change !![(h₁ * h₂ : Gamma0 4).1 0 0, 2 * (h₁ * h₂ : Gamma0 4).1 0 1;
          (h₁ * h₂ : Gamma0 4).1 1 0 / 2, (h₁ * h₂ : Gamma0 4).1 1 1] 0 1 =
        (!![(h₁ : SL(2, ℤ)) 0 0, 2 * (h₁ : SL(2, ℤ)) 0 1;
            (h₁ : SL(2, ℤ)) 1 0 / 2, (h₁ : SL(2, ℤ)) 1 1] *
          !![(h₂ : SL(2, ℤ)) 0 0, 2 * (h₂ : SL(2, ℤ)) 0 1;
            (h₂ : SL(2, ℤ)) 1 0 / 2, (h₂ : SL(2, ℤ)) 1 1]) 0 1
      simp [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]; ring
    · change !![(h₁ * h₂ : Gamma0 4).1 0 0, 2 * (h₁ * h₂ : Gamma0 4).1 0 1;
          (h₁ * h₂ : Gamma0 4).1 1 0 / 2, (h₁ * h₂ : Gamma0 4).1 1 1] 1 0 =
        (!![(h₁ : SL(2, ℤ)) 0 0, 2 * (h₁ : SL(2, ℤ)) 0 1;
            (h₁ : SL(2, ℤ)) 1 0 / 2, (h₁ : SL(2, ℤ)) 1 1] *
          !![(h₂ : SL(2, ℤ)) 0 0, 2 * (h₂ : SL(2, ℤ)) 0 1;
            (h₂ : SL(2, ℤ)) 1 0 / 2, (h₂ : SL(2, ℤ)) 1 1]) 1 0
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two, hd_mul, hd1, hd2]
    · change !![(h₁ * h₂ : Gamma0 4).1 0 0, 2 * (h₁ * h₂ : Gamma0 4).1 0 1;
          (h₁ * h₂ : Gamma0 4).1 1 0 / 2, (h₁ * h₂ : Gamma0 4).1 1 1] 1 1 =
        (!![(h₁ : SL(2, ℤ)) 0 0, 2 * (h₁ : SL(2, ℤ)) 0 1;
            (h₁ : SL(2, ℤ)) 1 0 / 2, (h₁ : SL(2, ℤ)) 1 1] *
          !![(h₂ : SL(2, ℤ)) 0 0, 2 * (h₂ : SL(2, ℤ)) 0 1;
            (h₂ : SL(2, ℤ)) 1 0 / 2, (h₂ : SL(2, ℤ)) 1 1]) 1 1
      simp [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, hr₁]; ring

/-- Group isomorphism `Gamma0 8 ≃* (Gamma 2 ⊓ Gamma0 4)` induced by `gamma0FourMulEquivGammaTwo`. -/
private def gamma0EightMulEquivGamma24 : Gamma0 8 ≃* ↥(Gamma 2 ⊓ Gamma0 4) where
  toFun h :=
    have hh4 : h.1 ∈ Gamma0 4 := Gamma0_le_Gamma0_of_dvd (by decide : 4 ∣ 8) h.2
    let γ := gamma0FourMulEquivGammaTwo ⟨h.1, hh4⟩
    ⟨γ.1, Subgroup.mem_inf.mpr ⟨γ.2, Gamma0_mem.mpr <| by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd8 : (8 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (Gamma0_mem.mp h.2)
      change (4 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 / 2
      omega⟩⟩
  invFun γ :=
    let h := gamma0FourMulEquivGammaTwo.symm ⟨γ.1, (Subgroup.mem_inf.mp γ.2).1⟩
    ⟨h.1, Gamma0_mem.mpr <| by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd4 : (4 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp (Subgroup.mem_inf.mp γ.2).2)
      change (8 : ℤ) ∣ 2 * (γ : SL(2, ℤ)) 1 0
      omega⟩
  left_inv h := by
    ext i j
    exact congrArg (fun M : Gamma0 4 ↦ (M.1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
      (gamma0FourMulEquivGammaTwo.left_inv ⟨h.1, Gamma0_le_Gamma0_of_dvd (by decide) h.2⟩)
  right_inv γ := by
    ext i j
    exact congrArg (fun M : Gamma 2 ↦ (M.1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
      (gamma0FourMulEquivGammaTwo.right_inv ⟨γ.1, (Subgroup.mem_inf.mp γ.2).1⟩)
  map_mul' h₁ h₂ := by
    ext i j
    exact congrArg (fun M : Gamma 2 ↦ (M.1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
      (gamma0FourMulEquivGammaTwo.map_mul ⟨h₁.1, Gamma0_le_Gamma0_of_dvd (by decide) h₁.2⟩
        ⟨h₂.1, Gamma0_le_Gamma0_of_dvd (by decide) h₂.2⟩)

/-- Bijection `posDef m ≃ {y : posDef (4 * m) // (4 : ℤ) ∣ y.1.a}` sending
`⟨a, b, c⟩ ↦ ⟨4 * a, 2 * b, c⟩`. -/
private def doubleFormEquiv {m : ℕ} [NeZero m] [NeZero (4 * m)] :
    posDef m ≃ {y : posDef (4 * m) // ((4 : ℕ) : ℤ) ∣ y.1.a} where
  toFun x :=
    have hx := mem_posDef.mp x.2
    ⟨⟨⟨4 * x.1.a, 2 * x.1.b, x.1.c⟩, mem_posDef.mpr ⟨by
        rw [BinaryQuadraticForm.discrim_def, discrim] at hx ⊢
        push_cast at hx ⊢; linear_combination 4 * hx.1, by linarith [hx.2]⟩⟩,
      ⟨x.1.a, rfl⟩⟩
  invFun y :=
    have hy := mem_posDef.mp y.1.2
    have hdisc := hy.1
    ⟨⟨y.1.1.a / 4, y.1.1.b / 2, y.1.1.c⟩, mem_posDef.mpr ⟨by
      obtain ⟨a₀, ha₀⟩ := y.2
      rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc ⊢
      have hb2 : (2 : ℤ) ∣ y.1.1.b :=
        two_dvd_of_two_dvd_sq ⟨2 * y.1.1.a * y.1.1.c - 2 * (m : ℤ), by push_cast at hdisc; linarith⟩
      obtain ⟨b₀, hb₀⟩ := hb2
      have ha_div : y.1.1.a / 4 = a₀ := by push_cast at ha₀; omega
      have hb_div : y.1.1.b / 2 = b₀ := by omega
      rw [ha_div, hb_div]
      push_cast at ha₀
      rw [ha₀, hb₀] at hdisc
      push_cast at hdisc ⊢
      have hsub : 4 * b₀ ^ 2 - 16 * a₀ * y.1.1.c = -(4 * (m : ℤ)) := by
        linear_combination hdisc
      linarith, by
      obtain ⟨a₀, ha₀⟩ := y.2
      push_cast at ha₀
      have hpos : 0 < y.1.1.a := hy.2
      change 0 < y.1.1.a / 4
      omega⟩⟩
  left_inv x := by
    refine Subtype.ext ?_; ext <;> simp
  right_inv y := by
    obtain ⟨a₀, ha₀⟩ := y.2
    push_cast at ha₀
    have hdisc := (mem_posDef.mp y.1.2).1
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
    have hb2 : (2 : ℤ) ∣ y.1.1.b :=
      two_dvd_of_two_dvd_sq ⟨2 * y.1.1.a * y.1.1.c - 2 * (m : ℤ), by push_cast at hdisc; linarith⟩
    refine Subtype.ext (Subtype.ext ?_); ext <;> simp <;> omega

/-- General helper identifying the `2 / |Stab|`-weighted sum over orbits of an invariant subtype
with the indicator-weighted sum over ambient orbits. -/
private lemma finsum_orbit_subtype {G X : Type*} [Group G] [MulAction G X]
    {P : X → Prop} [DecidablePred P] (hP : ∀ g : G, ∀ x : X, P (g • x) ↔ P x) :
    let _ : MulAction G {x : X // P x} :=
      { smul g x := ⟨g • x.1, (hP g x.1).mpr x.2⟩
        one_smul x := Subtype.ext (one_smul G x.1)
        mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1) }
    (∑ᶠ o : orbitRel.Quotient G {x : X // P x}, (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ)) =
    ∑ᶠ o : orbitRel.Quotient G X,
      if Quotient.liftOn' o P (fun a b ⟨g, hg⟩ ↦ propext (by rw [← hg]; exact hP g b)) then
        (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ)
      else 0 := by
  classical
  let _ : MulAction G {x : X // P x} :=
    { smul g x := ⟨g • x.1, (hP g x.1).mpr x.2⟩
      one_smul x := Subtype.ext (one_smul G x.1)
      mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1) }
  let Q : orbitRel.Quotient G X → Prop := fun o ↦
    Quotient.liftOn' o P (fun a b ⟨g, hg⟩ ↦ propext (by rw [← hg]; exact hP g b))
  let e : orbitRel.Quotient G {x : X // P x} ≃ {o : orbitRel.Quotient G X // Q o} :=
    { toFun := Quotient.lift (fun x : {x : X // P x} ↦ ⟨Quotient.mk'' x.1, x.2⟩)
        fun x y h ↦ Subtype.ext <| by
          obtain ⟨g, hg⟩ := orbitRel_apply.mp h
          exact Quotient.sound' (orbitRel_apply.mpr ⟨g, congrArg Subtype.val hg⟩)
      invFun o :=
        Quotient.mk'' ⟨o.1.out, by
          have := o.2; dsimp [Q] at this
          rwa [← Quotient.out_eq o.1] at this⟩
      left_inv q := by
        induction q using Quotient.inductionOn' with | h x =>
        dsimp only
        have hout : (orbitRel G X).r (Quotient.mk'' x.1 : orbitRel.Quotient G X).out x.1 :=
          Quotient.exact' (Quotient.out_eq _)
        obtain ⟨g, hg⟩ := orbitRel_apply.mp hout
        exact Quotient.sound' (orbitRel_apply.mpr ⟨g, Subtype.ext hg⟩)
      right_inv o := Subtype.ext (Quotient.out_eq o.1) }
  have hcard : ∀ q : orbitRel.Quotient G {x : X // P x},
      cardStabilizerOnOrbit (e q).1 = cardStabilizerOnOrbit q := by
    intro q
    induction q using Quotient.inductionOn' with | h x =>
    change cardStabilizerOnOrbit (Quotient.mk'' x.1 : orbitRel.Quotient G X) =
      cardStabilizerOnOrbit (Quotient.mk'' x : orbitRel.Quotient G {x : X // P x})
    rw [cardStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk]
    exact Nat.card_congr
      { toFun s := ⟨s.1, Subtype.ext s.2⟩
        invFun s := ⟨s.1, congrArg Subtype.val s.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  have hsum_sub :
      (∑ᶠ o : orbitRel.Quotient G X,
        if Q o then (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ) else 0) =
      ∑ᶠ o : {o : orbitRel.Quotient G X // Q o}, (2 : ℚ) / (cardStabilizerOnOrbit o.1 : ℚ) := by
    by_cases hfin : (Function.support fun o : {o : orbitRel.Quotient G X // Q o} ↦
        (2 : ℚ) / (cardStabilizerOnOrbit o.1 : ℚ)).Finite
    · have hfin2 : (Function.support fun o : orbitRel.Quotient G X ↦
          if Q o then (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ) else 0).Finite := by
        refine (hfin.image Subtype.val).subset fun o ho ↦ ?_
        rw [Function.mem_support] at ho
        have hQo : Q o := by by_contra hn; simp [hn] at ho
        exact ⟨⟨o, hQo⟩, by rw [Function.mem_support]; simpa [hQo] using ho, rfl⟩
      rw [finsum_eq_sum _ hfin2, finsum_eq_sum _ hfin]
      refine Finset.sum_bij (fun o ho ↦
          (⟨o, by
            have := hfin2.mem_toFinset.mp ho; rw [Function.mem_support] at this
            by_contra hn; simp [hn] at this⟩ : {o : orbitRel.Quotient G X // Q o}))
        (fun o ho ↦ by
          have hmem := hfin2.mem_toFinset.mp ho; rw [Function.mem_support] at hmem
          have hQo : Q o := by by_contra hn; simp [hn] at hmem
          rw [hfin.mem_toFinset, Function.mem_support]
          simpa [hQo] using hmem)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun o ho ↦ ⟨o.1, by
          have hmem := hfin.mem_toFinset.mp ho; rw [Function.mem_support] at hmem
          rw [hfin2.mem_toFinset, Function.mem_support, ite_eq_left o.2]
          exact hmem, Subtype.ext rfl⟩)
        (fun o ho ↦ by
          have hmem := hfin2.mem_toFinset.mp ho; rw [Function.mem_support] at hmem
          have hQo : Q o := by by_contra hn; simp [hn] at hmem
          exact ite_eq_left hQo)
    · have hfin2 : ¬ (Function.support fun o : orbitRel.Quotient G X ↦
          if Q o then (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ) else 0).Finite := fun hf2 ↦ hfin <| by
        refine (hf2.preimage Subtype.val_injective.injOn).subset fun o ho ↦ ?_
        rw [Function.mem_support] at ho
        simp [Function.mem_support, o.2, ho]
      rw [finsum_of_infinite_support hfin2, finsum_of_infinite_support hfin]
  rw [hsum_sub, ← finsum_comp_equiv e]
  exact finsum_congr fun q ↦ by rw [hcard q]

private lemma card_quotient_gamma_two : Nat.card (SL(2, ℤ) ⧸ Gamma 2) = 6 := by
  have hker : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))).ker = Gamma 2 := by
    ext g; rw [MonoidHom.mem_ker, Gamma_mem']
  rw [← hker]
  have heq := QuotientGroup.quotientKerEquivOfSurjective
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))) map_intCast_zmod_surjective
  rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- For every `m ≠ 0`, `H_4^*(4 m) = 6 H(m)`. -/
theorem levelHurwitzClassNumber_four_mul_four {m : ℕ} (hm : m ≠ 0) :
    levelHurwitzClassNumber 4 (4 * m) = 6 * hurwitzClassNumber m := by
  have _ : NeZero m := ⟨hm⟩
  have _ : NeZero (4 * m) := ⟨by omega⟩
  rw [levelHurwitzClassNumber_eq_finsum_gamma0]
  let S4 := {y : posDef (4 * m) // ((4 : ℕ) : ℤ) ∣ y.1.a}
  let _ : MulAction (Gamma0 4) S4 :=
    { smul h y := ⟨h • y.1, (gamma0_dvd_a_smul_iff h.2 y.1).mpr y.2⟩
      one_smul y := Subtype.ext (one_smul _ y.1)
      mul_smul h₁ h₂ y := Subtype.ext (mul_smul h₁ h₂ y.1) }
  have hsub := finsum_orbit_subtype (G := Gamma0 4) (X := posDef (4 * m))
    (P := fun y ↦ ((4 : ℕ) : ℤ) ∣ y.1.a) (fun h y ↦ gamma0_dvd_a_smul_iff h.2 y)
  rw [← hsub]
  have hequiv : ∀ (γ : Gamma 2) (x : posDef m),
      doubleFormEquiv (γ • x) = gamma0FourMulEquivGammaTwo.symm γ • doubleFormEquiv x := by
    intro γ x
    set h : Gamma0 4 := gamma0FourMulEquivGammaTwo.symm γ
    have hγ : γ = gamma0FourMulEquivGammaTwo h :=
      (gamma0FourMulEquivGammaTwo.apply_symm_apply γ).symm
    rw [hγ]
    have hd2 : (2 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 := (by decide : (2 : ℤ) ∣ 4).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (Gamma0_mem.mp h.2))
    have hdiv : 2 * ((h : SL(2, ℤ)) 1 0 / 2) = (h : SL(2, ℤ)) 1 0 := Int.mul_ediv_cancel' hd2
    refine Subtype.ext (Subtype.ext ?_)
    change (⟨4 * ((gamma0FourMulEquivGammaTwo h : SL(2, ℤ)) • x.1).a,
        2 * ((gamma0FourMulEquivGammaTwo h : SL(2, ℤ)) • x.1).b,
        ((gamma0FourMulEquivGammaTwo h : SL(2, ℤ)) • x.1).c⟩ : BinaryQuadraticForm ℤ) =
      (h : SL(2, ℤ)) • (⟨4 * x.1.a, 2 * x.1.b, x.1.c⟩ : BinaryQuadraticForm ℤ)
    ext
    · change 4 * (x.1.a * (h : SL(2, ℤ)) 1 1 ^ 2 -
          x.1.b * ((h : SL(2, ℤ)) 1 0 / 2) * (h : SL(2, ℤ)) 1 1 +
          x.1.c * ((h : SL(2, ℤ)) 1 0 / 2) ^ 2) =
        4 * x.1.a * (h : SL(2, ℤ)) 1 1 ^ 2 -
          2 * x.1.b * (h : SL(2, ℤ)) 1 0 * (h : SL(2, ℤ)) 1 1 +
          x.1.c * (h : SL(2, ℤ)) 1 0 ^ 2
      linear_combination (x.1.c * (2 * ((h : SL(2, ℤ)) 1 0 / 2) + (h : SL(2, ℤ)) 1 0) -
        2 * x.1.b * (h : SL(2, ℤ)) 1 1) * hdiv
    · change 2 * (x.1.b * ((h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 1 1 +
          2 * (h : SL(2, ℤ)) 0 1 * ((h : SL(2, ℤ)) 1 0 / 2)) -
          2 * x.1.a * (2 * (h : SL(2, ℤ)) 0 1) * (h : SL(2, ℤ)) 1 1 -
          2 * x.1.c * (h : SL(2, ℤ)) 0 0 * ((h : SL(2, ℤ)) 1 0 / 2)) =
        2 * x.1.b * ((h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 1 1 +
          (h : SL(2, ℤ)) 0 1 * (h : SL(2, ℤ)) 1 0) -
          2 * (4 * x.1.a) * (h : SL(2, ℤ)) 0 1 * (h : SL(2, ℤ)) 1 1 -
          2 * x.1.c * (h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 1 0
      linear_combination (2 * x.1.b * (h : SL(2, ℤ)) 0 1 -
        2 * x.1.c * (h : SL(2, ℤ)) 0 0) * hdiv
    · change x.1.a * (2 * (h : SL(2, ℤ)) 0 1) ^ 2 -
          x.1.b * (h : SL(2, ℤ)) 0 0 * (2 * (h : SL(2, ℤ)) 0 1) +
          x.1.c * (h : SL(2, ℤ)) 0 0 ^ 2 =
        4 * x.1.a * (h : SL(2, ℤ)) 0 1 ^ 2 -
          2 * x.1.b * (h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 0 1 +
          x.1.c * (h : SL(2, ℤ)) 0 0 ^ 2
      ring
  let eOrb := TauCeti.MulAction.orbitRelQuotientCongr gamma0FourMulEquivGammaTwo.symm
    doubleFormEquiv hequiv
  rw [← finsum_comp_equiv eOrb,
    finsum_congr fun o ↦ by rw [cardStabilizerOnOrbit_orbitRelQuotientCongr]]
  have htrue := finsum_subgroup_orbit_posDef (D := m) (Gamma 2) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have htrue' : (∑ᶠ o : orbitRel.Quotient (Gamma 2) (posDef m),
      (2 : ℚ) / (cardStabilizerOnOrbit o : ℚ)) = _ :=
    (finsum_congr fun o ↦ Quotient.inductionOn' o fun _ ↦ rfl).trans htrue
  rw [htrue', hurwitzClassNumber_of_ne_zero hm, Finset.mul_sum,
    ← Finset.sum_coe_sort (reducedForms m)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hcard6 : Nat.card {c : SL(2, ℤ) ⧸ Gamma 2 //
      Quotient.liftOn' c (fun _ : SL(2, ℤ) ↦ True) (fun _ _ _ ↦ rfl)} = 6 := by
    rw [← card_quotient_gamma_two]
    exact Nat.card_congr
      { toFun c := c.1
        invFun c := ⟨c, QuotientGroup.induction_on c fun _ ↦ trivial⟩
        left_inv c := Subtype.ext rfl
        right_inv _ := rfl }
  rw [hcard6]
  push_cast; ring

/-- Surjective homomorphism `Gamma0 2 →* Multiplicative (ZMod 2 × ZMod 2)` with kernel
`(Gamma 2 ⊓ Gamma0 4).subgroupOf (Gamma0 2)`. -/
private def gamma0TwoToKleinHom : Gamma0 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := Multiplicative.ofAdd (((g : SL(2, ℤ)) 0 1 : ZMod 2),
    (((g : SL(2, ℤ)) 1 0 / 2 : ℤ) : ZMod 2))
  map_one' := by
    change Multiplicative.ofAdd
      (((1 : SL(2, ℤ)) 0 1 : ZMod 2), (((1 : SL(2, ℤ)) 1 0 / 2 : ℤ) : ZMod 2)) = 1
    simp
  map_mul' g₁ g₂ := by
    have hc₁0 : ((g₁ : SL(2, ℤ)) 1 0 : ZMod 2) = 0 := Gamma0_mem.mp g₁.2
    have hc₂0 : ((g₂ : SL(2, ℤ)) 1 0 : ZMod 2) = 0 := Gamma0_mem.mp g₂.2
    have hc₁ : (2 : ℤ) ∣ (g₁ : SL(2, ℤ)) 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc₁0
    have hc₂ : (2 : ℤ) ∣ (g₂ : SL(2, ℤ)) 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc₂0
    obtain ⟨r₁, hr₁⟩ := hc₁
    obtain ⟨r₂, hr₂⟩ := hc₂
    obtain ⟨ha₁, hd₁⟩ := zmod_two_diag_eq_one hc₁0
    obtain ⟨ha₂, hd₂⟩ := zmod_two_diag_eq_one hc₂0
    rw [← ofAdd_add]
    congr 1
    refine Prod.ext ?_ ?_
    · dsimp only [Prod.fst_add]
      rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast; rw [ha₁, hd₂]; ring
    · dsimp only [Prod.snd_add]
      have h10 : ((g₁ * g₂ : Gamma0 2) : SL(2, ℤ)) 1 0 =
          2 * (r₁ * (g₂ : SL(2, ℤ)) 0 0 + (g₁ : SL(2, ℤ)) 1 1 * r₂) := by
        rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hr₁, hr₂]
        ring
      have hdiv : ((g₁ * g₂ : Gamma0 2) : SL(2, ℤ)) 1 0 / 2 =
          r₁ * (g₂ : SL(2, ℤ)) 0 0 + (g₁ : SL(2, ℤ)) 1 1 * r₂ := by
        rw [h10]; omega
      have hd1 : (g₁ : SL(2, ℤ)) 1 0 / 2 = r₁ := by omega
      have hd2 : (g₂ : SL(2, ℤ)) 1 0 / 2 = r₂ := by omega
      rw [hdiv, hd1, hd2]
      push_cast; rw [ha₂, hd₁]; ring

private lemma card_gamma0_two_quot_gamma24 :
    Nat.card (Gamma0 2 ⧸ (Gamma 2 ⊓ Gamma0 4).subgroupOf (Gamma0 2)) = 4 := by
  have hker : gamma0TwoToKleinHom.ker = (Gamma 2 ⊓ Gamma0 4).subgroupOf (Gamma0 2) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf, Gamma_mem, Gamma0_mem]
    change Multiplicative.ofAdd (((g : SL(2, ℤ)) 0 1 : ZMod 2),
      (((g : SL(2, ℤ)) 1 0 / 2 : ℤ) : ZMod 2)) = 1 ↔ _
    rw [show (1 : Multiplicative (ZMod 2 × ZMod 2)) = Multiplicative.ofAdd (0, 0) from rfl,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    have hc0 : ((g : SL(2, ℤ)) 1 0 : ZMod 2) = 0 := Gamma0_mem.mp g.2
    have hc2 : (2 : ℤ) ∣ (g : SL(2, ℤ)) 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc0
    obtain ⟨ha1, hd1⟩ := zmod_two_diag_eq_one hc0
    constructor
    · rintro ⟨hb0, hcd0⟩
      have hcd2 : (2 : ℤ) ∣ (g : SL(2, ℤ)) 1 0 / 2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcd0
      refine ⟨⟨ha1, hb0, hc0, hd1⟩, ?_⟩
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    · rintro ⟨⟨_, hb0, _, _⟩, hc4z⟩
      have hc4 : (4 : ℤ) ∣ (g : SL(2, ℤ)) 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hc4z
      exact ⟨hb0, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)⟩
  have hsurj : Function.Surjective gamma0TwoToKleinHom := by
    intro y
    let p := Multiplicative.toAdd y
    let b : ℤ := p.1.val
    let c : ℤ := p.2.val
    let g : SL(2, ℤ) := ⟨!![1 + 2 * b * c, b; 2 * c, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    have hg2 : g ∈ Gamma0 2 := Gamma0_mem.mpr <| by
      change ((2 * c : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c, rfl⟩
    refine ⟨⟨g, hg2⟩, ?_⟩
    change Multiplicative.ofAdd ((b : ZMod 2), (((2 * c) / 2 : ℤ) : ZMod 2)) = y
    have hdiv : (2 * c) / 2 = c := by omega
    rw [hdiv]
    have hb_eq : (b : ZMod 2) = p.1 := by simp [b]
    have hc_eq : (c : ZMod 2) = p.2 := by simp [c]
    rw [hb_eq, hc_eq]
    rfl
  rw [← hker, Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective gamma0TwoToKleinHom hsurj).toEquiv,
    Nat.card_eq_fintype_card]
  decide

/-- For every `m ≠ 0`, `H_8^*(4 m) = 4 H_2^*(m)`. -/
theorem levelHurwitzClassNumber_eight_mul_four {m : ℕ} (hm : m ≠ 0) :
    levelHurwitzClassNumber 8 (4 * m) = 4 * levelHurwitzClassNumber 2 m := by
  have _ : NeZero m := ⟨hm⟩
  have _ : NeZero (4 * m) := ⟨by omega⟩
  rw [levelHurwitzClassNumber_eq_finsum_gamma0]
  let S8 := {y : posDef (4 * m) // ((8 : ℕ) : ℤ) ∣ y.1.a}
  let _ : MulAction (Gamma0 8) S8 :=
    { smul h y := ⟨h • y.1, (gamma0_dvd_a_smul_iff h.2 y.1).mpr y.2⟩
      one_smul y := Subtype.ext (one_smul _ y.1)
      mul_smul h₁ h₂ y := Subtype.ext (mul_smul h₁ h₂ y.1) }
  have hsub8 := finsum_orbit_subtype (G := Gamma0 8) (X := posDef (4 * m))
    (P := fun y ↦ ((8 : ℕ) : ℤ) ∣ y.1.a) (fun h y ↦ gamma0_dvd_a_smul_iff h.2 y)
  rw [← hsub8]
  let H24 : Subgroup SL(2, ℤ) := Gamma 2 ⊓ Gamma0 4
  have hle2 : H24 ≤ Gamma0 2 :=
    inf_le_right.trans (Gamma0_le_Gamma0_of_dvd (by decide : 2 ∣ 4))
  let T2 := {x : posDef m // ((2 : ℕ) : ℤ) ∣ x.1.a}
  let _ : MulAction H24 T2 :=
    { smul γ x := ⟨γ • x.1, (gamma0_dvd_a_smul_iff (hle2 γ.2) x.1).mpr x.2⟩
      one_smul x := Subtype.ext (one_smul _ x.1)
      mul_smul γ₁ γ₂ x := Subtype.ext (mul_smul γ₁ γ₂ x.1) }
  let dEquiv8 : T2 ≃ S8 :=
    { toFun x := ⟨(doubleFormEquiv x.1).1, by
        obtain ⟨k, hk⟩ := x.2
        exact ⟨k, by change 4 * x.1.1.a = ((8 : ℕ) : ℤ) * k; push_cast at hk ⊢; rw [hk]; ring⟩⟩
      invFun y := ⟨doubleFormEquiv.symm ⟨y.1, (by decide : ((4 : ℕ) : ℤ) ∣ 8).trans y.2⟩, by
        obtain ⟨k, hk⟩ := y.2
        push_cast at hk
        change ((2 : ℕ) : ℤ) ∣ y.1.1.a / 4
        push_cast; omega⟩
      left_inv x := Subtype.ext (doubleFormEquiv.symm_apply_apply x.1)
      right_inv y := by
        apply Subtype.ext
        change (doubleFormEquiv (doubleFormEquiv.symm
          ⟨y.1, (by decide : ((4 : ℕ) : ℤ) ∣ 8).trans y.2⟩)).1 = y.1
        exact congrArg Subtype.val
          (doubleFormEquiv.apply_symm_apply ⟨y.1, (by decide : ((4 : ℕ) : ℤ) ∣ 8).trans y.2⟩) }
  have hequiv8 : ∀ (γ : H24) (x : T2),
      dEquiv8 (γ • x) = gamma0EightMulEquivGamma24.symm γ • dEquiv8 x := by
    intro γ x
    set h : Gamma0 8 := gamma0EightMulEquivGamma24.symm γ
    have hγ : γ = gamma0EightMulEquivGamma24 h :=
      (gamma0EightMulEquivGamma24.apply_symm_apply γ).symm
    rw [hγ]
    have hd2 : (2 : ℤ) ∣ (h : SL(2, ℤ)) 1 0 := (by decide : (2 : ℤ) ∣ 8).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (Gamma0_mem.mp h.2))
    have hdiv : 2 * ((h : SL(2, ℤ)) 1 0 / 2) = (h : SL(2, ℤ)) 1 0 := Int.mul_ediv_cancel' hd2
    refine Subtype.ext (Subtype.ext ?_)
    change (⟨4 * ((gamma0EightMulEquivGamma24 h : SL(2, ℤ)) • x.1.1).a,
        2 * ((gamma0EightMulEquivGamma24 h : SL(2, ℤ)) • x.1.1).b,
        ((gamma0EightMulEquivGamma24 h : SL(2, ℤ)) • x.1.1).c⟩ : BinaryQuadraticForm ℤ) =
      (h : SL(2, ℤ)) • (⟨4 * x.1.1.a, 2 * x.1.1.b, x.1.1.c⟩ : BinaryQuadraticForm ℤ)
    ext
    · change 4 * (x.1.1.a * (h : SL(2, ℤ)) 1 1 ^ 2 -
          x.1.1.b * ((h : SL(2, ℤ)) 1 0 / 2) * (h : SL(2, ℤ)) 1 1 +
          x.1.1.c * ((h : SL(2, ℤ)) 1 0 / 2) ^ 2) =
        4 * x.1.1.a * (h : SL(2, ℤ)) 1 1 ^ 2 -
          2 * x.1.1.b * (h : SL(2, ℤ)) 1 0 * (h : SL(2, ℤ)) 1 1 +
          x.1.1.c * (h : SL(2, ℤ)) 1 0 ^ 2
      linear_combination (x.1.1.c * (2 * ((h : SL(2, ℤ)) 1 0 / 2) + (h : SL(2, ℤ)) 1 0) -
        2 * x.1.1.b * (h : SL(2, ℤ)) 1 1) * hdiv
    · change 2 * (x.1.1.b * ((h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 1 1 +
          2 * (h : SL(2, ℤ)) 0 1 * ((h : SL(2, ℤ)) 1 0 / 2)) -
          2 * x.1.1.a * (2 * (h : SL(2, ℤ)) 0 1) * (h : SL(2, ℤ)) 1 1 -
          2 * x.1.1.c * (h : SL(2, ℤ)) 0 0 * ((h : SL(2, ℤ)) 1 0 / 2)) =
        2 * x.1.1.b * ((h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 1 1 +
          (h : SL(2, ℤ)) 0 1 * (h : SL(2, ℤ)) 1 0) -
          2 * (4 * x.1.1.a) * (h : SL(2, ℤ)) 0 1 * (h : SL(2, ℤ)) 1 1 -
          2 * x.1.1.c * (h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 1 0
      linear_combination (2 * x.1.1.b * (h : SL(2, ℤ)) 0 1 -
        2 * x.1.1.c * (h : SL(2, ℤ)) 0 0) * hdiv
    · change x.1.1.a * (2 * (h : SL(2, ℤ)) 0 1) ^ 2 -
          x.1.1.b * (h : SL(2, ℤ)) 0 0 * (2 * (h : SL(2, ℤ)) 0 1) +
          x.1.1.c * (h : SL(2, ℤ)) 0 0 ^ 2 =
        4 * x.1.1.a * (h : SL(2, ℤ)) 0 1 ^ 2 -
          2 * x.1.1.b * (h : SL(2, ℤ)) 0 0 * (h : SL(2, ℤ)) 0 1 +
          x.1.1.c * (h : SL(2, ℤ)) 0 0 ^ 2
      ring
  let eOrb8 := TauCeti.MulAction.orbitRelQuotientCongr gamma0EightMulEquivGamma24.symm
    dEquiv8 hequiv8
  rw [← finsum_comp_equiv eOrb8,
    finsum_congr fun o ↦ by rw [cardStabilizerOnOrbit_orbitRelQuotientCongr]]
  have hsub2 := finsum_orbit_subtype (G := H24) (X := posDef m)
    (P := fun x ↦ ((2 : ℕ) : ℤ) ∣ x.1.a) (fun γ x ↦ gamma0_dvd_a_smul_iff (hle2 γ.2) x)
  rw [hsub2, finsum_subgroup_orbit_posDef H24 (fun x : posDef m ↦ ((2 : ℕ) : ℤ) ∣ x.1.a)
    (fun hγ x ↦ gamma0_dvd_a_smul_iff (hle2 hγ) x),
    levelHurwitzClassNumber_of_ne_zero hm, Finset.mul_sum, ← Finset.sum_coe_sort (reducedForms m)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  set x : posDef m := ⟨f.1, mem_posDef_of_mem_reducedForms f.2⟩
  have hcard4 :
      Nat.card {c : SL(2, ℤ) ⧸ H24 //
        Quotient.liftOn' c (fun g : SL(2, ℤ) ↦ ((2 : ℕ) : ℤ) ∣ (g⁻¹ • x).1.a)
          (fun g₁ g₂ hrel ↦ propext <| by
            have hmem : g₁⁻¹ * g₂ ∈ H24 := QuotientGroup.leftRel_apply.mp hrel
            have heq : g₁⁻¹ • x = (g₁⁻¹ * g₂) • (g₂⁻¹ • x) := by rw [mul_smul, smul_inv_smul]
            rw [heq]; exact gamma0_dvd_a_smul_iff (hle2 hmem) _)} =
      4 * projLineQuadZeros 2 x.1 := by
    rw [← card_gamma0_coset_dvd_a_eq_projLineQuadZeros (N := 2) x, ← card_gamma0_two_quot_gamma24,
      ← Nat.card_prod]
    let Q2 : SL(2, ℤ) ⧸ Gamma0 2 → Prop := fun q ↦
      Quotient.liftOn' q (fun g : SL(2, ℤ) ↦ ((2 : ℕ) : ℤ) ∣ (g⁻¹ • x).1.a)
        (fun g₁ g₂ hrel ↦ propext <| by
          have hmem : g₁⁻¹ * g₂ ∈ Gamma0 2 := QuotientGroup.leftRel_apply.mp hrel
          have heq : g₁⁻¹ • x = (g₁⁻¹ * g₂) • (g₂⁻¹ • x) := by rw [mul_smul, smul_inv_smul]
          rw [heq]; exact gamma0_dvd_a_smul_iff hmem _)
    refine (Nat.card_congr (Equiv.ofBijective
      (fun p : (Gamma0 2 ⧸ H24.subgroupOf (Gamma0 2)) × {q : SL(2, ℤ) ⧸ Gamma0 2 // Q2 q} ↦
        ⟨Quotient.liftOn' p.1
          (fun k : Gamma0 2 ↦ ((p.2.1.out * k.1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ H24))
          (fun k₁ k₂ hk ↦ QuotientGroup.eq.mpr <| by
            have hmem : k₁.1⁻¹ * k₂.1 ∈ H24 :=
              Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (Quotient.sound hk))
            simpa [mul_assoc] using hmem), by
          obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective p.1
          rw [← hk]
          change ((2 : ℕ) : ℤ) ∣ ((p.2.1.out * k.1)⁻¹ • x).1.a
          rw [_root_.mul_inv_rev, mul_smul]
          refine (gamma0_dvd_a_smul_iff ((Gamma0 2).inv_mem k.2) _).mpr ?_
          have hout : (p.2.1.out : SL(2, ℤ) ⧸ Gamma0 2) = p.2.1 := Quotient.out_eq' p.2.1
          have hq : Q2 (p.2.1.out : SL(2, ℤ) ⧸ Gamma0 2) := by
            rw [hout]
            exact p.2.2
          exact hq⟩)
      ⟨?_, ?_⟩)).symm
    · rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ heq
      obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective u₁
      obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective u₂
      have hH24 : (q₁.1.out * k₁.1)⁻¹ * (q₂.1.out * k₂.1) ∈ H24 :=
        QuotientGroup.eq.mp (congrArg Subtype.val heq)
      have hG2 : q₁.1.out⁻¹ * q₂.1.out ∈ Gamma0 2 := by
        have h1 : k₁.1 * ((q₁.1.out * k₁.1)⁻¹ * (q₂.1.out * k₂.1)) * k₂.1⁻¹ ∈ Gamma0 2 :=
          (Gamma0 2).mul_mem ((Gamma0 2).mul_mem k₁.2 (hle2 hH24)) ((Gamma0 2).inv_mem k₂.2)
        simpa [mul_assoc] using h1
      have hq_eq : q₁ = q₂ := Subtype.ext <| by
        have ho₁ : (q₁.1.out : SL(2, ℤ) ⧸ Gamma0 2) = q₁.1 := Quotient.out_eq' q₁.1
        have ho₂ : (q₂.1.out : SL(2, ℤ) ⧸ Gamma0 2) = q₂.1 := Quotient.out_eq' q₂.1
        rw [← ho₁, ← ho₂]
        exact QuotientGroup.eq.mpr hG2
      subst hq_eq
      refine Prod.ext (QuotientGroup.eq.mpr ?_) rfl
      change k₁.1⁻¹ * k₂.1 ∈ H24
      simpa [mul_assoc] using hH24
    · rintro ⟨c, hc⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      let q : {q : SL(2, ℤ) ⧸ Gamma0 2 // Q2 q} := ⟨(g : SL(2, ℤ) ⧸ Gamma0 2), hc⟩
      have hmem : q.1.out⁻¹ * g ∈ Gamma0 2 := by
        apply QuotientGroup.eq.mp
        exact Quotient.out_eq' (g : SL(2, ℤ) ⧸ Gamma0 2)
      refine ⟨(((⟨q.1.out⁻¹ * g, hmem⟩ : Gamma0 2) :
        Gamma0 2 ⧸ H24.subgroupOf (Gamma0 2)), q), Subtype.ext ?_⟩
      change ((q.1.out * (q.1.out⁻¹ * g) : SL(2, ℤ)) : SL(2, ℤ) ⧸ H24) = (g : SL(2, ℤ) ⧸ H24)
      rw [mul_inv_cancel_left]
  rw [hcard4]
  push_cast; ring

end SubgroupBurnside

end ModularForm
