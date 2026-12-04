module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Lattice Dispersion and Discrete Difference Operators

This module develops foundational spectral dispersion quantities and discrete difference operators
on the periodic $1$-dimensional lattice $\mathbb{Z}/N\mathbb{Z}$:

1. **Periodic acoustic dispersion frequency (`Dynamics.periodicAcousticFreq`)**: the
   nearest-neighbor harmonic chain dispersion relation
   $\omega(k) = 2 \sin(\pi \cdot \mathrm{val}(k) / N)$ on $k \in \mathbb{Z}/N\mathbb{Z}$, with
   zero-mode vanishing, negation symmetry $k \mapsto -k$, nonnegativity, strict positivity and
   nonvanishing on $k \neq 0$ ($N \neq 0$), the uniform upper bound $\omega(k) \le 2$, direct
   evaluation on $0 \le m < N$, integer-lift formula $\omega(m \bmod N) = 2 |\sin(\pi m / N)|$,
   and double-angle cosine identity.
2. **Brillouin-zone signed wave numbers (`Dynamics.signedWaveNumber`)**: canonical centered
   representatives in $(-N/2, N/2] \cap \mathbb{Z}$, round-trip cast recovery
   `((signedWaveNumber N k : ℤ) : ZMod N) = k`, strict lower and upper bounds
   $-N < 2 \cdot \mathrm{signedWaveNumber}(N, k) \le N$, negation equivariance inside the
   open Brillouin zone $2 \cdot \mathrm{val}(k) < N$, nonvanishing equivalence, nonvanishing of
   $\sin(\pi \cdot \mathrm{signedWaveNumber}(N, k) / N)$ for $k \neq 0$, signed dispersion formula
   $\omega(k) = 2 |\sin(\pi \cdot \mathrm{signedWaveNumber}(N, k) / N)|$, injectivity, and exact
   low-mode evaluations for $\pm 1, \pm 2, \pm 3, \pm 4$.
3. **Discrete periodic difference and Laplacian operators (`Dynamics.periodicDiff`,
   `Dynamics.periodicLaplacian`)**: forward difference $(\Delta^+ u)_j = u_{j + 1} - u_j$,
   centered second-order Laplacian $(\Delta u)_j = u_{j + 1} - 2 u_j + u_{j - 1}$, second-difference
   factorization $(\Delta u)_j = (\Delta^+ u)_j - (\Delta^+ u)_{j - 1}$, algebraic linearity,
   telescoping conservation laws $\sum_j (\Delta^+ u)_j = 0$ and $\sum_j (\Delta u)_j = 0$,
   discrete summation by parts, discrete Green's identity
   $\sum_j (\Delta u)_j v_j = -\sum_j (\Delta^+ u)_j (\Delta^+ v)_j$, self-adjointness,
   nonpositive Dirichlet energy, and constant-kernel characterization.
4. **Non-vacuity and sharpness witnesses**: exact Nyquist and quarter-period dispersion values
   on $\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and $\mathbb{Z}/6\mathbb{Z}$,
   Brillouin-zone fold witnesses, and Nyquist eigenmode energy witnesses.

## Main declarations

- `Dynamics.periodicAcousticFreq`, `Dynamics.periodicAcousticFreq_def`,
  `Dynamics.periodicAcousticFreq_zero`, `Dynamics.periodicAcousticFreq_neg`,
  `Dynamics.periodicAcousticFreq_nonneg`, `Dynamics.periodicAcousticFreq_pos`,
  `Dynamics.periodicAcousticFreq_ne_zero`, `Dynamics.periodicAcousticFreq_le_two`,
  `Dynamics.periodicAcousticFreq_natCast_eq`, `Dynamics.periodicAcousticFreq_intCast_eq_abs_sin`,
  `Dynamics.periodicAcousticFreq_eq_zero_iff`, `Dynamics.periodicAcousticFreq_sq`.
- `Dynamics.signedWaveNumber`, `Dynamics.signedWaveNumber_def`, `Dynamics.signedWaveNumber_zero`,
  `Dynamics.intCast_signedWaveNumber`, `Dynamics.two_mul_signedWaveNumber_bounds`,
  `Dynamics.signedWaveNumber_neg_of_two_mul_lt`, `Dynamics.signedWaveNumber_ne_zero_iff`,
  `Dynamics.sin_pi_signedWaveNumber_ne_zero`,
  `Dynamics.periodicAcousticFreq_eq_two_mul_abs_sin_signed`,
  `Dynamics.periodicAcousticFreq_sq_signed`, `Dynamics.abs_signedWaveNumber_mul_two_le`,
  `Dynamics.signedWaveNumber_injective`, `Dynamics.signedWaveNumber_one`,
  `Dynamics.signedWaveNumber_neg_one`, `Dynamics.signedWaveNumber_two`,
  `Dynamics.signedWaveNumber_neg_two`, `Dynamics.signedWaveNumber_three`,
  `Dynamics.signedWaveNumber_neg_three`, `Dynamics.signedWaveNumber_four`,
  `Dynamics.signedWaveNumber_neg_four`.
- `Dynamics.periodicDiff`, `Dynamics.periodicDiff_def`, `Dynamics.periodicDiff_apply`,
  `Dynamics.periodicLaplacian`, `Dynamics.periodicLaplacian_def`,
  `Dynamics.periodicLaplacian_apply`, `Dynamics.periodicLaplacian_eq_sub_periodicDiff`,
  `Dynamics.periodicDiff_add`, `Dynamics.periodicDiff_neg`, `Dynamics.periodicDiff_sub`,
  `Dynamics.periodicDiff_smul`, `Dynamics.periodicDiff_const`,
  `Dynamics.periodicLaplacian_add`, `Dynamics.periodicLaplacian_neg`,
  `Dynamics.periodicLaplacian_sub`, `Dynamics.periodicLaplacian_smul`,
  `Dynamics.periodicLaplacian_const`, `Dynamics.sum_periodicDiff_eq_zero`,
  `Dynamics.sum_periodicLaplacian_eq_zero`, `Dynamics.sum_periodicDiff_mul_eq_neg`,
  `Dynamics.sum_periodicLaplacian_mul_eq_neg_sum_periodicDiff`,
  `Dynamics.sum_periodicLaplacian_mul_comm`, `Dynamics.sum_periodicLaplacian_mul_self`,
  `Dynamics.sum_periodicLaplacian_mul_self_nonpos`,
  `Dynamics.periodicDiff_eq_zero_iff_const`.
- `Dynamics.periodicAcousticFreq_two_one`, `Dynamics.periodicAcousticFreq_four_one`,
  `Dynamics.periodicAcousticFreq_six_one`, `Dynamics.signedWaveNumber_four_two_and_three`,
  `Dynamics.periodicLaplacian_four_alternating`.
-/

public section

namespace Dynamics

/-! ### Periodic Acoustic Dispersion Frequency -/

section AcousticDispersion

/-- Periodic acoustic dispersion frequency
$\omega(k) = 2 \sin(\pi \cdot \mathrm{val}(k) / N)$ for wave mode $k \in \mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def periodicAcousticFreq (N : ℕ) (k : ZMod N) : ℝ :=
  2 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ))

/-- Definitional unfolding of `Dynamics.periodicAcousticFreq`. -/
theorem periodicAcousticFreq_def (N : ℕ) (k : ZMod N) :
    periodicAcousticFreq N k = 2 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
  rfl

/-- The zero wave mode has vanishing acoustic dispersion frequency. -/
@[simp, grind =]
theorem periodicAcousticFreq_zero (N : ℕ) : periodicAcousticFreq N 0 = 0 := by
  simp [periodicAcousticFreq_def]

/-- Acoustic dispersion frequency is invariant under wave-number negation $k \mapsto -k$. -/
@[simp, grind =]
theorem periodicAcousticFreq_neg (N : ℕ) (k : ZMod N) :
    periodicAcousticFreq N (-k) = periodicAcousticFreq N k := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [periodicAcousticFreq_def]
  · have : NeZero N := ⟨hN⟩
    by_cases hk : k = 0
    · subst hk; simp
    · rw [periodicAcousticFreq_def, periodicAcousticFreq_def, ZMod.neg_val, ite_eq_right hk]
      rw [Nat.cast_sub (ZMod.val_le k)]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hpi : Real.pi * ((N : ℝ) - (k.val : ℝ)) / (N : ℝ) =
          Real.pi - Real.pi * (k.val : ℝ) / (N : ℝ) := by
        field_simp
      rw [hpi, Real.sin_pi_sub]

/-- Acoustic dispersion frequency is nonnegative for all $N \in \mathbb{N}$ and
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem periodicAcousticFreq_nonneg (N : ℕ) (k : ZMod N) :
    0 ≤ periodicAcousticFreq N k := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [periodicAcousticFreq_def]
  · have : NeZero N := ⟨hN⟩
    rw [periodicAcousticFreq_def]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have h0 : 0 ≤ Real.pi * (k.val : ℝ) / (N : ℝ) := by positivity
    have hpi : Real.pi * (k.val : ℝ) / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]
      have hle : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (ZMod.val_le k)
      nlinarith [Real.pi_pos]
    exact mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)

/-- Every nonzero wave mode $k \neq 0$ in $\mathbb{Z}/N\mathbb{Z}$ ($N \neq 0$) has strictly
positive acoustic dispersion frequency. -/
theorem periodicAcousticFreq_pos {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    0 < periodicAcousticFreq N k := by
  rw [periodicAcousticFreq_def]
  have hkpos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h0 : 0 < Real.pi * (k.val : ℝ) / (N : ℝ) := by positivity
  have hpi : Real.pi * (k.val : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have hlt : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt k)
    nlinarith [Real.pi_pos]
  exact mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi h0 hpi)

/-- Every nonzero wave mode $k \neq 0$ in $\mathbb{Z}/N\mathbb{Z}$ ($N \neq 0$) has nonzero
acoustic dispersion frequency. -/
theorem periodicAcousticFreq_ne_zero {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    periodicAcousticFreq N k ≠ 0 :=
  (periodicAcousticFreq_pos hk).ne'

/-- Characterization of vanishing acoustic dispersion frequency on $\mathbb{Z}/N\mathbb{Z}$
($N \neq 0$): $\omega(k) = 0 \iff k = 0$. -/
theorem periodicAcousticFreq_eq_zero_iff {N : ℕ} [NeZero N] (k : ZMod N) :
    periodicAcousticFreq N k = 0 ↔ k = 0 :=
  ⟨fun h0 ↦ by by_contra hk; exact periodicAcousticFreq_ne_zero hk h0,
    fun hk ↦ hk ▸ periodicAcousticFreq_zero N⟩

/-- Acoustic dispersion frequency is bounded above by $2$. -/
theorem periodicAcousticFreq_le_two (N : ℕ) (k : ZMod N) :
    periodicAcousticFreq N k ≤ 2 := by
  rw [periodicAcousticFreq_def]
  linarith [Real.sin_le_one (Real.pi * (k.val : ℝ) / (N : ℝ))]

/-- For $0 \le m < N$, `periodicAcousticFreq N (m : ZMod N)` evaluates directly at $m$. -/
theorem periodicAcousticFreq_natCast_eq {N m : ℕ} (hm : m < N) :
    periodicAcousticFreq N (m : ZMod N) = 2 * Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) := by
  rw [periodicAcousticFreq_def, ZMod.val_natCast_of_lt hm]

/-- For any integer wave index $m \in \mathbb{Z}$ and $N \neq 0$,
$\omega(m \bmod N) = 2 |\sin(\pi m / N)|$. -/
theorem periodicAcousticFreq_intCast_eq_abs_sin {N : ℕ} [NeZero N] (m : ℤ) :
    periodicAcousticFreq N (m : ZMod N) =
      2 * |Real.sin (Real.pi * (m : ℝ) / (N : ℝ))| := by
  have hnonneg : 0 ≤ Real.sin (Real.pi * ((m : ZMod N).val : ℝ) / (N : ℝ)) := by
    have h := periodicAcousticFreq_nonneg N (m : ZMod N)
    rw [periodicAcousticFreq_def] at h
    linarith
  have hdiv : ((m : ZMod N).val : ℤ) + (N : ℤ) * (m / (N : ℤ)) = m := by
    rw [ZMod.val_intCast m]
    exact Int.emod_add_mul_ediv m (N : ℤ)
  have hdivR : (m : ℝ) = ((m : ZMod N).val : ℝ) + ((m / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
    have h1 : (m : ℝ) = (((m : ZMod N).val : ℤ) + (N : ℤ) * (m / (N : ℤ)) : ℤ) :=
      congrArg Int.cast hdiv.symm
    push_cast at h1
    linarith
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : Real.pi * (m : ℝ) / (N : ℝ) =
      Real.pi * ((m : ZMod N).val : ℝ) / (N : ℝ) + ((m / (N : ℤ) : ℤ) : ℝ) * Real.pi := by
    rw [hdivR]
    field_simp
  rw [periodicAcousticFreq_def, harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul, abs_of_nonneg hnonneg]

/-- Double-angle cosine identity for squared acoustic dispersion frequency:
$\omega(k)^2 = 2 (1 - \cos(2 \pi \cdot \mathrm{val}(k) / N))$. -/
theorem periodicAcousticFreq_sq (N : ℕ) (k : ZMod N) :
    periodicAcousticFreq N k ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ))) := by
  rw [periodicAcousticFreq_def]
  have h2 : 2 * Real.pi * (k.val : ℝ) / (N : ℝ) =
      2 * (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
    ring
  rw [h2, Real.cos_two_mul, Real.cos_sq']
  ring

end AcousticDispersion

/-! ### Brillouin-Zone Signed Wave Numbers -/

section SignedWaveNumber

/-- Signed Brillouin-zone wave number in $(-N/2, N/2] \cap \mathbb{Z}$ associated with
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
def signedWaveNumber (N : ℕ) (k : ZMod N) : ℤ :=
  if 2 * k.val ≤ N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ)

/-- Definitional unfolding of `Dynamics.signedWaveNumber`. -/
theorem signedWaveNumber_def (N : ℕ) (k : ZMod N) :
    signedWaveNumber N k =
      if 2 * k.val ≤ N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ) := by
  rfl

/-- The zero residue class has signed wave number $0$. -/
@[simp, grind =]
theorem signedWaveNumber_zero (N : ℕ) : signedWaveNumber N 0 = 0 := by
  simp [signedWaveNumber_def]

/-- Casting `signedWaveNumber N k` back into $\mathbb{Z}/N\mathbb{Z}$ recovers $k$. -/
@[simp]
theorem intCast_signedWaveNumber {N : ℕ} [NeZero N] (k : ZMod N) :
    ((signedWaveNumber N k : ℤ) : ZMod N) = k := by
  rw [signedWaveNumber_def]
  split_ifs <;> simp

/-- Doubled signed wave number lies strictly above $-N$ and at most $N$:
$-N < 2 \cdot \mathrm{signedWaveNumber}(N, k) \le N$. -/
theorem two_mul_signedWaveNumber_bounds {N : ℕ} [NeZero N] (k : ZMod N) :
    -(N : ℤ) < 2 * signedWaveNumber N k ∧ 2 * signedWaveNumber N k ≤ (N : ℤ) := by
  have hlt : k.val < N := ZMod.val_lt k
  have hpos : 0 < N := NeZero.pos N
  rw [signedWaveNumber_def]
  split_ifs with h <;> omega

/-- Absolute-value Brillouin-zone bound: $2 |\mathrm{signedWaveNumber}(N, k)| \le N$. -/
theorem abs_signedWaveNumber_mul_two_le {N : ℕ} [NeZero N] (k : ZMod N) :
    2 * |signedWaveNumber N k| ≤ (N : ℤ) := by
  obtain ⟨hlo, hhi⟩ := two_mul_signedWaveNumber_bounds k
  rcases abs_choice (signedWaveNumber N k) with h | h <;> rw [h] <;> omega

/-- For nonzero modes strictly inside the Brillouin zone ($2 \cdot \mathrm{val}(k) < N$), negation
in $\mathbb{Z}/N\mathbb{Z}$ negates the signed wave number. -/
theorem signedWaveNumber_neg_of_two_mul_lt {N : ℕ} [NeZero N] {k : ZMod N}
    (hk0 : k ≠ 0) (hk : 2 * k.val < N) :
    signedWaveNumber N (-k) = -signedWaveNumber N k := by
  have hle : 2 * k.val ≤ N := hk.le
  have hneg_val : (-k).val = N - k.val := by
    rw [ZMod.neg_val, ite_eq_right hk0]
  have hnot : ¬ (2 * (-k).val ≤ N) := by omega
  rw [signedWaveNumber_def, ite_eq_right hnot, signedWaveNumber_def, ite_eq_left hle, hneg_val]
  omega

/-- A residue class $k \in \mathbb{Z}/N\mathbb{Z}$ ($N \neq 0$) has nonzero signed wave number
if and only if $k \neq 0$. -/
theorem signedWaveNumber_ne_zero_iff {N : ℕ} [NeZero N] (k : ZMod N) :
    signedWaveNumber N k ≠ 0 ↔ k ≠ 0 := by
  refine ⟨fun h hk ↦ h ?_, fun hk h0 ↦ hk ?_⟩
  · subst hk; exact signedWaveNumber_zero N
  · have hcast := congrArg (Int.cast : ℤ → ZMod N) h0
    simpa [intCast_signedWaveNumber] using hcast

/-- The signed Brillouin-zone wave number map $k \mapsto \mathrm{signedWaveNumber}(N, k)$ is
injective for every $N \neq 0$. -/
theorem signedWaveNumber_injective (N : ℕ) [NeZero N] :
    Function.Injective (signedWaveNumber N) := by
  intro k₁ k₂ h
  have hcast := congrArg (Int.cast : ℤ → ZMod N) h
  simpa [intCast_signedWaveNumber] using hcast

/-- For every nonzero mode $k \neq 0$ in $\mathbb{Z}/N\mathbb{Z}$ ($N \neq 0$),
$\sin(\pi \cdot \mathrm{signedWaveNumber}(N, k) / N) \neq 0$. -/
theorem sin_pi_signedWaveNumber_ne_zero {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    Real.sin (Real.pi * (signedWaveNumber N k : ℝ) / (N : ℝ)) ≠ 0 := by
  have hm_ne : signedWaveNumber N k ≠ 0 := (signedWaveNumber_ne_zero_iff k).mpr hk
  obtain ⟨hlo, hhi⟩ := two_mul_signedWaveNumber_bounds k
  have hloR : -(N : ℝ) < 2 * (signedWaveNumber N k : ℝ) := by exact_mod_cast hlo
  have hhiR : 2 * (signedWaveNumber N k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpiN : 0 < Real.pi * (N : ℝ) := mul_pos Real.pi_pos hNpos
  have hxlo : -Real.pi < Real.pi * (signedWaveNumber N k : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNpos]
    have h1 : -Real.pi * (N : ℝ) < 2 * (Real.pi * (signedWaveNumber N k : ℝ)) := by
      nlinarith [Real.pi_pos]
    linarith
  have hxhi : Real.pi * (signedWaveNumber N k : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 2 * (Real.pi * (signedWaveNumber N k : ℝ)) ≤ Real.pi * (N : ℝ) := by
      nlinarith [Real.pi_pos]
    linarith
  intro hsin
  rw [Real.sin_eq_zero_iff_of_lt_of_lt hxlo hxhi] at hsin
  have hm0 : (signedWaveNumber N k : ℝ) = 0 := by
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hsin).resolve_right hNpos.ne') with hpi | hm
    · exact (Real.pi_ne_zero hpi).elim
    · exact hm
  exact hm_ne (Int.cast_eq_zero.mp hm0)

/-- Acoustic dispersion frequency expressed in terms of the signed Brillouin-zone wave number:
$\omega(k) = 2 |\sin(\pi \cdot \mathrm{signedWaveNumber}(N, k) / N)|$. -/
theorem periodicAcousticFreq_eq_two_mul_abs_sin_signed {N : ℕ} [NeZero N] (k : ZMod N) :
    periodicAcousticFreq N k =
      2 * |Real.sin (Real.pi * (signedWaveNumber N k : ℝ) / (N : ℝ))| := by
  have h : periodicAcousticFreq N ((signedWaveNumber N k : ℤ) : ZMod N) =
      2 * |Real.sin (Real.pi * (signedWaveNumber N k : ℝ) / (N : ℝ))| :=
    periodicAcousticFreq_intCast_eq_abs_sin (signedWaveNumber N k)
  rw [intCast_signedWaveNumber] at h
  exact h

/-- Squared acoustic dispersion frequency in terms of the signed Brillouin-zone wave number:
$\omega(k)^2 = 4 \sin^2(\pi \cdot \mathrm{signedWaveNumber}(N, k) / N)$. -/
theorem periodicAcousticFreq_sq_signed {N : ℕ} [NeZero N] (k : ZMod N) :
    periodicAcousticFreq N k ^ 2 =
      4 * Real.sin (Real.pi * (signedWaveNumber N k : ℝ) / (N : ℝ)) ^ 2 := by
  rw [periodicAcousticFreq_eq_two_mul_abs_sin_signed, mul_pow, sq_abs]
  ring

private lemma signedWaveNumber_natCast_of_two_mul_le {N m : ℕ} (hm : 2 * m ≤ N) :
    signedWaveNumber N (m : ZMod N) = (m : ℤ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : m = 0 := by omega
    simp
  · have : NeZero N := ⟨hN⟩
    have hlt : m < N := by omega
    rw [signedWaveNumber_def, ZMod.val_natCast_of_lt hlt, ite_eq_left hm]

private lemma signedWaveNumber_neg_natCast_of_two_mul_lt {N m : ℕ} (hm0 : 0 < m)
    (hm : 2 * m < N) :
    signedWaveNumber N (-(m : ZMod N)) = -(m : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  have hlt : m < N := by omega
  have hne : (m : ZMod N) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  have hval : 2 * (m : ZMod N).val < N := by
    rwa [ZMod.val_natCast_of_lt hlt]
  rw [signedWaveNumber_neg_of_two_mul_lt hne hval,
    signedWaveNumber_natCast_of_two_mul_le hm.le]

/-- Signed wave number of $1 \in \mathbb{Z}/N\mathbb{Z}$ equals $1$ for $N \ge 2$. -/
theorem signedWaveNumber_one {N : ℕ} (hN : 2 ≤ N) : signedWaveNumber N 1 = 1 := by
  simpa using signedWaveNumber_natCast_of_two_mul_le (N := N) (m := 1) (by omega)

/-- Signed wave number of $-1 \in \mathbb{Z}/N\mathbb{Z}$ equals $-1$ for $N \ge 3$. -/
theorem signedWaveNumber_neg_one {N : ℕ} (hN : 3 ≤ N) : signedWaveNumber N (-1) = -1 := by
  simpa using signedWaveNumber_neg_natCast_of_two_mul_lt (N := N) (m := 1) one_pos (by omega)

/-- Signed wave number of $2 \in \mathbb{Z}/N\mathbb{Z}$ equals $2$ for $N \ge 4$. -/
theorem signedWaveNumber_two {N : ℕ} (hN : 4 ≤ N) : signedWaveNumber N 2 = 2 := by
  simpa using signedWaveNumber_natCast_of_two_mul_le (N := N) (m := 2) (by omega)

/-- Signed wave number of $-2 \in \mathbb{Z}/N\mathbb{Z}$ equals $-2$ for $N \ge 5$. -/
theorem signedWaveNumber_neg_two {N : ℕ} (hN : 5 ≤ N) : signedWaveNumber N (-2) = -2 := by
  simpa using signedWaveNumber_neg_natCast_of_two_mul_lt (N := N) (m := 2) (by omega) (by omega)

/-- Signed wave number of $3 \in \mathbb{Z}/N\mathbb{Z}$ equals $3$ for $N \ge 6$. -/
theorem signedWaveNumber_three {N : ℕ} (hN : 6 ≤ N) : signedWaveNumber N 3 = 3 := by
  simpa using signedWaveNumber_natCast_of_two_mul_le (N := N) (m := 3) (by omega)

/-- Signed wave number of $-3 \in \mathbb{Z}/N\mathbb{Z}$ equals $-3$ for $N \ge 7$. -/
theorem signedWaveNumber_neg_three {N : ℕ} (hN : 7 ≤ N) : signedWaveNumber N (-3) = -3 := by
  simpa using signedWaveNumber_neg_natCast_of_two_mul_lt (N := N) (m := 3) (by omega) (by omega)

/-- Signed wave number of $4 \in \mathbb{Z}/N\mathbb{Z}$ equals $4$ for $N \ge 8$. -/
theorem signedWaveNumber_four {N : ℕ} (hN : 8 ≤ N) : signedWaveNumber N 4 = 4 := by
  simpa using signedWaveNumber_natCast_of_two_mul_le (N := N) (m := 4) (by omega)

/-- Signed wave number of $-4 \in \mathbb{Z}/N\mathbb{Z}$ equals $-4$ for $N \ge 9$. -/
theorem signedWaveNumber_neg_four {N : ℕ} (hN : 9 ≤ N) : signedWaveNumber N (-4) = -4 := by
  simpa using signedWaveNumber_neg_natCast_of_two_mul_lt (N := N) (m := 4) (by omega) (by omega)

end SignedWaveNumber

/-! ### Discrete Periodic Difference and Laplacian Operators -/

section DiscreteOperators

/-- Discrete forward difference operator $(\Delta^+ u)_j = u_{j + 1} - u_j$ on periodic
lattice configurations $u : \mathbb{Z}/N\mathbb{Z} \to \alpha$. -/
def periodicDiff {α : Type*} [Sub α] (N : ℕ) (u : ZMod N → α) (j : ZMod N) : α :=
  u (j + 1) - u j

/-- Definitional unfolding of `Dynamics.periodicDiff`. -/
theorem periodicDiff_def {α : Type*} [Sub α] (N : ℕ) (u : ZMod N → α) :
    periodicDiff N u = fun j ↦ u (j + 1) - u j := by
  rfl

/-- Pointwise evaluation of `Dynamics.periodicDiff`. -/
@[simp, grind =]
theorem periodicDiff_apply {α : Type*} [Sub α] (N : ℕ) (u : ZMod N → α) (j : ZMod N) :
    periodicDiff N u j = u (j + 1) - u j := by
  rfl

/-- Discrete second-order periodic Laplacian
$(\Delta u)_j = u_{j + 1} - 2 u_j + u_{j - 1}$ on $\mathbb{Z}/N\mathbb{Z}$. -/
def periodicLaplacian {α : Type*} [AddCommGroup α] (N : ℕ) (u : ZMod N → α) (j : ZMod N) : α :=
  u (j + 1) - (u j + u j) + u (j - 1)

/-- Definitional unfolding of `Dynamics.periodicLaplacian`. -/
theorem periodicLaplacian_def {α : Type*} [AddCommGroup α] (N : ℕ) (u : ZMod N → α) :
    periodicLaplacian N u = fun j ↦ u (j + 1) - (u j + u j) + u (j - 1) := by
  rfl

/-- Pointwise evaluation of `Dynamics.periodicLaplacian`. -/
@[simp, grind =]
theorem periodicLaplacian_apply {α : Type*} [AddCommGroup α] (N : ℕ) (u : ZMod N → α)
    (j : ZMod N) :
    periodicLaplacian N u j = u (j + 1) - (u j + u j) + u (j - 1) := by
  rfl

/-- Factoring the periodic discrete Laplacian as the backward difference of the forward
difference: $(\Delta u)_j = (\Delta^+ u)_j - (\Delta^+ u)_{j - 1}$. -/
theorem periodicLaplacian_eq_sub_periodicDiff {α : Type*} [AddCommGroup α]
    (N : ℕ) (u : ZMod N → α) (j : ZMod N) :
    periodicLaplacian N u j = periodicDiff N u j - periodicDiff N u (j - 1) := by
  simp only [periodicLaplacian_apply, periodicDiff_apply, sub_add_cancel]
  abel

/-- Additivity of `Dynamics.periodicDiff` in the lattice configuration. -/
theorem periodicDiff_add {α : Type*} [AddCommGroup α] (N : ℕ) (u v : ZMod N → α)
    (j : ZMod N) :
    periodicDiff N (u + v) j = periodicDiff N u j + periodicDiff N v j := by
  simp only [periodicDiff_apply, Pi.add_apply]
  abel

/-- Negation equivariance of `Dynamics.periodicDiff`. -/
theorem periodicDiff_neg {α : Type*} [AddCommGroup α] (N : ℕ) (u : ZMod N → α) (j : ZMod N) :
    periodicDiff N (-u) j = -periodicDiff N u j := by
  simp only [periodicDiff_apply, Pi.neg_apply]
  abel

/-- Subtraction equivariance of `Dynamics.periodicDiff`. -/
theorem periodicDiff_sub {α : Type*} [AddCommGroup α] (N : ℕ) (u v : ZMod N → α)
    (j : ZMod N) :
    periodicDiff N (u - v) j = periodicDiff N u j - periodicDiff N v j := by
  simp only [periodicDiff_apply, Pi.sub_apply]
  abel

/-- Scalar-multiplication equivariance of `Dynamics.periodicDiff`. -/
theorem periodicDiff_smul {R α : Type*} [Ring R] [AddCommGroup α] [Module R α]
    (N : ℕ) (c : R) (u : ZMod N → α) (j : ZMod N) :
    periodicDiff N (c • u) j = c • periodicDiff N u j := by
  simp only [periodicDiff_apply, Pi.smul_apply, smul_sub]

/-- Every constant configuration has zero periodic forward difference. -/
theorem periodicDiff_const {α : Type*} [AddCommGroup α] (N : ℕ) (c : α) (j : ZMod N) :
    periodicDiff N (fun _ ↦ c) j = 0 := by
  simp only [periodicDiff_apply, sub_self]

/-- Additivity of `Dynamics.periodicLaplacian` in the lattice configuration. -/
theorem periodicLaplacian_add {α : Type*} [AddCommGroup α] (N : ℕ) (u v : ZMod N → α)
    (j : ZMod N) :
    periodicLaplacian N (u + v) j = periodicLaplacian N u j + periodicLaplacian N v j := by
  simp only [periodicLaplacian_eq_sub_periodicDiff, periodicDiff_add]
  abel

/-- Negation equivariance of `Dynamics.periodicLaplacian`. -/
theorem periodicLaplacian_neg {α : Type*} [AddCommGroup α] (N : ℕ) (u : ZMod N → α)
    (j : ZMod N) :
    periodicLaplacian N (-u) j = -periodicLaplacian N u j := by
  simp only [periodicLaplacian_eq_sub_periodicDiff, periodicDiff_neg]
  abel

/-- Subtraction equivariance of `Dynamics.periodicLaplacian`. -/
theorem periodicLaplacian_sub {α : Type*} [AddCommGroup α] (N : ℕ) (u v : ZMod N → α)
    (j : ZMod N) :
    periodicLaplacian N (u - v) j = periodicLaplacian N u j - periodicLaplacian N v j := by
  simp only [periodicLaplacian_eq_sub_periodicDiff, periodicDiff_sub]
  abel

/-- Scalar-multiplication equivariance of `Dynamics.periodicLaplacian`. -/
theorem periodicLaplacian_smul {R α : Type*} [Ring R] [AddCommGroup α] [Module R α]
    (N : ℕ) (c : R) (u : ZMod N → α) (j : ZMod N) :
    periodicLaplacian N (c • u) j = c • periodicLaplacian N u j := by
  simp only [periodicLaplacian_eq_sub_periodicDiff, periodicDiff_smul, smul_sub]

/-- Every constant configuration has zero periodic discrete Laplacian. -/
theorem periodicLaplacian_const {α : Type*} [AddCommGroup α] (N : ℕ) (c : α) (j : ZMod N) :
    periodicLaplacian N (fun _ ↦ c) j = 0 := by
  simp only [periodicLaplacian_eq_sub_periodicDiff, periodicDiff_const, sub_self]

/-- Telescoping conservation law for the periodic forward difference:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta^+ u)_j = 0$. -/
theorem sum_periodicDiff_eq_zero {α : Type*} [AddCommGroup α]
    (N : ℕ) [NeZero N] (u : ZMod N → α) :
    ∑ j : ZMod N, periodicDiff N u j = 0 := by
  simp only [periodicDiff_apply, Finset.sum_sub_distrib]
  have hshift : (∑ j : ZMod N, u (j + 1)) = ∑ j : ZMod N, u j :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ rfl
  rw [hshift, sub_self]

/-- Total-sum conservation law for the periodic discrete Laplacian:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta u)_j = 0$. -/
theorem sum_periodicLaplacian_eq_zero {α : Type*} [AddCommGroup α]
    (N : ℕ) [NeZero N] (u : ZMod N → α) :
    ∑ j : ZMod N, periodicLaplacian N u j = 0 := by
  simp_rw [periodicLaplacian_eq_sub_periodicDiff, Finset.sum_sub_distrib]
  have hshift :
      (∑ j : ZMod N, periodicDiff N u (j - 1)) = ∑ j : ZMod N, periodicDiff N u j :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun _ ↦ rfl
  rw [hshift, sub_self]

/-- Discrete summation-by-parts identity for the periodic forward difference:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta^+ u)_j v_j =
-\sum_{j \in \mathbb{Z}/N\mathbb{Z}} u_j (\Delta^+ v)_{j - 1}$. -/
theorem sum_periodicDiff_mul_eq_neg {R : Type*} [CommRing R]
    (N : ℕ) [NeZero N] (u v : ZMod N → R) :
    ∑ j : ZMod N, periodicDiff N u j * v j =
      - ∑ j : ZMod N, u j * periodicDiff N v (j - 1) := by
  simp_rw [periodicDiff_apply, sub_mul, Finset.sum_sub_distrib]
  have hshift :
      (∑ j : ZMod N, u (j + 1) * v j) = ∑ j : ZMod N, u j * v (j - 1) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j ↦ by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_add_cancel]
  ring

/-- Discrete Green's identity for the periodic Laplacian:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta u)_j v_j =
-\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta^+ u)_j (\Delta^+ v)_j$. -/
theorem sum_periodicLaplacian_mul_eq_neg_sum_periodicDiff {R : Type*} [CommRing R]
    (N : ℕ) [NeZero N] (u v : ZMod N → R) :
    ∑ j : ZMod N, periodicLaplacian N u j * v j =
      - ∑ j : ZMod N, periodicDiff N u j * periodicDiff N v j := by
  simp_rw [periodicLaplacian_eq_sub_periodicDiff, sub_mul, Finset.sum_sub_distrib]
  have hshift :
      (∑ j : ZMod N, periodicDiff N u (j - 1) * v j) =
        ∑ j : ZMod N, periodicDiff N u j * v (j + 1) :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun j ↦ by
      dsimp [Equiv.subRight]
      rw [sub_add_cancel]
  rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [periodicDiff_apply]
  ring

/-- Formal self-adjointness of `Dynamics.periodicLaplacian` under summation on
$\mathbb{Z}/N\mathbb{Z}$:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta u)_j v_j =
\sum_{j \in \mathbb{Z}/N\mathbb{Z}} u_j (\Delta v)_j$. -/
theorem sum_periodicLaplacian_mul_comm {R : Type*} [CommRing R]
    (N : ℕ) [NeZero N] (u v : ZMod N → R) :
    ∑ j : ZMod N, periodicLaplacian N u j * v j =
      ∑ j : ZMod N, u j * periodicLaplacian N v j := by
  rw [sum_periodicLaplacian_mul_eq_neg_sum_periodicDiff]
  have hsymm :
      (∑ j : ZMod N, periodicDiff N u j * periodicDiff N v j) =
        ∑ j : ZMod N, periodicDiff N v j * periodicDiff N u j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsymm, ← sum_periodicLaplacian_mul_eq_neg_sum_periodicDiff]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Discrete Dirichlet energy identity for `Dynamics.periodicLaplacian`:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta u)_j u_j =
-\sum_{j \in \mathbb{Z}/N\mathbb{Z}} ((\Delta^+ u)_j)^2$. -/
theorem sum_periodicLaplacian_mul_self {R : Type*} [CommRing R]
    (N : ℕ) [NeZero N] (u : ZMod N → R) :
    ∑ j : ZMod N, periodicLaplacian N u j * u j =
      - ∑ j : ZMod N, periodicDiff N u j ^ 2 := by
  rw [sum_periodicLaplacian_mul_eq_neg_sum_periodicDiff]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- Nonpositivity of the real discrete Laplacian quadratic form on $\mathbb{Z}/N\mathbb{Z}$:
$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} (\Delta u)_j u_j \le 0$. -/
theorem sum_periodicLaplacian_mul_self_nonpos (N : ℕ) [NeZero N] (u : ZMod N → ℝ) :
    ∑ j : ZMod N, periodicLaplacian N u j * u j ≤ 0 := by
  rw [sum_periodicLaplacian_mul_self]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- A periodic lattice configuration on $\mathbb{Z}/N\mathbb{Z}$ ($N \neq 0$) has vanishing
forward difference everywhere if and only if it is constant. -/
theorem periodicDiff_eq_zero_iff_const {α : Type*} [AddCommGroup α]
    (N : ℕ) [NeZero N] (u : ZMod N → α) :
    (∀ j : ZMod N, periodicDiff N u j = 0) ↔ ∀ j : ZMod N, u j = u 0 := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hstep : ∀ n : ℕ, u (n : ZMod N) = u 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hd := sub_eq_zero.mp (h (n : ZMod N))
        simpa [Nat.cast_add, Nat.cast_one, ih] using hd
    simpa [ZMod.natCast_zmod_val] using hstep j.val
  · simp only [periodicDiff_apply, h (j + 1), h j, sub_self]

end DiscreteOperators

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nyquist dispersion witness on $\mathbb{Z}/2\mathbb{Z}$: mode $1$ attains the sharp upper
bound $\omega(1) = 2$. -/
theorem periodicAcousticFreq_two_one : periodicAcousticFreq 2 1 = 2 := by
  have h1 : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := by rfl
  rw [h1, periodicAcousticFreq_natCast_eq (by decide)]
  norm_num

/-- Quarter-period dispersion witness on $\mathbb{Z}/4\mathbb{Z}$: $\omega(1) = \sqrt{2}$. -/
theorem periodicAcousticFreq_four_one : periodicAcousticFreq 4 1 = √2 := by
  have h1 : (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) := by rfl
  rw [h1, periodicAcousticFreq_natCast_eq (by decide)]
  norm_num [Real.sin_pi_div_four]
  ring

/-- Sixth-period dispersion witness on $\mathbb{Z}/6\mathbb{Z}$: $\omega(1) = 1$. -/
theorem periodicAcousticFreq_six_one : periodicAcousticFreq 6 1 = 1 := by
  have h1 : (1 : ZMod 6) = ((1 : ℕ) : ZMod 6) := by rfl
  rw [h1, periodicAcousticFreq_natCast_eq (by decide)]
  norm_num

/-- Brillouin-zone boundary and wrap-around witness on $\mathbb{Z}/4\mathbb{Z}$: mode $2$ sits at
the positive zone edge $+2$ while mode $3 = -1$ wraps to $-1$. -/
theorem signedWaveNumber_four_two_and_three :
    signedWaveNumber 4 2 = 2 ∧ signedWaveNumber 4 3 = -1 := by
  refine ⟨signedWaveNumber_two (by decide), ?_⟩
  have h3 : (3 : ZMod 4) = -1 := by decide
  rw [h3]
  exact signedWaveNumber_neg_one (by decide)

/-- Alternating Nyquist eigenmode witness on $\mathbb{Z}/4\mathbb{Z}$: $u_j = (-1)^{j.\mathrm{val}}$
satisfies $(\Delta u)_j = -4 u_j$ and attains discrete Dirichlet energy $-16$. -/
theorem periodicLaplacian_four_alternating :
    let u : ZMod 4 → ℝ := fun j ↦ if Even j.val then 1 else -1
    (∀ j : ZMod 4, periodicLaplacian 4 u j = -4 * u j) ∧
      ∑ j : ZMod 4, periodicLaplacian 4 u j * u j = -16 := by
  intro u
  have hu0 : u 0 = 1 := ite_eq_left (by decide)
  have hu1 : u 1 = -1 := ite_eq_right (by decide)
  have hu2 : u 2 = 1 := ite_eq_left (by decide)
  have hu3 : u 3 = -1 := ite_eq_right (by decide)
  have hcases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have heig : ∀ j : ZMod 4, periodicLaplacian 4 u j = -4 * u j := by
    intro j
    rcases hcases j with rfl | rfl | rfl | rfl
    · rw [periodicLaplacian_apply, show (0 : ZMod 4) + 1 = 1 from rfl,
        show (0 : ZMod 4) - 1 = 3 from rfl, hu0, hu1, hu3]; norm_num
    · rw [periodicLaplacian_apply, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (1 : ZMod 4) - 1 = 0 from rfl, hu0, hu1, hu2]; norm_num
    · rw [periodicLaplacian_apply, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (2 : ZMod 4) - 1 = 1 from rfl, hu1, hu2, hu3]; norm_num
    · rw [periodicLaplacian_apply, show (3 : ZMod 4) + 1 = 0 from rfl,
        show (3 : ZMod 4) - 1 = 2 from rfl, hu0, hu2, hu3]; norm_num
  refine ⟨heig, ?_⟩
  simp_rw [heig]
  have huniv : (Finset.univ : Finset (ZMod 4)) = insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hu0, hu1, hu2, hu3]
  norm_num

end Witnesses

end Dynamics
