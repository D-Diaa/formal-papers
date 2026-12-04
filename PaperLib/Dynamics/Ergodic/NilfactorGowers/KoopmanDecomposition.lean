/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NilfactorGowers.IntervalGowersNorm
public import PaperLib.Dynamics.NilfactorGowers.Pronilsystem

/-!
# Interval Gowers Modulus Independence and Koopman–von Neumann Nilsequence Decomposition

This module establishes, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Modulus independence of the interval-localized Gowers $U^k[N]$ norms**: for $k \ge 1$ and
   $N \ge 1$, the zero-padded cyclic interval Gowers norm
   `PaperLib.Dynamics.Ergodic.intervalGowersNormMod k N N' f` computed in `ZMod N'` is independent
   of the ambient cyclic modulus $N' > 2^k N$, and agrees identically with the canonical dyadic
   interval norm `AddCommGroup.intervalGowersNorm k N f` at $N' = 2^{k+1} N$.
2. **Clamped iterative nilsequence fold and step-$1$ Koopman–von Neumann decomposition**: the
   unit-disk radially clamped linear fold `PaperLib.Dynamics.Ergodic.clampedNilFold` is
   $1$-bounded and coordinatewise Lipschitz with respect to the $\ell^1$ product distance, and an
   $\ell^2([1, N])$ energy-increment engine converts the unconditional $U^2[N]$ circle-nilsequence
   inverse theorem into a step-$1$ ($U^2[N]$) Koopman–von Neumann Lipschitz nilsequence
   decomposition `PaperLib.Dynamics.Ergodic.gowers_koopman_decomposition_step_one`.

## Main definitions

* `PaperLib.Dynamics.Ergodic.intervalGowersNormMod`: interval-localized Gowers $U^k[N]$ norm
  computed in `ZMod N'`.
* `PaperLib.Dynamics.Ergodic.clampedNilFold`: iterated unit-disk radially clamped linear
  combination on $\mathbb{C}^J$.

## Main results

* `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_def`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_of_lt`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_zero_left`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_zero_mid`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_zero_right`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_zero`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_nonneg`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_eq_intervalGowersNorm_canonical`:
  definitional unfolding, boundary vanishing, nonnegativity, and canonical dyadic agreement for
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod`.
* `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_eq_of_gt`,
  `PaperLib.Dynamics.Ergodic.intervalGowersNormMod_eq_intervalGowersNorm`:
  modulus independence of `intervalGowersNormMod` for all non-wrapping cyclic moduli
  $N' > 2^k N$.
* `PaperLib.Dynamics.Ergodic.clampedNilFold_def`,
  `PaperLib.Dynamics.Ergodic.clampedNilFold_zero`,
  `PaperLib.Dynamics.Ergodic.clampedNilFold_succ_last`,
  `PaperLib.Dynamics.Ergodic.norm_clampedNilFold_le_one`,
  `PaperLib.Dynamics.Ergodic.dist_clampedNilFold_le`:
  recursive equations, unit-disk boundedness, and coordinatewise Lipschitz stability of
  `PaperLib.Dynamics.Ergodic.clampedNilFold`.
* `PaperLib.Dynamics.Ergodic.gowers_koopman_decomposition_step_one`:
  unconditional step-$1$ ($U^2[N]$) Koopman–von Neumann Lipschitz nilsequence decomposition on the
  circle nilmanifold.

## References

* [T. Tao and V. H. Vu, *Additive Combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Cambridge University Press, Chapter 11, ISBN 0-521-85386-9, Zbl 1127.11002.
* B. Green, T. Tao, and T. Ziegler, *An inverse theorem for the Gowers $U^{s+1}[N]$-norm*,
  Ann. of Math. (2) **176** (2012), no. 2, 1231–1372, Section 1, Theorem 1.3.

## Tags

Gowers uniformity norm, interval Gowers norm, modulus independence, Koopman-von Neumann
decomposition, nilsequence, radial clamping
-/

public section

namespace PaperLib.Dynamics.Ergodic

open Finset
open _root_.AddCommGroup
open scoped BigOperators

/-! ### Section 1: Interval Gowers Modulus Independence -/

section IntervalModulusIndependence

/-- Interval-localized Gowers $U^k[N]$ norm computed in `ZMod N'`, defined as
$\|\widetilde{f}_{N, N'}\|_{U^k(\mathbb{Z}/N'\mathbb{Z})} /
\|\widetilde{1}_{N, N'}\|_{U^k(\mathbb{Z}/N'\mathbb{Z})}$ for $k \ge 1$, $N \ge 1$, and
$N < N'$, and $0$ otherwise. -/
@[expose] noncomputable def intervalGowersNormMod (k N N' : ℕ) (f : ℕ → ℂ) : ℝ :=
  if _h : 1 ≤ k ∧ 1 ≤ N ∧ N < N' then
    have : NeZero N' := ⟨by omega⟩
    gowersNorm k (intervalExt N N' f) / gowersNorm k (intervalExt N N' (fun _ ↦ 1))
  else 0

/-- Definitional unfolding of `PaperLib.Dynamics.Ergodic.intervalGowersNormMod`. -/
theorem intervalGowersNormMod_def (k N N' : ℕ) (f : ℕ → ℂ) :
    intervalGowersNormMod k N N' f =
      if _h : 1 ≤ k ∧ 1 ≤ N ∧ N < N' then
        have : NeZero N' := ⟨by omega⟩
        gowersNorm k (intervalExt N N' f) / gowersNorm k (intervalExt N N' (fun _ ↦ 1))
      else 0 := rfl

/-- Evaluation of `PaperLib.Dynamics.Ergodic.intervalGowersNormMod` in the non-degenerate regime
$1 \le k$, $1 \le N$, and $N < N'$. -/
theorem intervalGowersNormMod_of_lt {k N N' : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hNN' : N < N')
    [NeZero N'] (f : ℕ → ℂ) :
    intervalGowersNormMod k N N' f =
      gowersNorm k (intervalExt N N' f) / gowersNorm k (intervalExt N N' (fun _ ↦ 1)) := by
  rw [intervalGowersNormMod_def, dite_eq_left (And.intro hk (And.intro hN hNN'))]

/-- At degree $k = 0$, `intervalGowersNormMod` vanishes. -/
@[simp, grind =]
theorem intervalGowersNormMod_zero_left (N N' : ℕ) (f : ℕ → ℂ) :
    intervalGowersNormMod 0 N N' f = 0 := by
  simp [intervalGowersNormMod_def]

/-- At interval length $N = 0$, `intervalGowersNormMod` vanishes. -/
@[simp, grind =]
theorem intervalGowersNormMod_zero_mid (k N' : ℕ) (f : ℕ → ℂ) :
    intervalGowersNormMod k 0 N' f = 0 := by
  simp [intervalGowersNormMod_def]

/-- At modulus $N' = 0$, `intervalGowersNormMod` vanishes. -/
@[simp, grind =]
theorem intervalGowersNormMod_zero_right (k N : ℕ) (f : ℕ → ℂ) :
    intervalGowersNormMod k N 0 f = 0 := by
  simp [intervalGowersNormMod_def]

/-- The zero function has vanishing `intervalGowersNormMod`. -/
@[simp, grind =]
theorem intervalGowersNormMod_zero (k N N' : ℕ) :
    intervalGowersNormMod k N N' (0 : ℕ → ℂ) = 0 := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N ∧ N < N'
  · have : NeZero N' := ⟨by omega⟩
    rw [intervalGowersNormMod_of_lt h.1 h.2.1 h.2.2, intervalExt_zero,
      gowersNorm_zero h.1, zero_div]
  · simp [intervalGowersNormMod_def, h]

/-- Nonnegativity $0 \le \|f\|_{U^k[N; N']}$ for all $k, N, N' \in \mathbb{N}$. -/
theorem intervalGowersNormMod_nonneg (k N N' : ℕ) (f : ℕ → ℂ) :
    0 ≤ intervalGowersNormMod k N N' f := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N ∧ N < N'
  · have : NeZero N' := ⟨by omega⟩
    rw [intervalGowersNormMod_of_lt h.1 h.2.1 h.2.2]
    exact div_nonneg (gowersNorm_nonneg h.1 _) (gowersNorm_nonneg h.1 _)
  · simp [intervalGowersNormMod_def, h]

/-- At the canonical dyadic modulus $N' = 2^{k+1} N$, `intervalGowersNormMod` agrees identically
with `AddCommGroup.intervalGowersNorm`. -/
theorem intervalGowersNormMod_eq_intervalGowersNorm_canonical (k N : ℕ) (f : ℕ → ℂ) :
    intervalGowersNormMod k N (2 ^ (k + 1) * N) f = intervalGowersNorm k N f := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N
  · have hlt : N < 2 ^ (k + 1) * N :=
      lt_mul_of_one_lt_left (by omega)
        (one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.succ_ne_zero k))
    have : NeZero (2 ^ (k + 1) * N) := ⟨by omega⟩
    rw [intervalGowersNormMod_of_lt h.1 h.2 hlt, intervalGowersNorm_of_pos h.1 h.2]
  · have hnot : ¬ (1 ≤ k ∧ 1 ≤ N ∧ N < 2 ^ (k + 1) * N) := fun hc ↦ h ⟨hc.1, hc.2.1⟩
    simp [intervalGowersNormMod_def, intervalGowersNorm_def, h, hnot]

private def intervalCubicBox (k N : ℕ) : Finset (ℤ × (Fin k → ℤ)) :=
  Finset.Icc (1 : ℤ) N ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Ioo (-(N : ℤ)) N

private lemma mem_intervalCubicBox {k N : ℕ} {q : ℤ × (Fin k → ℤ)} :
    q ∈ intervalCubicBox k N ↔
      (1 ≤ q.1 ∧ q.1 ≤ N) ∧ ∀ j : Fin k, -(N : ℤ) < q.2 j ∧ q.2 j < N := by
  simp [intervalCubicBox]

private def intervalExtInt (N : ℕ) (f : ℕ → ℂ) (m : ℤ) : ℂ :=
  if 1 ≤ m ∧ m ≤ N then f m.toNat else 0

private noncomputable def intervalCubicSum (k N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ q ∈ intervalCubicBox k N,
    ∏ ω : (Fin k → Bool),
      parityConj (cubeWeight ω) (intervalExtInt N f (q.1 + cubeShift ω q.2))

private lemma int_eq_of_zmod_eq_of_abs_sub_lt {N' : ℕ} {a b : ℤ}
    (hmod : (a : ZMod N') = (b : ZMod N')) (hlt : |a - b| < (N' : ℤ)) : a = b := by
  have hdvd : (N' : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N').mp hmod
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdvd_abs : (N' : ℤ) ∣ |a - b| := by
    rcases le_or_gt (a - b) 0 with hle | hgt
    · rw [abs_of_nonpos hle, neg_sub]; exact hdvd
    · rw [abs_of_pos hgt]; exact dvd_sub_comm.mp hdvd
  exact not_le_of_gt hlt (Int.le_of_dvd hpos hdvd_abs)

private lemma intervalExt_intCast_eq {k N N' : ℕ} [NeZero N'] (hk : 1 ≤ k)
    (hN' : (k + 1) * N ≤ N') (f : ℕ → ℂ) {q : ℤ × (Fin k → ℤ)}
    (hq : q ∈ intervalCubicBox k N) (ω : Fin k → Bool) :
    intervalExt N N' f ((q.1 + cubeShift ω q.2 : ℤ) : ZMod N') =
      intervalExtInt N f (q.1 + cubeShift ω q.2) := by
  rw [mem_intervalCubicBox] at hq
  set m : ℤ := q.1 + cubeShift ω q.2
  -- Step 1: Bound the integer cube vertex `m` strictly inside `[1 - k(N - 1), N' - 1]`.
  have hterm : ∀ j : Fin k,
      -((N : ℤ) - 1) ≤ (if ω j then q.2 j else 0) ∧
        (if ω j then q.2 j else 0) ≤ (N : ℤ) - 1 := fun j ↦ by
    have hj := hq.2 j
    split_ifs <;> omega
  have hsum_lb : -(k : ℤ) * ((N : ℤ) - 1) ≤ cubeShift ω q.2 := by
    rw [cubeShift_def]
    calc -(k : ℤ) * ((N : ℤ) - 1)
        = ∑ _ : Fin k, -((N : ℤ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin k, (if ω j then q.2 j else 0) :=
          Finset.sum_le_sum fun j _ ↦ (hterm j).1
  have hsum_ub : cubeShift ω q.2 ≤ (k : ℤ) * ((N : ℤ) - 1) := by
    rw [cubeShift_def]
    calc ∑ j : Fin k, (if ω j then q.2 j else 0)
        ≤ ∑ _ : Fin k, ((N : ℤ) - 1) := Finset.sum_le_sum fun j _ ↦ (hterm j).2
      _ = (k : ℤ) * ((N : ℤ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN'_int : ((k : ℤ) + 1) * (N : ℤ) ≤ (N' : ℤ) := by exact_mod_cast hN'
  have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hm_lb : 1 - (k : ℤ) * ((N : ℤ) - 1) ≤ m := by linarith [hq.1.1]
  have hm_ub : m < (N' : ℤ) := by
    have h1 : m ≤ ((k : ℤ) + 1) * (N : ℤ) - (k : ℤ) := by linarith [hq.1.2]
    linarith
  -- Step 2: Compare `ZMod N'` representative values for `0 ≤ m` and `m < 0`.
  rw [intervalExt_apply_of_neZero, intervalExtInt]
  by_cases hm0 : 0 ≤ m
  · have hcast : ((m : ZMod N')).val = m.toNat := by
      have hm_cast : (m : ZMod N') = (m.toNat : ZMod N') := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      have hlt : m.toNat < N' := by omega
      rw [hm_cast, ZMod.val_natCast_of_lt hlt]
    rw [hcast]
    by_cases hm1 : 1 ≤ m
    · have h1nat : 1 ≤ m.toNat := by omega
      by_cases hmN : m ≤ (N : ℤ)
      · have hleN : m.toNat ≤ N := by omega
        simp [hm1, hmN, h1nat, hleN]
      · have hgtN : ¬ m.toNat ≤ N := by omega
        simp [hm1, hmN, h1nat, hgtN]
    · have h0nat : ¬ 1 ≤ m.toNat := by omega
      simp [hm1, h0nat]
  · have hmneg : m < 0 := lt_of_not_ge hm0
    have hcast_neg : ((m : ZMod N')).val = (m + (N' : ℤ)).toNat := by
      let u : ℕ := (m + (N' : ℤ)).toNat
      have hu : (u : ℤ) = m + (N' : ℤ) := Int.toNat_of_nonneg (by nlinarith)
      have hmod : (m : ZMod N') = (u : ZMod N') := by
        rw [← Int.cast_natCast, hu]
        simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
      rw [hmod, ZMod.val_natCast_of_lt (by omega)]
    have hshift_lb : (N : ℤ) + 1 ≤ m + (N' : ℤ) := by nlinarith
    have hgtN : ¬ (m + (N' : ℤ)).toNat ≤ N := by omega
    have hm1 : ¬ 1 ≤ m := by omega
    simp [hm1, hcast_neg, hgtN]

private lemma gowersBoxDiag_intervalExt {k N N' : ℕ} [NeZero N'] (hk : 1 ≤ k)
    (hN' : (k + 1) * N ≤ N') (f : ℕ → ℂ) :
    gowersBoxDiag k (intervalExt N N' f) =
      ((N' : ℂ) ^ (k + 1))⁻¹ * intervalCubicSum k N f := by
  let g : ZMod N' → ℂ := intervalExt N N' f
  let φ : ℤ × (Fin k → ℤ) → ZMod N' × (Fin k → ZMod N') :=
    fun q ↦ ((q.1 : ZMod N'), fun j ↦ (q.2 j : ZMod N'))
  let term : ZMod N' × (Fin k → ZMod N') → ℂ := fun p ↦
    ∏ ω : (Fin k → Bool), parityConj (cubeWeight ω) (g (p.1 + cubeShift ω p.2))
  -- Step 1: Express `gowersBoxDiag k g` as `(N')^{-(k+1)}` times the full cube sum.
  have hdiag : gowersBoxDiag k g = ((N' : ℂ) ^ (k + 1))⁻¹ * ∑ p, term p := by
    rw [gowersBoxDiag_def, gowersBoxInner_def, Fintype.expect_eq_sum_div_card]
    simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, ZMod.card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [Fintype.sum_prod_type, div_eq_inv_mul, Nat.cast_pow, pow_succ', mul_comm (N' : ℂ)]
  rw [hdiag]
  refine congrArg (((N' : ℂ) ^ (k + 1))⁻¹ * ·) ?_
  -- Step 2: Restrict the cube sum to the image of `intervalCubicBox k N` under `φ`.
  have hsub : ∑ p : ZMod N' × (Fin k → ZMod N'), term p =
      ∑ p ∈ (intervalCubicBox k N).image φ, term p := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
    by_contra hne0
    have hne : ∀ ω : (Fin k → Bool),
        parityConj (cubeWeight ω) (g (p.1 + cubeShift ω p.2)) ≠ 0 :=
      fun ω ↦ Finset.prod_ne_zero_iff.mp hne0 ω (Finset.mem_univ ω)
    have h0 : g p.1 ≠ 0 := by
      have hω0 := hne (fun _ ↦ false)
      simpa only [cubeShift_const_false, cubeWeight_const_false, parityConj_zero,
        add_zero] using hω0
    have hp1 : 1 ≤ p.1.val ∧ p.1.val ≤ N := by
      by_contra hge
      exact h0 (by simp [g, hge])
    have hpj : ∀ j : Fin k, 1 ≤ (p.1 + p.2 j).val ∧ (p.1 + p.2 j).val ≤ N := fun j ↦ by
      let ωj : Fin k → Bool := fun i ↦ decide (i = j)
      have hωj := hne ωj
      have hsumj : p.1 + cubeShift ωj p.2 = p.1 + p.2 j := by
        rw [cubeShift_def]
        simp only [ωj, decide_eq_true_eq, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      rw [hsumj] at hωj
      have hgj : g (p.1 + p.2 j) ≠ 0 := fun hzero ↦ by simp [hzero] at hωj
      by_contra hge
      exact hgj (by simp [g, hge])
    let q : ℤ × (Fin k → ℤ) :=
      ((p.1.val : ℤ), fun j ↦ ((p.1 + p.2 j).val : ℤ) - (p.1.val : ℤ))
    have hq_mem : q ∈ intervalCubicBox k N := by
      simp only [q, mem_intervalCubicBox]
      refine ⟨⟨by exact_mod_cast hp1.1, by exact_mod_cast hp1.2⟩, fun j ↦ ?_⟩
      have hj := hpj j; omega
    have hφq : φ q = p := by
      ext
      · simp [φ, q]
      · simp [φ, q]
    exact hp (Finset.mem_image.mpr ⟨q, hq_mem, hφq⟩)
  -- Step 3: Apply injectivity of `φ` on `intervalCubicBox k N` and replace `g` by `intervalExtInt`.
  rw [hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q hq ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
    have hcast_sum : (q.1 : ZMod N') + cubeShift ω (fun j ↦ (q.2 j : ZMod N')) =
        ((q.1 + cubeShift ω q.2 : ℤ) : ZMod N') := by
      rw [cubeShift_def, cubeShift_def]; push_cast
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      split_ifs <;> simp
    change parityConj (cubeWeight ω)
        (g ((q.1 : ZMod N') + cubeShift ω (fun j ↦ (q.2 j : ZMod N')))) = _
    rw [hcast_sum]
    exact congrArg (parityConj (cubeWeight ω)) (intervalExt_intCast_eq hk hN' f hq ω)
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, mem_intervalCubicBox] at hq₁ hq₂
    have heq1 : (q₁.1 : ZMod N') = (q₂.1 : ZMod N') := congrArg Prod.fst heq
    have heq2 : ∀ j : Fin k, (q₁.2 j : ZMod N') = (q₂.2 j : ZMod N') := fun j ↦
      congrFun (congrArg Prod.snd heq) j
    have h2N : 2 * N ≤ N' := le_trans (Nat.mul_le_mul_right N (by omega : 2 ≤ k + 1)) hN'
    have h2N_int : (2 : ℤ) * (N : ℤ) ≤ (N' : ℤ) := by exact_mod_cast h2N
    ext
    · refine int_eq_of_zmod_eq_of_abs_sub_lt heq1 ?_
      rw [abs_lt]; omega
    · rename_i j
      refine int_eq_of_zmod_eq_of_abs_sub_lt (heq2 j) ?_
      have hj1 := hq₁.2 j
      have hj2 := hq₂.2 j
      rw [abs_lt]; omega

private lemma intervalCubicSum_one_re_pos {k N : ℕ} (hN : 1 ≤ N) :
    0 < (intervalCubicSum k N fun _ ↦ 1).re := by
  have hterm : ∀ q ∈ intervalCubicBox k N,
      0 ≤ (∏ ω : (Fin k → Bool),
        parityConj (cubeWeight ω)
          (intervalExtInt N (fun _ ↦ 1) (q.1 + cubeShift ω q.2))).re := by
    intro q _
    by_cases hall : ∀ ω : (Fin k → Bool),
        1 ≤ q.1 + cubeShift ω q.2 ∧ q.1 + cubeShift ω q.2 ≤ (N : ℤ)
    · have h1 : (∏ ω : (Fin k → Bool),
          parityConj (cubeWeight ω)
            (intervalExtInt N (fun _ ↦ 1) (q.1 + cubeShift ω q.2))) = 1 :=
        Finset.prod_eq_one fun ω _ ↦ by
          simp only [intervalExtInt, hall ω, and_self, ↓reduceIte, parityConj_one_right]
      rw [h1, Complex.one_re]
      exact zero_le_one
    · push Not at hall
      obtain ⟨ω₀, hω₀⟩ := hall
      have h0 : (∏ ω : (Fin k → Bool),
          parityConj (cubeWeight ω)
            (intervalExtInt N (fun _ ↦ 1) (q.1 + cubeShift ω q.2))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ω₀) (by
          have hex : intervalExtInt N (fun _ ↦ 1) (q.1 + cubeShift ω₀ q.2) = 0 := by
            rw [intervalExtInt, ite_eq_right_iff]
            intro hc; exact absurd hc.2 (not_le.mpr (hω₀ hc.1))
          rw [hex, parityConj_zero_right])
      rw [h0, Complex.zero_re]
  let q₀ : ℤ × (Fin k → ℤ) := (1, 0)
  have hq₀ : q₀ ∈ intervalCubicBox k N := by
    simp only [q₀, mem_intervalCubicBox, Pi.zero_apply]
    exact ⟨⟨le_rfl, by exact_mod_cast hN⟩, fun _ ↦ ⟨by omega, by omega⟩⟩
  have hval₀ : (∏ ω : (Fin k → Bool),
      parityConj (cubeWeight ω)
        (intervalExtInt N (fun _ ↦ 1) (q₀.1 + cubeShift ω q₀.2))).re = 1 := by
    have h1N : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hp : (∏ ω : (Fin k → Bool),
        parityConj (cubeWeight ω)
          (intervalExtInt N (fun _ ↦ 1) (q₀.1 + cubeShift ω q₀.2))) = 1 :=
      Finset.prod_eq_one fun ω _ ↦ by
        simp only [q₀, cubeShift_zero_right, add_zero, intervalExtInt, le_rfl, h1N, and_self,
          ↓reduceIte, parityConj_one_right]
    rw [hp, Complex.one_re]
  rw [intervalCubicSum, Complex.re_sum]
  linarith [Finset.single_le_sum hterm hq₀]

private lemma mul_succ_le_of_two_pow_mul_lt {k N N' : ℕ} (hN' : 2 ^ k * N < N') :
    (k + 1) * N ≤ N' :=
  le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right N Nat.lt_two_pow_self) hN')

private lemma two_pow_mul_lt_two_pow_succ_mul {k N : ℕ} (hN : 1 ≤ N) :
    2 ^ k * N < 2 ^ (k + 1) * N := by
  have hpos : 0 < 2 ^ k * N := Nat.mul_pos (by positivity) hN
  calc 2 ^ k * N < 2 ^ k * N + 2 ^ k * N := lt_add_of_pos_right _ hpos
    _ = 2 ^ (k + 1) * N := by ring

private lemma intervalGowersNormMod_eq_ratio {k N N' : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hN' : (k + 1) * N ≤ N') (f : ℕ → ℂ) :
    intervalGowersNormMod k N N' f =
      (intervalCubicSum k N f).re ^ ((1 : ℝ) / (2 ^ k : ℝ)) /
        (intervalCubicSum k N fun _ ↦ 1).re ^ ((1 : ℝ) / (2 ^ k : ℝ)) := by
  have hNN' : N < N' := by
    have h2 : 2 * N ≤ (k + 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hN'pos : 0 < N' := by omega
  have : NeZero N' := ⟨by omega⟩
  rw [intervalGowersNormMod_of_lt hk hN hNN', gowersNorm_def, gowersNorm_def]
  have hre : ∀ g : ℕ → ℂ,
      (gowersBoxDiag k (intervalExt N N' g)).re =
        ((N' : ℝ) ^ (k + 1))⁻¹ * (intervalCubicSum k N g).re := fun g ↦ by
    rw [gowersBoxDiag_intervalExt hk hN' g,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hsum_nn : 0 ≤ (intervalCubicSum k N f).re := by
    have hnn := gowersBoxDiag_re_nonneg hk (intervalExt N N' f)
    rw [hre f] at hnn
    exact nonneg_of_mul_nonneg_right hnn (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hN'pos) _))
  have hone_nn : 0 ≤ (intervalCubicSum k N fun _ ↦ 1).re := (intervalCubicSum_one_re_pos hN).le
  have hinv_nn : (0 : ℝ) ≤ ((N' : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hfactor_ne : (((N' : ℝ) ^ (k + 1))⁻¹) ^ ((1 : ℝ) / (2 ^ k : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [hre f, hre fun _ ↦ 1, Real.mul_rpow hinv_nn hsum_nn, Real.mul_rpow hinv_nn hone_nn,
    mul_div_mul_left _ _ hfactor_ne]

/-- **Modulus independence of the interval Gowers $U^k[N]$ norm**: for $k \ge 1$, $N \ge 1$, and
any non-wrapping cyclic moduli $N'_1, N'_2 > 2^k N$, embedding $[1, N]$ into
$\mathbb{Z}/N'_1\mathbb{Z}$ and $\mathbb{Z}/N'_2\mathbb{Z}$ yields identical normalized Gowers
norms. -/
theorem intervalGowersNormMod_eq_of_gt {k N N'₁ N'₂ : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (h₁ : 2 ^ k * N < N'₁) (h₂ : 2 ^ k * N < N'₂) (f : ℕ → ℂ) :
    intervalGowersNormMod k N N'₁ f = intervalGowersNormMod k N N'₂ f := by
  rw [intervalGowersNormMod_eq_ratio hk hN (mul_succ_le_of_two_pow_mul_lt h₁) f,
    intervalGowersNormMod_eq_ratio hk hN (mul_succ_le_of_two_pow_mul_lt h₂) f]

/-- Every non-wrapping cyclic modulus $N' > 2^k N$ ($k, N \ge 1$) produces the same normalized
interval Gowers norm as the canonical dyadic choice $N' = 2^{k+1} N$. -/
theorem intervalGowersNormMod_eq_intervalGowersNorm {k N N' : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hN' : 2 ^ k * N < N') (f : ℕ → ℂ) :
    intervalGowersNormMod k N N' f = intervalGowersNorm k N f := by
  rw [intervalGowersNormMod_eq_of_gt hk hN hN' (two_pow_mul_lt_two_pow_succ_mul hN) f,
    intervalGowersNormMod_eq_intervalGowersNorm_canonical]

end IntervalModulusIndependence

/-! ### Section 2: Clamped Nilsequence Fold and Koopman–von Neumann Decomposition -/

section KoopmanDecomposition

/-- Iterated unit-disk radially clamped linear combination: starting from $z_0 = 0$, each step
sets $z_{j+1} = \rho_1(z_j + \alpha_j \psi_j)$, where $\rho_1 = \mathrm{Complex.radialClamp}\ 1$
is the $1$-Lipschitz radial retraction onto the closed unit disk. -/
@[expose] noncomputable def clampedNilFold {J : ℕ} (α : Fin J → ℂ) (ψ : Fin J → ℂ) : ℂ :=
  Fin.foldl J (fun acc j ↦ Complex.radialClamp 1 (acc + α j * ψ j)) 0

/-- Definitional unfolding of `PaperLib.Dynamics.Ergodic.clampedNilFold`. -/
theorem clampedNilFold_def {J : ℕ} (α : Fin J → ℂ) (ψ : Fin J → ℂ) :
    clampedNilFold α ψ =
      Fin.foldl J (fun acc j ↦ Complex.radialClamp 1 (acc + α j * ψ j)) 0 := rfl

/-- At $J = 0$, `PaperLib.Dynamics.Ergodic.clampedNilFold` equals $0$. -/
@[simp, grind =]
theorem clampedNilFold_zero (α : Fin 0 → ℂ) (ψ : Fin 0 → ℂ) :
    clampedNilFold α ψ = 0 := rfl

/-- Recursive step of `PaperLib.Dynamics.Ergodic.clampedNilFold` peeling off the final
coordinate. -/
theorem clampedNilFold_succ_last {J : ℕ} (α : Fin (J + 1) → ℂ) (ψ : Fin (J + 1) → ℂ) :
    clampedNilFold α ψ =
      Complex.radialClamp 1
        (clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ j.castSucc) +
          α (Fin.last J) * ψ (Fin.last J)) := by
  simpa only [clampedNilFold_def] using
    Fin.foldl_succ_last (fun acc (j : Fin (J + 1)) ↦ Complex.radialClamp 1 (acc + α j * ψ j)) 0

/-- `PaperLib.Dynamics.Ergodic.clampedNilFold` always takes values in the closed unit disk. -/
theorem norm_clampedNilFold_le_one {J : ℕ} (α : Fin J → ℂ) (ψ : Fin J → ℂ) :
    ‖clampedNilFold α ψ‖ ≤ 1 := by
  induction J with
  | zero => simp
  | succ J _ =>
    rw [clampedNilFold_succ_last]
    exact Complex.norm_radialClamp_le zero_le_one _

/-- Coordinatewise Lipschitz stability of `PaperLib.Dynamics.Ergodic.clampedNilFold`: if
$\|\alpha_j\| \le B$ for every coordinate $j$, then `clampedNilFold α` is $B$-Lipschitz with respect
to the $\ell^1$ product distance on $\mathbb{C}^J$. -/
theorem dist_clampedNilFold_le {J : ℕ} {B : ℝ} {α : Fin J → ℂ}
    (hα : ∀ j, ‖α j‖ ≤ B) (ψ₁ ψ₂ : Fin J → ℂ) :
    dist (clampedNilFold α ψ₁) (clampedNilFold α ψ₂) ≤ B * ∑ j : Fin J, dist (ψ₁ j) (ψ₂ j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [clampedNilFold_succ_last, clampedNilFold_succ_last, Fin.sum_univ_castSucc, mul_add]
    have hstep := Complex.norm_radialClamp_sub_le zero_le_one
      (clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ₁ j.castSucc) +
        α (Fin.last J) * ψ₁ (Fin.last J))
      (clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ₂ j.castSucc) +
        α (Fin.last J) * ψ₂ (Fin.last J))
    rw [dist_eq_norm]
    refine hstep.trans ?_
    have hsplit :
        (clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ₁ j.castSucc) +
            α (Fin.last J) * ψ₁ (Fin.last J)) -
          (clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ₂ j.castSucc) +
            α (Fin.last J) * ψ₂ (Fin.last J)) =
          (clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ₁ j.castSucc) -
            clampedNilFold (fun j : Fin J ↦ α j.castSucc) (fun j : Fin J ↦ ψ₂ j.castSucc)) +
            α (Fin.last J) * (ψ₁ (Fin.last J) - ψ₂ (Fin.last J)) := by ring
    rw [hsplit]
    have hih := ih (fun j ↦ hα j.castSucc) (fun j ↦ ψ₁ j.castSucc) (fun j ↦ ψ₂ j.castSucc)
    rw [dist_eq_norm] at hih
    have hlast : ‖α (Fin.last J) * (ψ₁ (Fin.last J) - ψ₂ (Fin.last J))‖ ≤
        B * dist (ψ₁ (Fin.last J)) (ψ₂ (Fin.last J)) := by
      rw [norm_mul, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hα (Fin.last J)) dist_nonneg
    exact (norm_add_le _ _).trans (add_le_add hih hlast)

private lemma clamped_step_l2_drop {N : ℕ} (hN : 1 ≤ N) {f z ψ : ℕ → ℂ} {α : ℂ}
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1)
    (hψ : ∀ n ∈ Finset.Icc 1 N, ‖ψ n‖ ≤ 1)
    (hα : α = (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f n - z n) * starRingEnd ℂ (ψ n)) :
    ∑ n ∈ Finset.Icc 1 N, ‖f n - Complex.radialClamp 1 (z n + α * ψ n)‖ ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 N, ‖f n - z n‖ ^ 2) - (N : ℝ) * ‖α‖ ^ 2 := by
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ‖f n - Complex.radialClamp 1 (z n + α * ψ n)‖ ^ 2 ≤
        ‖f n - z n‖ ^ 2 + ‖α‖ ^ 2 -
          2 * (starRingEnd ℂ α * ((f n - z n) * starRingEnd ℂ (ψ n))).re := fun n hn ↦ by
    have hclamp : ‖f n - Complex.radialClamp 1 (z n + α * ψ n)‖ ≤
        ‖(f n - z n) - α * ψ n‖ := by
      calc ‖f n - Complex.radialClamp 1 (z n + α * ψ n)‖
          = ‖Complex.radialClamp 1 (f n) - Complex.radialClamp 1 (z n + α * ψ n)‖ := by
            rw [Complex.radialClamp_of_norm_le (hf n hn)]
        _ ≤ ‖f n - (z n + α * ψ n)‖ := Complex.norm_radialClamp_sub_le zero_le_one _ _
        _ = ‖(f n - z n) - α * ψ n‖ := by ring_nf
    have hsq : ‖f n - Complex.radialClamp 1 (z n + α * ψ n)‖ ^ 2 ≤
        ‖(f n - z n) - α * ψ n‖ ^ 2 := by
      nlinarith [hclamp, norm_nonneg (f n - Complex.radialClamp 1 (z n + α * ψ n))]
    have hexp : ‖(f n - z n) - α * ψ n‖ ^ 2 =
        ‖f n - z n‖ ^ 2 + ‖α‖ ^ 2 * ‖ψ n‖ ^ 2 -
          2 * (starRingEnd ℂ α * ((f n - z n) * starRingEnd ℂ (ψ n))).re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hψsq : ‖α‖ ^ 2 * ‖ψ n‖ ^ 2 ≤ ‖α‖ ^ 2 := by
      have h1 : ‖ψ n‖ ^ 2 ≤ 1 := by nlinarith [hψ n hn, norm_nonneg (ψ n)]
      nlinarith [sq_nonneg ‖α‖]
    linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show N + 1 - 1 = N by omega, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : ∑ n ∈ Finset.Icc 1 N, (f n - z n) * starRingEnd ℂ (ψ n) = (N : ℂ) * α := by
    rw [hα, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
  have hre : ∑ n ∈ Finset.Icc 1 N,
      (starRingEnd ℂ α * ((f n - z n) * starRingEnd ℂ (ψ n))).re = (N : ℝ) * ‖α‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hS, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.natCast_re, Complex.natCast_im]
    ring
  rw [hre] at hsum_le
  linarith

private structure NilFoldAtom {K : ℕ} (G : Fin K → Type)
    [∀ m, Group (G m)] [∀ m, MetricSpace (G m)]
    (Γ : ∀ m, Subgroup (G m)) (F : ∀ m, ℕ → Subgroup (G m)) where
  idx : Fin K
  coeff : ℂ
  polySeq : ℤ → G idx
  obs : G idx ⧸ Γ idx → ℂ
  norm_coeff_le : ‖coeff‖ ≤ 2
  isPolySeq : Group.IsPolySeq (F idx) polySeq
  norm_obs_le : ∀ u, ‖obs u‖ ≤ 1
  lipschitz_obs : ∀ u v, dist (obs u) (obs v) ≤ QuotientGroup.cosetDist (Γ idx) u v

private noncomputable def evalNilFold {K : ℕ} {G : Fin K → Type}
    [∀ m, Group (G m)] [∀ m, MetricSpace (G m)]
    {Γ : ∀ m, Subgroup (G m)} {F : ∀ m, ℕ → Subgroup (G m)}
    {j : ℕ} (w : Fin j → NilFoldAtom G Γ F) (n : ℕ) : ℂ :=
  clampedNilFold (fun i ↦ (w i).coeff)
    (fun i ↦ (w i).obs (QuotientGroup.mk (s := Γ (w i).idx) ((w i).polySeq (n : ℤ))))

private lemma evalNilFold_snoc {K : ℕ} {G : Fin K → Type}
    [∀ m, Group (G m)] [∀ m, MetricSpace (G m)]
    {Γ : ∀ m, Subgroup (G m)} {F : ∀ m, ℕ → Subgroup (G m)}
    {j : ℕ} (w : Fin j → NilFoldAtom G Γ F) (w₀ : NilFoldAtom G Γ F) (n : ℕ) :
    evalNilFold (Fin.lastCases w₀ w) n =
      Complex.radialClamp 1
        (evalNilFold w n +
          w₀.coeff * w₀.obs (QuotientGroup.mk (s := Γ w₀.idx) (w₀.polySeq (n : ℤ)))) := by
  let w' : Fin (j + 1) → NilFoldAtom G Γ F := Fin.lastCases w₀ w
  dsimp only [evalNilFold]
  rw [clampedNilFold_succ_last]
  have hpre :
      clampedNilFold (fun i : Fin j ↦ (w' i.castSucc).coeff)
        (fun i : Fin j ↦ (w' i.castSucc).obs
          (QuotientGroup.mk (s := Γ (w' i.castSucc).idx) ((w' i.castSucc).polySeq (n : ℤ)))) =
        clampedNilFold (fun i ↦ (w i).coeff)
          (fun i ↦ (w i).obs (QuotientGroup.mk (s := Γ (w i).idx) ((w i).polySeq (n : ℤ)))) := by
    refine congrArg₂ clampedNilFold ?_ ?_
    · funext i
      exact congrArg (fun t : NilFoldAtom G Γ F ↦ t.coeff) (Fin.lastCases_castSucc i)
    · funext i
      exact congrArg
        (fun t : NilFoldAtom G Γ F ↦ t.obs (QuotientGroup.mk (s := Γ t.idx) (t.polySeq (n : ℤ))))
        (Fin.lastCases_castSucc i)
  have hlast_eq : w' (Fin.last j) = w₀ := Fin.lastCases_last
  have hlast : (w' (Fin.last j)).coeff * (w' (Fin.last j)).obs
      (QuotientGroup.mk (s := Γ (w' (Fin.last j)).idx) ((w' (Fin.last j)).polySeq (n : ℤ))) =
      w₀.coeff * w₀.obs (QuotientGroup.mk (s := Γ w₀.idx) (w₀.polySeq (n : ℤ))) :=
    congrArg (fun t : NilFoldAtom G Γ F ↦
      t.coeff * t.obs (QuotientGroup.mk (s := Γ t.idx) (t.polySeq (n : ℤ))))
      hlast_eq
  rw [hpre, hlast]

private lemma gowers_koopman_energy_induction {s K : ℕ} {c δ : ℝ} (hc0 : 0 < c)
    {G : Fin K → Type} [∀ m, Group (G m)] [∀ m, MetricSpace (G m)]
    {Γ : ∀ m, Subgroup (G m)} {F : ∀ m, ℕ → Subgroup (G m)}
    (hstep_inv : ∀ (N : ℕ), 1 ≤ N → ∀ (g : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 N, ‖g n‖ ≤ 1) →
      δ / 2 ≤ intervalGowersNorm (s + 1) N g →
      ∃ (m : Fin K) (seq : ℤ → G m) (Φ : G m ⧸ Γ m → ℂ),
        Group.IsPolySeq (F m) seq ∧ (∀ x, ‖Φ x‖ ≤ 1) ∧
        (∀ x y, dist (Φ x) (Φ y) ≤ QuotientGroup.cosetDist (Γ m) x y) ∧
        c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          g n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ m) (seq n)))‖)
    {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℂ} (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) :
    ∀ (rem j : ℕ), j + rem = Nat.floor ((4 * c ^ 2)⁻¹) + 1 →
      ∀ w : Fin j → NilFoldAtom G Γ F,
        (∑ n ∈ Finset.Icc 1 N, ‖f n - evalNilFold w n‖ ^ 2) + 4 * (j : ℝ) * (N : ℝ) * c ^ 2 ≤ N →
        ∃ (J : ℕ) (w' : Fin J → NilFoldAtom G Γ F),
          J ≤ Nat.floor ((4 * c ^ 2)⁻¹) ∧
            intervalGowersNorm (s + 1) N (fun n ↦ f n - evalNilFold w' n) ≤ δ := by
  intro rem
  induction rem with
  | zero =>
    intro j hj w henergy
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖f n - evalNilFold w n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (j : ℝ) * (4 * c ^ 2) * (N : ℝ) ≤ 1 * (N : ℝ) := by linarith
    have h2 : (j : ℝ) * (4 * c ^ 2) ≤ 1 :=
      le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr (by omega))
    have hj_le : j ≤ Nat.floor ((4 * c ^ 2)⁻¹) := Nat.le_floor
      (by rw [← one_div, le_div_iff₀ (by positivity)]; exact h2)
    omega
  | succ rem ih =>
    intro j hj w henergy
    -- Step 1: Terminate immediately if the residual already has `U^{s+1}[N]` norm `≤ δ`.
    by_cases hterm : intervalGowersNorm (s + 1) N (fun n ↦ f n - evalNilFold w n) ≤ δ
    · exact ⟨j, w, by omega, hterm⟩
    · push Not at hterm
      -- Step 2: Rescale the residual by `1 / 2` and apply the inverse theorem at `δ / 2`.
      have hfold_le : ∀ n, ‖evalNilFold w n‖ ≤ 1 := fun n ↦ norm_clampedNilFold_le_one _ _
      have hu_le : ∀ n ∈ Finset.Icc 1 N, ‖f n - evalNilFold w n‖ ≤ 2 := fun n hn ↦
        (norm_sub_le _ _).trans (by linarith [hf n hn, hfold_le n])
      let h : ℕ → ℂ := ((1 / 2 : ℝ) : ℂ) • (fun n ↦ f n - evalNilFold w n)
      have hnorm_half : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 :=
        Complex.norm_of_nonneg (by positivity)
      have hh_le : ∀ n ∈ Finset.Icc 1 N, ‖h n‖ ≤ 1 := fun n hn ↦ by
        simp only [h, Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_half]
        linarith [hu_le n hn]
      have hh_gow : δ / 2 ≤ intervalGowersNorm (s + 1) N h := by
        rw [show h = ((1 / 2 : ℝ) : ℂ) • (fun n ↦ f n - evalNilFold w n) from rfl,
          intervalGowersNorm_smul, hnorm_half]
        linarith
      obtain ⟨m₀, g₀, Φ₀, hg₀, hΦ₀1, hΦ₀lip, hcorr_half⟩ := hstep_inv N hN h hh_le hh_gow
      -- Step 3: Form the correlation scalar `α₀`, bound `2 * c ≤ ‖α₀‖ ≤ 2`, and drop `ℓ²` energy.
      let ψ₀ : ℕ → ℂ := fun n ↦ Φ₀ (QuotientGroup.mk (s := Γ m₀) (g₀ (n : ℤ)))
      let α₀ : ℂ :=
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f n - evalNilFold w n) * starRingEnd ℂ (ψ₀ n)
      have hα₀_ge : 2 * c ≤ ‖α₀‖ := by
        have heq : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, h n * starRingEnd ℂ (ψ₀ n) =
            ((1 / 2 : ℝ) : ℂ) * α₀ := by
          simp only [h, α₀, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
        rw [heq, norm_mul, hnorm_half] at hcorr_half
        linarith
      have hα₀_le : ‖α₀‖ ≤ 2 := by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        rw [show α₀ = (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (f n - evalNilFold w n) * starRingEnd ℂ (ψ₀ n) from rfl,
          norm_mul, norm_inv, Complex.norm_natCast]
        refine (inv_mul_le_iff₀ hNpos).mpr ((norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun n hn ↦ ?_).trans_eq
            (by simp [Nat.card_Icc])))
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hu_le n hn) (hΦ₀1 _) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one 2)
      let w₀ : NilFoldAtom G Γ F := ⟨m₀, α₀, g₀, Φ₀, hα₀_le, hg₀, hΦ₀1, hΦ₀lip⟩
      have hdrop : ∑ n ∈ Finset.Icc 1 N, ‖f n - evalNilFold (Fin.lastCases w₀ w) n‖ ^ 2 ≤
          (∑ n ∈ Finset.Icc 1 N, ‖f n - evalNilFold w n‖ ^ 2) - (N : ℝ) * ‖α₀‖ ^ 2 := by
        simp_rw [evalNilFold_snoc]
        exact clamped_step_l2_drop hN hf (fun n _ ↦ hΦ₀1 _) rfl
      have hsq_drop : 4 * (N : ℝ) * c ^ 2 ≤ (N : ℝ) * ‖α₀‖ ^ 2 := by
        have hαsq : 4 * c ^ 2 ≤ ‖α₀‖ ^ 2 := by nlinarith [hα₀_ge, hc0]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      exact ih (j + 1) (by omega) (Fin.lastCases w₀ w) (by push_cast; linarith)

private theorem gowers_koopman_decomposition_of_inverse {s : ℕ} {δ : ℝ}
    (hinv : ∃ (K : ℕ) (c : ℝ) (G : Fin K → Type)
      (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
      (Γ : ∀ m, Subgroup (G m)) (_ : ∀ m, (Γ m).IsNilmanifoldLattice s)
      (F : ∀ m, ℕ → Subgroup (G m)),
      0 < c ∧
      (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
      (∀ m, Group.IsFiltration (F m) ∧ Group.HasFiltrationDegree (F m) s) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        δ / 2 ≤ intervalGowersNorm (s + 1) N f →
        ∃ (m : Fin K) (g : ℤ → G m) (Φ : G m ⧸ Γ m → ℂ),
          Group.IsPolySeq (F m) g ∧ (∀ x, ‖Φ x‖ ≤ 1) ∧
          (∀ x y, dist (Φ x) (Φ y) ≤ QuotientGroup.cosetDist (Γ m) x y) ∧
          c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
            f n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ m) (g n)))‖) :
    ∃ (K : ℕ) (c : ℝ) (G : Fin K → Type)
      (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
      (Γ : ∀ m, Subgroup (G m)) (_ : ∀ m, (Γ m).IsNilmanifoldLattice s)
      (F : ∀ m, ℕ → Subgroup (G m)),
      0 < c ∧ c ≤ 1 ∧
      (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
      (∀ m, Group.IsFiltration (F m) ∧ Group.HasFiltrationDegree (F m) s) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        ∃ (J : ℕ) (idx : Fin J → Fin K) (α : Fin J → ℂ)
          (g : ∀ j : Fin J, ℤ → G (idx j))
          (Φ : ∀ j : Fin J, G (idx j) ⧸ Γ (idx j) → ℂ)
          (fStr fUnf : ℕ → ℂ),
          J ≤ Nat.floor ((4 * c ^ 2)⁻¹) ∧
          (∀ j, ‖α j‖ ≤ 2) ∧
          (∀ j, Group.IsPolySeq (F (idx j)) (g j)) ∧
          (∀ j x, ‖Φ j x‖ ≤ 1) ∧
          (∀ j x y, dist (Φ j x) (Φ j y) ≤ QuotientGroup.cosetDist (Γ (idx j)) x y) ∧
          (∀ n, fStr n = clampedNilFold α
            (fun j ↦ Φ j (QuotientGroup.mk (s := Γ (idx j)) (g j n)))) ∧
          (∀ x y : ∀ j : Fin J, G (idx j) ⧸ Γ (idx j),
            dist (clampedNilFold α (fun j ↦ Φ j (x j)))
              (clampedNilFold α (fun j ↦ Φ j (y j))) ≤
              2 * ∑ j : Fin J, QuotientGroup.cosetDist (Γ (idx j)) (x j) (y j)) ∧
          (∀ n, f n = fStr n + fUnf n) ∧
          (∀ n, ‖fStr n‖ ≤ 1) ∧
          (∀ n ∈ Finset.Icc 1 N, ‖fUnf n‖ ≤ 2) ∧
          intervalGowersNorm (s + 1) N fUnf ≤ δ := by
  obtain ⟨K, c₀, G, hG, hM, hTG, hCS, Γ, hLat, F, hc₀, hdist, hF, hgtz⟩ := hinv
  set c : ℝ := min c₀ 1
  have hc0 : 0 < c := lt_min hc₀ zero_lt_one
  have hc1 : c ≤ 1 := min_le_right c₀ 1
  have hcle : c ≤ c₀ := min_le_left c₀ 1
  refine ⟨K, c, G, hG, hM, hTG, hCS, Γ, hLat, F, hc0, hc1, hdist, hF, fun N hN f hf ↦ ?_⟩
  have hstep_inv : ∀ (M : ℕ), 1 ≤ M → ∀ (g : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 M, ‖g n‖ ≤ 1) →
      δ / 2 ≤ intervalGowersNorm (s + 1) M g →
      ∃ (m : Fin K) (seq : ℤ → G m) (Φ : G m ⧸ Γ m → ℂ),
        Group.IsPolySeq (F m) seq ∧ (∀ x, ‖Φ x‖ ≤ 1) ∧
        (∀ x y, dist (Φ x) (Φ y) ≤ QuotientGroup.cosetDist (Γ m) x y) ∧
        c ≤ ‖((M : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 M,
          g n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ m) (seq n)))‖ := by
    intro M hMpos g hg hnorm
    obtain ⟨m, seq, Φ, hseq, hΦ1, hΦlip, hc0_le⟩ := hgtz M hMpos g hg hnorm
    exact ⟨m, seq, Φ, hseq, hΦ1, hΦlip, hcle.trans hc0_le⟩
  have hinit : (∑ n ∈ Finset.Icc 1 N, ‖f n - evalNilFold (G := G) (Γ := Γ) (F := F)
      Fin.elim0 n‖ ^ 2) + 4 * ((0 : ℕ) : ℝ) * (N : ℝ) * c ^ 2 ≤ N := by
    have hzero : ∀ n, evalNilFold (G := G) (Γ := Γ) (F := F) Fin.elim0 n = 0 :=
      fun _ ↦ clampedNilFold_zero _ _
    simp_rw [hzero, sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun n hn ↦ by
      nlinarith [hf n hn, norm_nonneg (f n)]).trans_eq (by simp [Nat.card_Icc])
  obtain ⟨J, w, hJ, hgow⟩ := gowers_koopman_energy_induction hc0 hstep_inv hN hf
    (Nat.floor ((4 * c ^ 2)⁻¹) + 1) 0 (by omega) Fin.elim0 hinit
  have hfold_w : ∀ n, ‖evalNilFold w n‖ ≤ 1 := fun n ↦ norm_clampedNilFold_le_one _ _
  refine ⟨J, fun j ↦ (w j).idx, fun j ↦ (w j).coeff, fun j ↦ (w j).polySeq,
    fun j ↦ (w j).obs, evalNilFold w, fun n ↦ f n - evalNilFold w n, hJ,
    fun j ↦ (w j).norm_coeff_le, fun j ↦ (w j).isPolySeq, fun j ↦ (w j).norm_obs_le,
    fun j ↦ (w j).lipschitz_obs, fun _ ↦ rfl, fun x y ↦ ?_, fun n ↦ (add_sub_cancel _ _).symm,
    hfold_w, fun n hn ↦ (norm_sub_le _ _).trans (by linarith [hf n hn, hfold_w n]), hgow⟩
  exact (dist_clampedNilFold_le (fun j ↦ (w j).norm_coeff_le) _ _).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (w j).lipschitz_obs (x j) (y j))
      (by positivity))

/-- **Unconditional (under standard Lean axioms) step-$1$ ($U^2[N]$) Koopman–von Neumann
Lipschitz nilsequence decomposition**: for every $\delta > 0$, every $1$-bounded function
$f : \mathbb{N} \to \mathbb{C}$ on $[1, N]$ decomposes as $f = f_{\mathrm{str}} + f_{\mathrm{unf}}$
where $f_{\mathrm{str}}$ is a $1$-bounded, coordinatewise $2$-Lipschitz $1$-step nilsequence
obtained by `clampedNilFold` over at most $\lfloor (4 c^2)^{-1} \rfloor$ circle characters,
$\|f_{\mathrm{unf}}\|_{\ell^\infty} \le 2$, and $\|f_{\mathrm{unf}}\|_{U^2[N]} \le \delta$. -/
theorem gowers_koopman_decomposition_step_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (c : ℝ) (G : Fin K → Type)
      (_ : ∀ m, Group (G m)) (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m)) (_ : ∀ m, ConnectedSpace (G m))
      (Γ : ∀ m, Subgroup (G m)) (_ : ∀ m, (Γ m).IsNilmanifoldLattice 1)
      (F : ∀ m, ℕ → Subgroup (G m)),
      0 < c ∧ c ≤ 1 ∧
      (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
      (∀ m, Group.IsFiltration (F m) ∧ Group.HasFiltrationDegree (F m) 1) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        ∃ (J : ℕ) (idx : Fin J → Fin K) (α : Fin J → ℂ)
          (g : ∀ j : Fin J, ℤ → G (idx j))
          (Φ : ∀ j : Fin J, G (idx j) ⧸ Γ (idx j) → ℂ)
          (fStr fUnf : ℕ → ℂ),
          J ≤ Nat.floor ((4 * c ^ 2)⁻¹) ∧
          (∀ j, ‖α j‖ ≤ 2) ∧
          (∀ j, Group.IsPolySeq (F (idx j)) (g j)) ∧
          (∀ j x, ‖Φ j x‖ ≤ 1) ∧
          (∀ j x y, dist (Φ j x) (Φ j y) ≤ QuotientGroup.cosetDist (Γ (idx j)) x y) ∧
          (∀ n, fStr n = clampedNilFold α
            (fun j ↦ Φ j (QuotientGroup.mk (s := Γ (idx j)) (g j n)))) ∧
          (∀ x y : ∀ j : Fin J, G (idx j) ⧸ Γ (idx j),
            dist (clampedNilFold α (fun j ↦ Φ j (x j)))
              (clampedNilFold α (fun j ↦ Φ j (y j))) ≤
              2 * ∑ j : Fin J, QuotientGroup.cosetDist (Γ (idx j)) (x j) (y j)) ∧
          (∀ n, f n = fStr n + fUnf n) ∧
          (∀ n, ‖fStr n‖ ≤ 1) ∧
          (∀ n ∈ Finset.Icc 1 N, ‖fUnf n‖ ≤ 2) ∧
          intervalGowersNorm (1 + 1) N fUnf ≤ δ :=
  gowers_koopman_decomposition_of_inverse (u2_interval_nilsequence_inverse (half_pos hδ))

-- Sanity check: modulus independence on `[1, 4]` at prime non-wrapping modulus `17 > 2^2 * 4`.
example (f : ℕ → ℂ) :
    intervalGowersNormMod 2 4 17 f = intervalGowersNorm 2 4 f ∧
      intervalGowersNormMod 2 4 17 (fun _ ↦ 1) = 1 := by
  refine ⟨intervalGowersNormMod_eq_intervalGowersNorm (by decide) (by decide) (by decide) f, ?_⟩
  rw [intervalGowersNormMod_eq_intervalGowersNorm (by decide) (by decide) (by decide),
    intervalGowersNorm_one (by decide) (by decide)]

-- Sanity check: unit-disk boundedness and step-1 decomposition on a non-constant `[1, 4]` signal.
example :
    ∃ (fStr fUnf : ℕ → ℂ),
      (∀ n, (if Even n then (1 : ℂ) else -1) = fStr n + fUnf n) ∧
      (∀ n, ‖fStr n‖ ≤ 1) ∧
      (∀ n ∈ Finset.Icc 1 4, ‖fUnf n‖ ≤ 2) ∧
      intervalGowersNorm (1 + 1) 4 fUnf ≤ (1 / 2 : ℝ) := by
  obtain ⟨K, c, G, hG, hM, hTG, hCS, Γ, hLat, F, _, _, _, _, hdecomp⟩ :=
    gowers_koopman_decomposition_step_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hb : ∀ n ∈ Finset.Icc 1 4, ‖if Even n then (1 : ℂ) else -1‖ ≤ 1 := fun n _ ↦ by
    split_ifs <;> simp
  obtain ⟨_, _, _, _, _, fStr, fUnf, _, _, _, _, _, _, _, hsum, hstr, hunf, hgow⟩ :=
    hdecomp 4 (by decide) (fun n ↦ if Even n then (1 : ℂ) else -1) hb
  exact ⟨fStr, fUnf, hsum, hstr, hunf, hgow⟩

end KoopmanDecomposition

end PaperLib.Dynamics.Ergodic
