/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Backward Continued-Fraction Continuants and the Rényi Map

Algebraic, order-theoretic, and analytic foundations of backward (negative/minus) continued
fractions and the Rényi map over `ℝ`:

1. **Rényi map, digits, and inverse branches**: the orientation-preserving Möbius branches
   `renyiBranch b t = 1 - 1 / (t + b - 1)`, their parabolic specialization `renyiBranch 2` with
   iterate closed form `(renyiBranch 2)^[n] t = t / (n * t + 1)`, strict monotonicity on `[0, ∞)`,
   `C^n` smoothness, and exact derivative `1 / (t + b - 1) ^ 2`; the Rényi digit
   `renyiDigit x = ⌊1 / (1 - x)⌋ + 1` and Rényi map `renyiMap x = Int.fract (1 / (1 - x))`,
   mutual left/right inversion on `[0, 1)`, cylinder membership, and finite-step rational
   termination `exists_iterate_renyiMap_eq_zero_of_rat` by denominator descent `q - p < q`.
2. **Integer BCF continuants (`bcfDenSeq`, `bcfDenPrev`, `bcfNumSeq`, `bcfNumPrev`)**: `1`-indexed
   continuants `s_n(b)` and `r_n(b₀, b)` in `ℤ` with `0`-safe predecessors `s_{-1} = 0` and
   `r_{-1} = 1`, uniform one-step recurrences, linear head shifting, top-down shift decompositions,
   unconditional determinant law `r_{n-1} s_n - r_n s_{n-1} = 1`, universal Bézout coprimality,
   and exact difference growth `(s_k - s_{k-1}) - (s_{k-1} - s_{k-2}) = (b_k - 2) s_{k-1}`
   yielding `1 ≤ s_n - s_{n-1}`, `s_n ≥ n + 1`, strict monotonicity, and product upper bounds.

## Main definitions

- `PaperLib.GenContFract.renyiBranch`, `PaperLib.GenContFract.renyiDigit`,
  `PaperLib.GenContFract.renyiMap`: inverse Möbius branches, canonical Rényi digits, and the Rényi
  map on `ℝ`.
- `PaperLib.GenContFract.bcfDenSeq`, `PaperLib.GenContFract.bcfDenPrev`,
  `PaperLib.GenContFract.bcfNumSeq`, `PaperLib.GenContFract.bcfNumPrev`: `1`-indexed integer
  backward continued-fraction continuant sequences and their `0`-safe predecessors.

## Main results

- **Rényi branches, digits, and map**: `PaperLib.GenContFract.renyiBranch_two`,
  `PaperLib.GenContFract.iterate_renyiBranch_two`,
  `PaperLib.GenContFract.iterate_renyiBranch_two_one`,
  `PaperLib.GenContFract.renyiBranch_mem_Ico`, `PaperLib.GenContFract.strictMonoOn_renyiBranch`,
  `PaperLib.GenContFract.hasDerivAt_renyiBranch`, `PaperLib.GenContFract.deriv_renyiBranch`,
  `PaperLib.GenContFract.contDiffAt_renyiBranch`, `PaperLib.GenContFract.contDiff_renyiBranch`,
  `PaperLib.GenContFract.two_le_renyiDigit`, `PaperLib.GenContFract.renyiDigit_eq_iff`,
  `PaperLib.GenContFract.renyiDigit_renyiBranch`, `PaperLib.GenContFract.renyiMap_mem_Ico`,
  `PaperLib.GenContFract.renyiMap_renyiBranch`,
  `PaperLib.GenContFract.renyiBranch_renyiDigit_renyiMap`,
  `PaperLib.GenContFract.exists_iterate_renyiMap_eq_zero_of_rat`.
- **BCF continuants in `ℤ`**: `PaperLib.GenContFract.bcfDenSeq_succ_eq_mul_sub_prev`,
  `PaperLib.GenContFract.bcfNumSeq_succ_eq_mul_sub_prev`,
  `PaperLib.GenContFract.bcfNumSeq_eq_mul_add`, `PaperLib.GenContFract.bcfDenSeq_succ_eq_shift`,
  `PaperLib.GenContFract.bcfDenSeq_sub_bcfNumSeq_one_succ`,
  `PaperLib.GenContFract.bcfNumPrev_mul_bcfDenSeq_sub`,
  `PaperLib.GenContFract.isCoprime_bcfNumSeq_bcfDenSeq`,
  `PaperLib.GenContFract.coprime_natAbs_bcfNumSeq_bcfDenSeq`,
  `PaperLib.GenContFract.bcfDenSeq_sub_prev_eq_of_pos`,
  `PaperLib.GenContFract.one_le_bcfDenSeq_sub_prev`, `PaperLib.GenContFract.add_one_le_bcfDenSeq`,
  `PaperLib.GenContFract.bcfDenSeq_pos`, `PaperLib.GenContFract.bcfDenPrev_lt_bcfDenSeq`,
  `PaperLib.GenContFract.bcfDenSeq_strictMono`, `PaperLib.GenContFract.bcfDenSeq_mono`,
  `PaperLib.GenContFract.bcfDenSeq_sub_prev_mono`, `PaperLib.GenContFract.bcfDenSeq_le_prod`.

## References

- A. Rényi, *Representations for real numbers and their ergodic properties*,
  Acta Math. Acad. Sci. Hungar. 8 (1957), 477–493. DOI: `10.1007/bf02020331`.
- R. L. Adler and L. Flatto, *The backward continued fraction map and geodesic flow*,
  Ergodic Theory Dynam. Systems 4 (1984), 487–492. DOI: `10.1017/s0143385700002583`.
- K. Gröchenig and A. Haas, *Backward continued fractions, Hecke groups and invariant measures for
  transformations of the interval*, Ergodic Theory Dynam. Systems 16 (1996), 1241–1274.
  DOI: `10.1017/s0143385700010014`.
- K. Dajani and C. Kraaikamp, *The mother of all continued fractions*,
  Colloq. Math. 84/85 (2000), 109–123. DOI: `10.4064/cm-84/85-1-109-123`.
- K. Dajani and C. Kraaikamp, *Ergodic Theory of Numbers*, Carus Math. Monogr. 29, MAA/AMS, 2002.
  DOI: `10.5948/upo9781614440277`.
-/

public section

open Function Set

namespace PaperLib.GenContFract

/-! ### The Rényi Map, Digits, and Inverse Möbius Branches -/

section RenyiMap

/-- Inverse Möbius branch `ψ_b(t) = 1 - 1 / (t + b - 1)` of the Rényi map at digit `b`, extended by
`1 - 1 / 0 = 1` at the pole `t + b - 1 = 0`. -/
noncomputable def renyiBranch (b t : ℝ) : ℝ := 1 - 1 / (t + b - 1)

theorem renyiBranch_def (b t : ℝ) : renyiBranch b t = 1 - 1 / (t + b - 1) := by rfl

@[simp, grind =] theorem renyiBranch_zero_right (b : ℝ) :
    renyiBranch b 0 = 1 - 1 / (b - 1) := by simp [renyiBranch_def]

@[simp, grind =] theorem renyiBranch_one_right (b : ℝ) :
    renyiBranch b 1 = 1 - 1 / b := by
  rw [renyiBranch_def]; congr 2; ring

/-- Parabolic branch formula `ψ_2(t) = 1 - 1 / (t + 1)`. -/
@[simp, grind =] theorem renyiBranch_two (t : ℝ) :
    renyiBranch 2 t = 1 - 1 / (t + 1) := by
  rw [renyiBranch_def]; congr 2; ring

/-- Away from `t = -1`, the parabolic branch equals `t / (t + 1)`. -/
theorem renyiBranch_two_eq_div {t : ℝ} (ht : t + 1 ≠ 0) :
    renyiBranch 2 t = t / (t + 1) := by
  rw [renyiBranch_two]; field_simp [ht]; ring

@[grind =] theorem renyiBranch_two_zero : renyiBranch 2 0 = 0 := by norm_num

/-- Exact closed form for iterates of the parabolic branch `ψ_2` on `[0, ∞)`. -/
theorem iterate_renyiBranch_two {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (renyiBranch 2)^[n] t = t / ((n : ℝ) * t + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hd : (0 : ℝ) < (k : ℝ) * t + 1 := by positivity
    have hd1 : t / ((k : ℝ) * t + 1) + 1 ≠ 0 := by positivity
    rw [renyiBranch_two_eq_div hd1]; push_cast
    field_simp [hd.ne', show (k : ℝ) * t + 1 + t ≠ 0 by linarith,
      show ((k : ℝ) + 1) * t + 1 ≠ 0 by positivity]
    ring

@[simp, grind =] theorem iterate_renyiBranch_two_zero (n : ℕ) :
    (renyiBranch 2)^[n] 0 = 0 := by
  rw [iterate_renyiBranch_two le_rfl]; simp

/-- Iterating the parabolic branch at `1` yields `(ψ_2)^[n](1) = 1 / (n + 1)`. -/
theorem iterate_renyiBranch_two_one (n : ℕ) :
    (renyiBranch 2)^[n] 1 = 1 / ((n : ℝ) + 1) := by
  rw [iterate_renyiBranch_two zero_le_one]; simp

/-- For `2 ≤ b` and `0 ≤ t`, `0 ≤ renyiBranch b t`. -/
theorem renyiBranch_nonneg_of_nonneg {b t : ℝ} (hb : 2 ≤ b) (ht : 0 ≤ t) :
    0 ≤ renyiBranch b t := by
  rw [renyiBranch_def, sub_nonneg]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- For `2 ≤ b` and `0 ≤ t`, `renyiBranch b t < 1`. -/
theorem renyiBranch_lt_one_of_nonneg {b t : ℝ} (hb : 2 ≤ b) (ht : 0 ≤ t) :
    renyiBranch b t < 1 := by
  rw [renyiBranch_def, sub_lt_self_iff]
  have : 0 < t + b - 1 := by linarith
  positivity

/-- Tight cylinder enclosure: for `2 ≤ b` and `t ∈ [0, 1)`,
`renyiBranch b t ∈ [1 - 1 / (b - 1), 1 - 1 / b)`. -/
theorem renyiBranch_mem_Ico_tight {b t : ℝ} (hb : 2 ≤ b) (ht : t ∈ Ico (0 : ℝ) 1) :
    renyiBranch b t ∈ Ico (1 - 1 / (b - 1)) (1 - 1 / b) := by
  have hb1 : 0 < b - 1 := by linarith
  have htb : 0 < t + b - 1 := by linarith [ht.1]
  rw [renyiBranch_def, mem_Ico]
  exact ⟨sub_le_sub_left (one_div_le_one_div_of_le hb1 (by linarith [ht.1])) 1,
    sub_lt_sub_left (one_div_lt_one_div_of_lt htb (by linarith [ht.2])) 1⟩

/-- For `2 ≤ b` and `t ∈ [0, 1)`, `renyiBranch b t ∈ [0, 1)`. -/
theorem renyiBranch_mem_Ico {b t : ℝ} (hb : 2 ≤ b) (ht : t ∈ Ico (0 : ℝ) 1) :
    renyiBranch b t ∈ Ico (0 : ℝ) 1 := by
  have h := renyiBranch_mem_Ico_tight hb ht
  have hb0 : 0 < b := by linarith
  have hlo : 0 ≤ 1 - 1 / (b - 1) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  have hhi : 1 - 1 / b < 1 := sub_lt_self 1 (one_div_pos.mpr hb0)
  exact ⟨hlo.trans h.1, h.2.trans hhi⟩

/-- For `2 ≤ b` and `t ∈ [0, 1]`, `renyiBranch b t ∈ [0, 1]`. -/
theorem renyiBranch_mem_Icc {b t : ℝ} (hb : 2 ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    renyiBranch b t ∈ Icc (0 : ℝ) 1 :=
  ⟨renyiBranch_nonneg_of_nonneg hb ht.1, (renyiBranch_lt_one_of_nonneg hb ht.1).le⟩

/-- For `2 ≤ b`, `renyiBranch b` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_renyiBranch {b : ℝ} (hb : 2 ≤ b) :
    StrictMonoOn (renyiBranch b) (Ici (0 : ℝ)) := fun s hs t _ hst ↦ by
  have hs0 : 0 < s + b - 1 := by
    have : 0 ≤ s := hs
    linarith
  rw [renyiBranch_def, renyiBranch_def]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt hs0 (by linarith)) 1

/-- Exact scalar derivative `ψ_b'(t) = 1 / (t + b - 1) ^ 2` away from `t + b - 1 = 0`. -/
theorem hasDerivAt_renyiBranch {b t : ℝ} (h : t + b - 1 ≠ 0) :
    HasDerivAt (renyiBranch b) (1 / (t + b - 1) ^ 2) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ u + b - 1) 1 t := by
    convert (hasDerivAt_id t).add_const (b - 1) using 1
    ext u; dsimp only [id]; ring
  have hdiv := (hasDerivAt_const t (1 : ℝ)).div hlin h
  convert hdiv.const_sub (1 : ℝ) using 1
  · ext u; rw [renyiBranch_def, Pi.div_apply]
  · ring

/-- Derivative formula `deriv (renyiBranch b) t = 1 / (t + b - 1) ^ 2` when `t + b - 1 ≠ 0`. -/
theorem deriv_renyiBranch {b t : ℝ} (h : t + b - 1 ≠ 0) :
    deriv (renyiBranch b) t = 1 / (t + b - 1) ^ 2 :=
  (hasDerivAt_renyiBranch h).deriv

/-- Pointwise `C^n` smoothness of `renyiBranch b` at every `t` with `t + b - 1 ≠ 0`. -/
theorem contDiffAt_renyiBranch {b t : ℝ} (n : WithTop ℕ∞) (h : t + b - 1 ≠ 0) :
    ContDiffAt ℝ n (renyiBranch b) t := by
  rw [funext (renyiBranch_def b)]
  exact contDiffAt_const.sub (contDiffAt_const.div
    ((contDiffAt_id.add contDiffAt_const).sub contDiffAt_const) h)

/-- Smoothness (`ContDiffOn ℝ n`) of `renyiBranch b` on its regular locus `{t | t + b - 1 ≠ 0}`. -/
theorem contDiff_renyiBranch (b : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (renyiBranch b) {t : ℝ | t + b - 1 ≠ 0} :=
  fun _ ht ↦ (contDiffAt_renyiBranch n ht).contDiffWithinAt

/-- For `2 ≤ b`, `renyiBranch b` is `C^n` on `[0, ∞)` for every smoothness order `n`. -/
theorem contDiffOn_renyiBranch_Ici {b : ℝ} (hb : 2 ≤ b) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (renyiBranch b) (Ici (0 : ℝ)) :=
  (contDiff_renyiBranch b n).mono fun t (ht : 0 ≤ t) ↦ (by linarith : 0 < t + b - 1).ne'

/-- Canonical Rényi digit `b_1(x) = ⌊1 / (1 - x)⌋ + 1 ∈ ℤ`, sending `0 ↦ 2` and `1 ↦ 1`. -/
noncomputable def renyiDigit (x : ℝ) : ℤ := ⌊1 / (1 - x)⌋ + 1

theorem renyiDigit_def (x : ℝ) : renyiDigit x = ⌊1 / (1 - x)⌋ + 1 := by rfl

@[simp, grind =] theorem renyiDigit_zero : renyiDigit 0 = 2 := by norm_num [renyiDigit_def]

@[simp, grind =] theorem renyiDigit_one : renyiDigit 1 = 1 := by norm_num [renyiDigit_def]

/-- Every `x ∈ [0, 1)` has Rényi digit `2 ≤ renyiDigit x`. -/
theorem two_le_renyiDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 2 ≤ renyiDigit x := by
  have h1 : (1 : ℝ) ≤ 1 / (1 - x) :=
    (one_le_div (sub_pos.mpr hx.2)).mpr (by linarith [hx.1])
  have hfl : (1 : ℤ) ≤ ⌊1 / (1 - x)⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  rw [renyiDigit_def]; omega

/-- Cylinder characterization of `renyiDigit x = k` for `x ∈ [0, 1)` and arbitrary `k : ℤ`. -/
theorem renyiDigit_eq_iff {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ℤ) :
    renyiDigit x = k ↔ 2 ≤ k ∧ x ∈ Ico (1 - 1 / ((k : ℝ) - 1)) (1 - 1 / (k : ℝ)) := by
  have hsub : 0 < 1 - x := sub_pos.mpr hx.2
  constructor
  · intro heq
    have hk2 : 2 ≤ k := heq ▸ two_le_renyiDigit hx
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hfl : ⌊1 / (1 - x)⌋ = k - 1 := by rw [renyiDigit_def] at heq; omega
    rw [Int.floor_eq_iff] at hfl
    push_cast at hfl
    rw [sub_add_cancel] at hfl
    have hprod1 : ((k : ℝ) - 1) * (1 - x) ≤ 1 := (le_div_iff₀ hsub).mp hfl.1
    have hprod2 : 1 < (k : ℝ) * (1 - x) := (div_lt_iff₀ hsub).mp hfl.2
    have hle : 1 - x ≤ 1 / ((k : ℝ) - 1) := (le_div_iff₀ hk1).mpr (by linarith)
    have hlt : 1 / (k : ℝ) < 1 - x := (div_lt_iff₀ hk0).mpr (by linarith)
    exact ⟨hk2, by linarith, by linarith⟩
  · rintro ⟨hk2, hx1, hx2⟩
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hle1 : 1 - x ≤ 1 / ((k : ℝ) - 1) := by linarith
    have hlt2 : 1 / (k : ℝ) < 1 - x := by linarith
    have hprod1 : (1 - x) * ((k : ℝ) - 1) ≤ 1 := (le_div_iff₀ hk1).mp hle1
    have hprod2 : 1 < (1 - x) * (k : ℝ) := (div_lt_iff₀ hk0).mp hlt2
    have hfl : ⌊1 / (1 - x)⌋ = k - 1 := by
      rw [Int.floor_eq_iff]; push_cast; rw [sub_add_cancel]
      exact ⟨(le_div_iff₀ hsub).mpr (by linarith), (div_lt_iff₀ hsub).mpr (by linarith)⟩
    rw [renyiDigit_def, hfl, sub_add_cancel]

/-- Cylinder characterization of `renyiDigit x = k` for `x ∈ [0, 1)` when `2 ≤ k`. -/
theorem renyiDigit_eq_iff_of_two_le {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {k : ℤ} (hk : 2 ≤ k) :
    renyiDigit x = k ↔ x ∈ Ico (1 - 1 / ((k : ℝ) - 1)) (1 - 1 / (k : ℝ)) := by
  rw [renyiDigit_eq_iff hx k, and_iff_right hk]

private lemma one_div_one_sub_renyiBranch {b t : ℝ} (h : t + b - 1 ≠ 0) :
    1 / (1 - renyiBranch b t) = t + b - 1 := by
  rw [renyiBranch_def]; field_simp [h]; ring

/-- Left-inverse law for digits: `renyiDigit (renyiBranch b t) = b` for `2 ≤ b` and `t ∈ [0, 1)`. -/
theorem renyiDigit_renyiBranch {b : ℤ} (hb : 2 ≤ b) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    renyiDigit (renyiBranch (b : ℝ) t) = b := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : 0 < t + (b : ℝ) - 1 := by linarith [ht.1]
  rw [renyiDigit_def, one_div_one_sub_renyiBranch hpos.ne',
    show t + (b : ℝ) - 1 = t + ((b - 1 : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ht, zero_add, sub_add_cancel]

/-- The Rényi continued-fraction map `T(x) = Int.fract (1 / (1 - x))`, with neutral fixed point
`T(0) = 0` and pole value `T(1) = 0`. -/
noncomputable def renyiMap (x : ℝ) : ℝ := Int.fract (1 / (1 - x))

theorem renyiMap_def (x : ℝ) : renyiMap x = Int.fract (1 / (1 - x)) := by rfl

@[simp, grind =] theorem renyiMap_zero : renyiMap 0 = 0 := by norm_num [renyiMap_def]

@[simp, grind =] theorem renyiMap_one : renyiMap 1 = 0 := by norm_num [renyiMap_def]

theorem renyiMap_nonneg (x : ℝ) : 0 ≤ renyiMap x := Int.fract_nonneg _

theorem renyiMap_lt_one (x : ℝ) : renyiMap x < 1 := Int.fract_lt_one _

/-- `renyiMap x` always lies in `[0, 1)`. -/
theorem renyiMap_mem_Ico (x : ℝ) : renyiMap x ∈ Ico (0 : ℝ) 1 :=
  ⟨renyiMap_nonneg x, renyiMap_lt_one x⟩

/-- Iterates of `renyiMap` preserve `[0, 1)`. -/
theorem iterate_renyiMap_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    renyiMap^[k] x ∈ Ico (0 : ℝ) 1 := by
  cases k with
  | zero => exact hx
  | succ _ => rw [Function.iterate_succ_apply']; exact renyiMap_mem_Ico _

@[simp, grind =] theorem iterate_renyiMap_zero (k : ℕ) : renyiMap^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, renyiMap_zero]

/-- Unconditional Euclidean decomposition `(renyiDigit x - 1) + renyiMap x = 1 / (1 - x)`. -/
theorem renyiDigit_sub_one_add_renyiMap (x : ℝ) :
    ((renyiDigit x : ℝ) - 1) + renyiMap x = 1 / (1 - x) := by
  rw [renyiDigit_def, renyiMap_def]; push_cast
  rw [add_sub_cancel_right, Int.floor_add_fract]

/-- Left-inverse law for `renyiMap`: `renyiMap (renyiBranch b t) = t` for `2 ≤ b`, `t ∈ [0, 1)`. -/
theorem renyiMap_renyiBranch {b : ℤ} (hb : 2 ≤ b) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    renyiMap (renyiBranch (b : ℝ) t) = t := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : 0 < t + (b : ℝ) - 1 := by linarith [ht.1]
  rw [renyiMap_def, one_div_one_sub_renyiBranch hpos.ne',
    show t + (b : ℝ) - 1 = t + ((b - 1 : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast, Int.fract_eq_self.mpr ht]

/-- Right-inverse reconstruction on `[0, 1)`: `renyiBranch (renyiDigit x) (renyiMap x) = x`. -/
theorem renyiBranch_renyiDigit_renyiMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    renyiBranch (renyiDigit x : ℝ) (renyiMap x) = x := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx.2
  have hsum : renyiMap x + (renyiDigit x : ℝ) - 1 = 1 / (1 - x) := by
    linarith [renyiDigit_sub_one_add_renyiMap x]
  have hdiv : 1 - 1 / (1 / (1 - x)) = x := by field_simp [hpos.ne']; ring
  rw [renyiBranch_def, hsum, hdiv]

private lemma exists_iterate_renyiMap_nat_div :
    ∀ (q p : ℕ), p < q → ∃ N : ℕ, renyiMap^[N] ((p : ℝ) / (q : ℝ)) = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro p hpq
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact ⟨0, by simp⟩
    · set d : ℕ := q - p
      have hd_pos : 0 < d := by omega
      have hd_lt : d < q := by omega
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have h1sub : 1 - (p : ℝ) / (q : ℝ) = (d : ℝ) / (q : ℝ) := by
        have hqp : (d : ℝ) + (p : ℝ) = (q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpq.le
        field_simp [hq_pos.ne']; linarith
      have hdiv : 1 / (1 - (p : ℝ) / (q : ℝ)) =
          ((q % d : ℕ) : ℝ) / (d : ℝ) + (((q / d : ℕ) : ℤ) : ℝ) := by
        rw [h1sub, one_div_div, Int.cast_natCast]
        have heuc : (d : ℝ) * ((q / d : ℕ) : ℝ) + ((q % d : ℕ) : ℝ) = (q : ℝ) := by
          exact_mod_cast Nat.div_add_mod q d
        field_simp [hd_real.ne']; linarith
      have hmod_lt : q % d < d := Nat.mod_lt q hd_pos
      have hrem_Ico : ((q % d : ℕ) : ℝ) / (d : ℝ) ∈ Ico (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one hd_real).mpr (Nat.cast_lt.mpr hmod_lt)⟩
      have hstep : renyiMap ((p : ℝ) / (q : ℝ)) = ((q % d : ℕ) : ℝ) / (d : ℝ) := by
        rw [renyiMap_def, hdiv, Int.fract_add_intCast, Int.fract_eq_self.mpr hrem_Ico]
      obtain ⟨N, hN⟩ := ih d hd_lt (q % d) hmod_lt
      exact ⟨N + 1, by rw [Function.iterate_succ_apply, hstep, hN]⟩

/-- Every rational `r ∈ [0, 1)` reaches the fixed point `0` under finitely many Rényi-map steps,
proved by strict denominator descent `q - p < q`. -/
theorem exists_iterate_renyiMap_eq_zero_of_rat {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ N : ℕ, renyiMap^[N] (r : ℝ) = 0 := by
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  set p : ℕ := r.num.natAbs
  have hp_cast : (p : ℤ) = r.num := Int.natAbs_of_nonneg hnum_nonneg
  have hr_eq : (r : ℝ) = (p : ℝ) / (r.den : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast; rw [← hp_cast]; push_cast; rfl
  have hp_lt : p < r.den := by
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr1
    rw [hr_eq, div_lt_one (Nat.cast_pos.mpr r.pos)] at hr_lt
    exact Nat.cast_lt.mp hr_lt
  rw [hr_eq]
  exact exists_iterate_renyiMap_nat_div r.den p hp_lt

end RenyiMap

/-! ### Backward Continued-Fraction Continuants in `ℤ` -/

section Continuants

/-- `1`-indexed backward continued-fraction denominator continuant `s_n(b) ∈ ℤ`, defined by
`s_0 = 1`, `s_1 = b 1`, and `s_{n+2} = b (n + 2) * s_{n+1} - s_n`. -/
def bcfDenSeq (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => (b 1 : ℤ)
  | n + 2 => (b (n + 2) : ℤ) * bcfDenSeq b (n + 1) - bcfDenSeq b n

theorem bcfDenSeq_def (b : ℕ → ℕ) (n : ℕ) :
    bcfDenSeq b n = match n with
      | 0 => 1
      | 1 => (b 1 : ℤ)
      | k + 2 => (b (k + 2) : ℤ) * bcfDenSeq b (k + 1) - bcfDenSeq b k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =] theorem bcfDenSeq_zero (b : ℕ → ℕ) : bcfDenSeq b 0 = 1 := by rfl

@[simp, grind =] theorem bcfDenSeq_one (b : ℕ → ℕ) : bcfDenSeq b 1 = (b 1 : ℤ) := by rfl

@[simp, grind =] theorem bcfDenSeq_add_two (b : ℕ → ℕ) (n : ℕ) :
    bcfDenSeq b (n + 2) = (b (n + 2) : ℤ) * bcfDenSeq b (n + 1) - bcfDenSeq b n := by rfl

/-- `bcfDenSeq b n` depends only on `b 1, …, b n`. -/
theorem bcfDenSeq_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    bcfDenSeq a n = bcfDenSeq b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [h 1 le_rfl le_rfl]
    · rw [bcfDenSeq_add_two, bcfDenSeq_add_two, h (k + 2) (by omega) le_rfl,
        ih (k + 1) (by omega) fun j h1 h2 ↦ h j h1 (by omega),
        ih k (by omega) fun j h1 h2 ↦ h j h1 (by omega)]

/-- `0`-safe predecessor denominator `s_{n-1}(b) ∈ ℤ` with `s_{-1} = 0`. -/
def bcfDenPrev (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => bcfDenSeq b k

theorem bcfDenPrev_def (b : ℕ → ℕ) (n : ℕ) :
    bcfDenPrev b n = match n with | 0 => 0 | k + 1 => bcfDenSeq b k := by
  cases n <;> rfl

@[simp, grind =] theorem bcfDenPrev_zero (b : ℕ → ℕ) : bcfDenPrev b 0 = 0 := by rfl

@[grind =] theorem bcfDenPrev_one (b : ℕ → ℕ) : bcfDenPrev b 1 = 1 := bcfDenSeq_zero b

@[simp, grind =] theorem bcfDenPrev_succ (b : ℕ → ℕ) (k : ℕ) :
    bcfDenPrev b (k + 1) = bcfDenSeq b k := by rfl

/-- For `1 ≤ n`, `bcfDenPrev b n = bcfDenSeq b (n - 1)`. -/
theorem bcfDenPrev_eq_sub_one (b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    bcfDenPrev b n = bcfDenSeq b (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

theorem bcfDenPrev_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j < n → a j = b j) :
    bcfDenPrev a n = bcfDenPrev b n := by
  cases n with
  | zero => rfl
  | succ k => exact bcfDenSeq_congr fun j h1 h2 ↦ h j h1 (by omega)

/-- Uniform one-step recurrence `s_{n+1} = b (n + 1) * s_n - s_{n-1}` across all `n : ℕ`. -/
theorem bcfDenSeq_succ_eq_mul_sub_prev (b : ℕ → ℕ) (n : ℕ) :
    bcfDenSeq b (n + 1) = (b (n + 1) : ℤ) * bcfDenSeq b n - bcfDenPrev b n := by
  cases n with
  | zero => simp
  | succ k => exact bcfDenSeq_add_two b k

/-- `1`-indexed backward continued-fraction numerator continuant `r_n(b₀, b) ∈ ℤ`, defined by
`r_0 = b₀`, `r_1 = b 1 * b₀ - 1`, and `r_{n+2} = b (n + 2) * r_{n+1} - r_n`. -/
def bcfNumSeq (b₀ : ℤ) (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => b₀
  | 1 => (b 1 : ℤ) * b₀ - 1
  | n + 2 => (b (n + 2) : ℤ) * bcfNumSeq b₀ b (n + 1) - bcfNumSeq b₀ b n

theorem bcfNumSeq_def (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumSeq b₀ b n = match n with
      | 0 => b₀
      | 1 => (b 1 : ℤ) * b₀ - 1
      | k + 2 => (b (k + 2) : ℤ) * bcfNumSeq b₀ b (k + 1) - bcfNumSeq b₀ b k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =] theorem bcfNumSeq_zero (b₀ : ℤ) (b : ℕ → ℕ) : bcfNumSeq b₀ b 0 = b₀ := by rfl

@[simp, grind =] theorem bcfNumSeq_one (b₀ : ℤ) (b : ℕ → ℕ) :
    bcfNumSeq b₀ b 1 = (b 1 : ℤ) * b₀ - 1 := by rfl

@[simp, grind =] theorem bcfNumSeq_add_two (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumSeq b₀ b (n + 2) =
      (b (n + 2) : ℤ) * bcfNumSeq b₀ b (n + 1) - bcfNumSeq b₀ b n := by rfl

/-- `bcfNumSeq b₀ b n` depends only on `b 1, …, b n`. -/
theorem bcfNumSeq_congr (b₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    bcfNumSeq b₀ a n = bcfNumSeq b₀ b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [h 1 le_rfl le_rfl]
    · rw [bcfNumSeq_add_two, bcfNumSeq_add_two, h (k + 2) (by omega) le_rfl,
        ih (k + 1) (by omega) fun j h1 h2 ↦ h j h1 (by omega),
        ih k (by omega) fun j h1 h2 ↦ h j h1 (by omega)]

/-- `0`-safe predecessor numerator `r_{n-1}(b₀, b) ∈ ℤ` with `r_{-1} = 1`. -/
def bcfNumPrev (b₀ : ℤ) (b : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => bcfNumSeq b₀ b k

theorem bcfNumPrev_def (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumPrev b₀ b n = match n with | 0 => 1 | k + 1 => bcfNumSeq b₀ b k := by
  cases n <;> rfl

@[simp, grind =] theorem bcfNumPrev_zero (b₀ : ℤ) (b : ℕ → ℕ) : bcfNumPrev b₀ b 0 = 1 := by rfl

@[grind =] theorem bcfNumPrev_one (b₀ : ℤ) (b : ℕ → ℕ) : bcfNumPrev b₀ b 1 = b₀ :=
  bcfNumSeq_zero b₀ b

@[simp, grind =] theorem bcfNumPrev_succ (b₀ : ℤ) (b : ℕ → ℕ) (k : ℕ) :
    bcfNumPrev b₀ b (k + 1) = bcfNumSeq b₀ b k := by rfl

/-- For `1 ≤ n`, `bcfNumPrev b₀ b n = bcfNumSeq b₀ b (n - 1)`. -/
theorem bcfNumPrev_eq_sub_one (b₀ : ℤ) (b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    bcfNumPrev b₀ b n = bcfNumSeq b₀ b (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

theorem bcfNumPrev_congr (b₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j < n → a j = b j) :
    bcfNumPrev b₀ a n = bcfNumPrev b₀ b n := by
  cases n with
  | zero => rfl
  | succ k => exact bcfNumSeq_congr b₀ fun j h1 h2 ↦ h j h1 (by omega)

/-- Uniform one-step recurrence `r_{n+1} = b (n + 1) * r_n - r_{n-1}` across all `n : ℕ`. -/
theorem bcfNumSeq_succ_eq_mul_sub_prev (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumSeq b₀ b (n + 1) = (b (n + 1) : ℤ) * bcfNumSeq b₀ b n - bcfNumPrev b₀ b n := by
  cases n with
  | zero => simp
  | succ k => exact bcfNumSeq_add_two b₀ b k

/-- Linear head-shift decomposition `r_n(b₀, b) = (b₀ - 1) * s_n(b) + r_n(1, b)`. -/
theorem bcfNumSeq_eq_mul_add (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumSeq b₀ b n = (b₀ - 1) * bcfDenSeq b n + bcfNumSeq 1 b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · rw [bcfNumSeq_add_two, bcfDenSeq_add_two, bcfNumSeq_add_two,
        ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Linear head-shift decomposition for predecessors `r_{n-1}(b₀, b)`. -/
theorem bcfNumPrev_eq_mul_add (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumPrev b₀ b n = (b₀ - 1) * bcfDenPrev b n + bcfNumPrev 1 b n := by
  cases n with
  | zero => simp
  | succ k => exact bcfNumSeq_eq_mul_add b₀ b k

/-- Top-down shift decomposition `s_{n+1}(b) = (b 1 - 1) * s_n(shift b) + r_n(1, shift b)`. -/
theorem bcfDenSeq_succ_eq_shift (b : ℕ → ℕ) (n : ℕ) :
    bcfDenSeq b (n + 1) =
      ((b 1 : ℤ) - 1) * bcfDenSeq (fun i ↦ b (i + 1)) n +
        bcfNumSeq 1 (fun i ↦ b (i + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · rw [show k + 2 + 1 = (k + 1) + 2 from rfl, bcfDenSeq_add_two b (k + 1),
        bcfDenSeq_add_two (fun i ↦ b (i + 1)) k, bcfNumSeq_add_two 1 (fun i ↦ b (i + 1)) k,
        show k + 1 + 1 = (k + 1) + 1 from rfl, ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Top-down difference identity `s_{n+1}(b) - r_{n+1}(1, b) = s_n(shift b)`. -/
theorem bcfDenSeq_sub_bcfNumSeq_one_succ (b : ℕ → ℕ) (n : ℕ) :
    bcfDenSeq b (n + 1) - bcfNumSeq 1 b (n + 1) = bcfDenSeq (fun i ↦ b (i + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp; ring
    · rw [show k + 2 + 1 = (k + 1) + 2 from rfl, bcfDenSeq_add_two b (k + 1),
        bcfNumSeq_add_two 1 b (k + 1), bcfDenSeq_add_two (fun i ↦ b (i + 1)) k,
        ← ih (k + 1) (by omega), ← ih k (by omega)]
      ring

/-- Closed form `s_n(2, 2, …) = n + 1` for the constant-`2` denominator sequence. -/
@[simp, grind =] theorem bcfDenSeq_const_two (n : ℕ) :
    bcfDenSeq (fun _ ↦ 2) n = (n : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [bcfDenSeq_add_two, ih (k + 1) (by omega), ih k (by omega)]; push_cast; ring

/-- Closed form `r_n(1, (2, 2, …)) = 1` for the constant-`2` unit-headed numerator sequence. -/
@[simp, grind =] theorem bcfNumSeq_one_const_two (n : ℕ) :
    bcfNumSeq 1 (fun _ ↦ 2) n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [bcfNumSeq_add_two, ih (k + 1) (by omega), ih k (by omega)]; ring

/-- **Unconditional BCF determinant identity**: `r_{n-1} * s_n - r_n * s_{n-1} = 1` for all
`n : ℕ`, with no `(-1)^n` sign alternation. -/
theorem bcfNumPrev_mul_bcfDenSeq_sub (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumPrev b₀ b n * bcfDenSeq b n - bcfNumSeq b₀ b n * bcfDenPrev b n = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [bcfNumPrev_succ, bcfDenPrev_succ, bcfDenSeq_succ_eq_mul_sub_prev,
      bcfNumSeq_succ_eq_mul_sub_prev]
    linear_combination ih

/-- Adjacent determinant identity `r_n * s_{n+1} - r_{n+1} * s_n = 1`. -/
theorem bcfNumSeq_mul_bcfDenSeq_succ_sub (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfNumSeq b₀ b n * bcfDenSeq b (n + 1) - bcfNumSeq b₀ b (n + 1) * bcfDenSeq b n = 1 :=
  bcfNumPrev_mul_bcfDenSeq_sub b₀ b (n + 1)

/-- Universal Bézout coprimality of `bcfNumSeq b₀ b n` and `bcfDenSeq b n` in `ℤ`. -/
theorem isCoprime_bcfNumSeq_bcfDenSeq (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    IsCoprime (bcfNumSeq b₀ b n) (bcfDenSeq b n) :=
  ⟨-bcfDenPrev b n, bcfNumPrev b₀ b n, by
    linear_combination bcfNumPrev_mul_bcfDenSeq_sub b₀ b n⟩

/-- Universal coprimality of `(bcfNumSeq b₀ b n).natAbs` and `(bcfDenSeq b n).natAbs` in `ℕ`. -/
theorem coprime_natAbs_bcfNumSeq_bcfDenSeq (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    Nat.Coprime (bcfNumSeq b₀ b n).natAbs (bcfDenSeq b n).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (bcfNumSeq b₀ b n).natAbs (bcfDenSeq b n).natAbs
  have hd1 : (d : ℤ) ∣ bcfNumSeq b₀ b n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ bcfDenSeq b n := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hd_one : (d : ℤ) ∣ 1 := by
    rw [← bcfNumPrev_mul_bcfDenSeq_sub b₀ b n]
    exact dvd_sub (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hd1 _)
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd_one)

/-- Unconditional difference recurrence `(s_{k+1} - s_k) = (s_k - s_{k-1}) + (b_{k+1} - 2) s_k`. -/
theorem bcfDenSeq_sub_prev_succ (b : ℕ → ℕ) (k : ℕ) :
    bcfDenSeq b (k + 1) - bcfDenPrev b (k + 1) =
      (bcfDenSeq b k - bcfDenPrev b k) + ((b (k + 1) : ℤ) - 2) * bcfDenSeq b k := by
  rw [bcfDenSeq_succ_eq_mul_sub_prev, bcfDenPrev_succ]; ring

/-- For `1 ≤ k`, `s_k - s_{k-1}` increases over `s_{k-1} - s_{k-2}` by `(b k - 2) * s_{k-1}`. -/
theorem bcfDenSeq_sub_prev_eq_of_pos (b : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    bcfDenSeq b k - bcfDenPrev b k =
      (bcfDenSeq b (k - 1) - bcfDenPrev b (k - 1)) + ((b k : ℤ) - 2) * bcfDenSeq b (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using bcfDenSeq_sub_prev_succ b m

section DenGrowth

private lemma bcfDenSeq_bounds_aux :
    ∀ {b : ℕ → ℕ} {n : ℕ}, (∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) →
      1 ≤ bcfDenSeq b n - bcfDenPrev b n ∧ (n : ℤ) + 1 ≤ bcfDenSeq b n
  | _, 0, _ => ⟨by simp, by simp⟩
  | b, k + 1, hb => by
    obtain ⟨hdiff, hden⟩ :=
      bcfDenSeq_bounds_aux (b := b) (n := k) fun j h1 h2 ↦ hb j h1 (by omega)
    have hbk : (2 : ℤ) ≤ b (k + 1) := by exact_mod_cast hb (k + 1) (by omega) le_rfl
    have hsk_pos : 0 ≤ bcfDenSeq b k := by omega
    have hmul : 0 ≤ ((b (k + 1) : ℤ) - 2) * bcfDenSeq b k := mul_nonneg (by omega) hsk_pos
    have hdiff' : 1 ≤ bcfDenSeq b (k + 1) - bcfDenPrev b (k + 1) := by
      rw [bcfDenSeq_sub_prev_succ]; omega
    refine ⟨hdiff', ?_⟩
    rw [bcfDenPrev_succ] at hdiff'
    push_cast; omega

/-- Under `2 ≤ b j` for `1 ≤ j ≤ n`, `1 ≤ bcfDenSeq b n - bcfDenPrev b n`. -/
theorem one_le_bcfDenSeq_sub_prev {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    1 ≤ bcfDenSeq b n - bcfDenPrev b n :=
  (bcfDenSeq_bounds_aux hb).1

/-- Linear lower bound `n + 1 ≤ bcfDenSeq b n` when `2 ≤ b j` for `1 ≤ j ≤ n`. -/
theorem add_one_le_bcfDenSeq {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    (n : ℤ) + 1 ≤ bcfDenSeq b n :=
  (bcfDenSeq_bounds_aux hb).2

/-- Lower bound `1 ≤ bcfDenSeq b n` when `2 ≤ b j` for `1 ≤ j ≤ n`. -/
theorem one_le_bcfDenSeq {b : ℕ → ℕ} {n : ℕ} (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    1 ≤ bcfDenSeq b n := by
  have := add_one_le_bcfDenSeq hb; omega

/-- Positivity `0 < bcfDenSeq b n` when `2 ≤ b j` for `1 ≤ j ≤ n`. -/
theorem bcfDenSeq_pos {b : ℕ → ℕ} {n : ℕ} (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    0 < bcfDenSeq b n := by
  have := one_le_bcfDenSeq hb; omega

/-- Nonnegativity `0 ≤ bcfDenPrev b n` when `2 ≤ b j` for `1 ≤ j < n`. -/
theorem bcfDenPrev_nonneg {b : ℕ → ℕ} {n : ℕ} (hb : ∀ j, 1 ≤ j → j < n → 2 ≤ b j) :
    0 ≤ bcfDenPrev b n := by
  cases n with
  | zero => simp
  | succ k => exact (bcfDenSeq_pos fun j h1 h2 ↦ hb j h1 (by omega)).le

/-- Strict predecessor inequality `bcfDenPrev b n < bcfDenSeq b n`. -/
theorem bcfDenPrev_lt_bcfDenSeq {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    bcfDenPrev b n < bcfDenSeq b n := by
  have := one_le_bcfDenSeq_sub_prev hb; omega

theorem bcfDenPrev_le_bcfDenSeq {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    bcfDenPrev b n ≤ bcfDenSeq b n :=
  (bcfDenPrev_lt_bcfDenSeq hb).le

/-- Strict monotonicity of `bcfDenSeq b` across `0 ≤ m < n` when `2 ≤ b j` (`1 ≤ j ≤ n`). -/
theorem bcfDenSeq_strictMono {b : ℕ → ℕ} {m n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) (hmn : m < n) :
    bcfDenSeq b m < bcfDenSeq b n := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hstep : bcfDenSeq b k < bcfDenSeq b (k + 1) := by
      simpa using bcfDenPrev_lt_bcfDenSeq hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · exact (ih (fun j h1 h2 ↦ hb j h1 (by omega)) hlt).trans hstep
    · exact hstep

/-- Monotonicity of `bcfDenSeq b` on `m ≤ n` when `2 ≤ b j` (`1 ≤ j ≤ n`). -/
theorem bcfDenSeq_mono {b : ℕ → ℕ} {m n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) (hmn : m ≤ n) :
    bcfDenSeq b m ≤ bcfDenSeq b n := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (bcfDenSeq_strictMono hb hlt).le

/-- Monotonicity of consecutive denominator gaps `s_m - s_{m-1} ≤ s_n - s_{n-1}` for `m ≤ n`. -/
theorem bcfDenSeq_sub_prev_mono {b : ℕ → ℕ} {m n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) (hmn : m ≤ n) :
    bcfDenSeq b m - bcfDenPrev b m ≤ bcfDenSeq b n - bcfDenPrev b n := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ k ih =>
    rcases hmn.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle := ih (fun j h1 h2 ↦ hb j h1 (by omega)) (Nat.lt_succ_iff.mp hlt)
      have hbk : (2 : ℤ) ≤ b (k + 1) := by exact_mod_cast hb (k + 1) (by omega) le_rfl
      have hsk : 0 ≤ bcfDenSeq b k :=
        (bcfDenSeq_pos fun j h1 h2 ↦ hb j h1 (by omega)).le
      have hmul : 0 ≤ ((b (k + 1) : ℤ) - 2) * bcfDenSeq b k := mul_nonneg (by omega) hsk
      rw [bcfDenSeq_sub_prev_succ]; omega

/-- Product upper bound `bcfDenSeq b n ≤ ∏ i ∈ range n, b (i + 1)` under `2 ≤ b j` (`1 ≤ j ≤ n`). -/
theorem bcfDenSeq_le_prod {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    bcfDenSeq b n ≤ ∏ i ∈ Finset.range n, (b (i + 1) : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, bcfDenSeq_succ_eq_mul_sub_prev]
    have hprev : 0 ≤ bcfDenPrev b k := bcfDenPrev_nonneg fun j h1 h2 ↦ hb j h1 (by omega)
    have hih := ih fun j h1 h2 ↦ hb j h1 (by omega)
    have hbk : (0 : ℤ) ≤ b (k + 1) := by positivity
    have hmul : (b (k + 1) : ℤ) * bcfDenSeq b k ≤
        (b (k + 1) : ℤ) * ∏ i ∈ Finset.range k, (b (i + 1) : ℤ) :=
      mul_le_mul_of_nonneg_left hih hbk
    linarith

end DenGrowth

end Continuants

end PaperLib.GenContFract
