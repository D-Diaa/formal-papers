/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Geometric.RealField
public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction

/-!
# Generalized Geometric Means, Geometric Orlicz Functions, and Geometric Powers

This module defines generalized geometric block means `GeometricCalculus.geomMean`, geometric Orlicz
functions `GeometricCalculus.geomOrlicz`, and geometric powers `GeometricCalculus.geomPow` on
`GeomReal`, proving exponential/logarithmic representation formulas, linearity of `geomMean`,
monotonicity and convexity of `geomOrlicz`, monotonicity of `geomPow`, and positive/negative
benchmark witnesses.

## Main declarations

* `GeometricCalculus.geomMean`, `GeometricCalculus.val_geomMean`,
  `GeometricCalculus.geomMean_eq_ofReal`, `GeometricCalculus.geomMean_ofReal`,
  `GeometricCalculus.geomMean_add`, `GeometricCalculus.geomMean_smul`,
  `GeometricCalculus.geomMean_congr`.
* `GeometricCalculus.geomOrlicz`, `GeometricCalculus.geomPow`,
  `GeometricCalculus.geomOrlicz_ofReal`, `GeometricCalculus.geomPow_ofReal`,
  `GeometricCalculus.geomOrlicz_zero`, `GeometricCalculus.geomOrlicz_nonneg`,
  `GeometricCalculus.geomOrlicz_pos_of_pos`, `GeometricCalculus.geomOrlicz_eq_zero_iff`,
  `GeometricCalculus.geomOrlicz_monotone`, `GeometricCalculus.geomOrlicz_strictMonoOn`,
  `GeometricCalculus.geomOrlicz_convex_comb_le`,
  `GeometricCalculus.geomOrlicz_mul_convex_comb_le`, `GeometricCalculus.geomPow_monotone`.
* `GeometricCalculus.geomMean_cesaro_witness`, `GeometricCalculus.geomOrlicz_power_two_witness`,
  `GeometricCalculus.not_strictMono_geomOrlicz`, `GeometricCalculus.not_monotone_geomPow_neg_one`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace GeometricCalculus

/-! ### Generalized Geometric Means -/

section GeomMean

/-- The `n`-th generalized geometric mean `(lam n)⁻¹ • ∑ k ∈ block n, f k` in `GeomReal`, whose
underlying positive real value is `(∏ k ∈ block n, (f k).val) ^ (lam n)⁻¹`. -/
def geomMean (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f : ℕ → GeomReal) (n : ℕ) : GeomReal :=
  (lam n)⁻¹ • ∑ k ∈ block n, f k

theorem geomMean_def (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f : ℕ → GeomReal) (n : ℕ) :
    geomMean lam block f n = (lam n)⁻¹ • ∑ k ∈ block n, f k := rfl

@[simp]
theorem val_geomMean (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f : ℕ → GeomReal) (n : ℕ) :
    (geomMean lam block f n).val = (∏ k ∈ block n, (f k).val) ^ (lam n)⁻¹ := by
  simp only [geomMean_def, GeomReal.val_smul, GeomReal.val_sum]

/-- Exponential representation of `geomMean` in terms of `toReal`. -/
theorem geomMean_eq_ofReal (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f : ℕ → GeomReal) (n : ℕ) :
    geomMean lam block f n =
      GeomReal.ofReal ((lam n)⁻¹ * ∑ k ∈ block n, (f k).toReal) := by
  apply GeomReal.toReal_injective
  simp only [geomMean_def, GeomReal.toReal_smul, GeomReal.toReal_sum, GeomReal.toReal_ofReal]

@[simp]
theorem geomMean_ofReal (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (a : ℕ → ℝ) (n : ℕ) :
    geomMean lam block (fun k ↦ GeomReal.ofReal (a k)) n =
      GeomReal.ofReal ((lam n)⁻¹ * ∑ k ∈ block n, a k) := by
  simp [geomMean_eq_ofReal]

@[simp] theorem geomMean_zero (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (n : ℕ) :
    geomMean lam block (0 : ℕ → GeomReal) n = 0 := by simp [geomMean_def]

/-- Additivity of `geomMean` in the sequence argument. -/
theorem geomMean_add (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f g : ℕ → GeomReal) (n : ℕ) :
    geomMean lam block (f + g) n = geomMean lam block f n + geomMean lam block g n := by
  simp [geomMean_def, Finset.sum_add_distrib, smul_add]

/-- Negation compatibility of `geomMean`. -/
theorem geomMean_neg (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f : ℕ → GeomReal) (n : ℕ) :
    geomMean lam block (-f) n = -geomMean lam block f n := by
  simp [geomMean_def, Finset.sum_neg_distrib, smul_neg]

/-- Subtraction compatibility of `geomMean`. -/
theorem geomMean_sub (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (f g : ℕ → GeomReal) (n : ℕ) :
    geomMean lam block (f - g) n = geomMean lam block f n - geomMean lam block g n := by
  simp [geomMean_def, Finset.sum_sub_distrib, smul_sub]

/-- Real scalar homogeneity of `geomMean`. -/
theorem geomMean_smul (lam : ℕ → ℝ) (block : ℕ → Finset ℕ) (c : ℝ) (f : ℕ → GeomReal)
    (n : ℕ) : geomMean lam block (c • f) n = c • geomMean lam block f n := by
  rw [geomMean_def, geomMean_def, smul_comm]
  congr 1
  simp [Finset.smul_sum]

/-- Block congruence for `geomMean`. -/
theorem geomMean_congr {lam : ℕ → ℝ} {block : ℕ → Finset ℕ} {f g : ℕ → GeomReal} {n : ℕ}
    (h : ∀ k ∈ block n, f k = g k) : geomMean lam block f n = geomMean lam block g n := by
  simp only [geomMean_def]
  rw [Finset.sum_congr rfl h]

end GeomMean

/-! ### Geometric Orlicz and Power Functions -/

section GeomOrliczAndPow

/-- Geometric Orlicz lift of a finite-valued Orlicz function `M : OrliczFun`, clamping negative
logarithmic coordinates to `0`. -/
def geomOrlicz (M : PaperLib.MusielakOrliczSeq.OrliczFun) (t : GeomReal) : GeomReal :=
  GeomReal.ofReal (M (max 0 (Real.log t.val)))

theorem geomOrlicz_def (M : PaperLib.MusielakOrliczSeq.OrliczFun) (t : GeomReal) :
    geomOrlicz M t = GeomReal.ofReal (M (max 0 (Real.log t.val))) := rfl

/-- Geometric power function `x ↦ ofReal ((max 0 (log x.val)) ^ p)`. -/
def geomPow (x : GeomReal) (p : ℝ) : GeomReal :=
  GeomReal.ofReal ((max 0 (Real.log x.val)) ^ p)

theorem geomPow_def (x : GeomReal) (p : ℝ) :
    geomPow x p = GeomReal.ofReal ((max 0 (Real.log x.val)) ^ p) := rfl

@[simp] theorem geomOrlicz_ofReal (M : PaperLib.MusielakOrliczSeq.OrliczFun) (r : ℝ) :
    geomOrlicz M (GeomReal.ofReal r) = GeomReal.ofReal (M (max 0 r)) := by
  simp [geomOrlicz_def]

/-- Evaluation of `geomOrlicz M` at `GeomReal.ofReal r` for `0 ≤ r`. -/
theorem geomOrlicz_ofReal_of_nonneg (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {r : ℝ} (hr : 0 ≤ r) :
    geomOrlicz M (GeomReal.ofReal r) = GeomReal.ofReal (M r) := by
  rw [geomOrlicz_ofReal, max_eq_right hr]

@[simp] theorem geomPow_ofReal (r p : ℝ) :
    geomPow (GeomReal.ofReal r) p = GeomReal.ofReal ((max 0 r) ^ p) := by simp [geomPow_def]

/-- Evaluation of `geomPow` at `GeomReal.ofReal r` for `0 ≤ r`. -/
theorem geomPow_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℝ) :
    geomPow (GeomReal.ofReal r) p = GeomReal.ofReal (r ^ p) := by
  rw [geomPow_ofReal, max_eq_right hr]

@[simp] theorem geomOrlicz_zero (M : PaperLib.MusielakOrliczSeq.OrliczFun) :
    geomOrlicz M 0 = 0 := by
  rw [geomOrlicz_def, GeomReal.val_zero, Real.log_one, max_self, M.map_zero, map_zero]

/-- Nonnegativity of `geomOrlicz M` in `GeomReal`. -/
theorem geomOrlicz_nonneg (M : PaperLib.MusielakOrliczSeq.OrliczFun) (t : GeomReal) :
    0 ≤ geomOrlicz M t := by
  rw [geomOrlicz_def, ← map_zero GeomReal.ofReal]
  exact GeomReal.ofReal.monotone' (M.nonneg (le_max_left 0 _))

/-- Strict positivity of `geomOrlicz M t` for `0 < t` in `GeomReal`. -/
theorem geomOrlicz_pos_of_pos (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {t : GeomReal} (ht : 0 < t) :
    0 < geomOrlicz M t := by
  have hlog : 0 < Real.log t.val := by
    simpa [GeomReal.toReal_def] using GeomReal.toReal_lt_toReal.2 ht
  rw [geomOrlicz_def, max_eq_right hlog.le, ← GeomReal.toReal_lt_toReal, GeomReal.toReal_zero,
    GeomReal.toReal_ofReal]
  exact M.pos_of_pos hlog

/-- On `{t : GeomReal | 0 ≤ t}`, `geomOrlicz M t = 0` iff `t = 0`. -/
theorem geomOrlicz_eq_zero_iff (M : PaperLib.MusielakOrliczSeq.OrliczFun)
    {t : GeomReal} (ht : 0 ≤ t) :
    geomOrlicz M t = 0 ↔ t = 0 := by
  have ht' : 0 ≤ Real.log t.val := by
    simpa [GeomReal.toReal_def] using GeomReal.toReal_le_toReal.2 ht
  rw [geomOrlicz_def, max_eq_right ht', ← map_zero GeomReal.ofReal,
    GeomReal.ofReal_injective.eq_iff, M.eq_zero_iff ht']
  exact ⟨fun h ↦ GeomReal.toReal_injective (by simpa [GeomReal.toReal_def] using h),
    fun h ↦ by subst h; simp⟩

/-- Monotonicity of `geomOrlicz M` on all of `GeomReal`. -/
theorem geomOrlicz_monotone (M : PaperLib.MusielakOrliczSeq.OrliczFun) :
    Monotone (geomOrlicz M) := by
  intro x y hxy
  rw [geomOrlicz_def, geomOrlicz_def]
  exact GeomReal.ofReal.monotone' (M.monotoneOn (le_max_left 0 _) (le_max_left 0 _)
    (max_le_max le_rfl (Real.log_le_log x.pos (GeomReal.val_le_val.2 hxy))))

/-- Strict monotonicity of `geomOrlicz M` on `[0, ∞)` in `GeomReal`. -/
theorem geomOrlicz_strictMonoOn (M : PaperLib.MusielakOrliczSeq.OrliczFun) :
    StrictMonoOn (geomOrlicz M) (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ Real.log x.val := by
    simpa [GeomReal.toReal_def] using GeomReal.toReal_le_toReal.2 hx
  have hlt : Real.log x.val < Real.log y.val := by
    simpa [GeomReal.toReal_def] using GeomReal.toReal_lt_toReal.2 hxy
  rw [geomOrlicz_def, geomOrlicz_def, max_eq_right hx', max_eq_right (hx'.trans hlt.le),
    ← GeomReal.toReal_lt_toReal, GeomReal.toReal_ofReal, GeomReal.toReal_ofReal]
  exact M.strictMonoOn hx' (hx'.trans hlt.le) hlt

/-- Convex combination inequality for `geomOrlicz M` under real weights `a, b ≥ 0`, `a + b = 1`.
-/
theorem geomOrlicz_convex_comb_le (M : PaperLib.MusielakOrliczSeq.OrliczFun) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : GeomReal) :
    geomOrlicz M (a • x + b • y) ≤ a • geomOrlicz M x + b • geomOrlicz M y := by
  have hlog : Real.log (a • x + b • y).val = a * Real.log x.val + b * Real.log y.val := by
    rw [GeomReal.val_add, GeomReal.val_smul, GeomReal.val_smul,
      Real.log_mul (Real.rpow_pos_of_pos x.pos a).ne' (Real.rpow_pos_of_pos y.pos b).ne',
      Real.log_rpow x.pos, Real.log_rpow y.pos]
  have harg : max 0 (Real.log (a • x + b • y).val) ≤
      a * max 0 (Real.log x.val) + b * max 0 (Real.log y.val) := by
    rw [hlog]
    exact max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hmono := M.monotoneOn (le_max_left 0 _)
    (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) harg
  have hconv := M.convex_comb_le ha hb hab (le_max_left 0 (Real.log x.val))
    (le_max_left 0 (Real.log y.val))
  have hrhs : GeomReal.ofReal (a * M (max 0 (Real.log x.val)) + b * M (max 0 (Real.log y.val))) =
      a • geomOrlicz M x + b • geomOrlicz M y := by
    apply GeomReal.toReal_injective
    simp [geomOrlicz_def]
  rw [geomOrlicz_def, ← hrhs]
  exact GeomReal.ofReal.monotone' (hmono.trans hconv)

/-- Convex combination inequality for `geomOrlicz M` under geometric weights `α, β ≥ 0`,
`α + β = 1`. -/
theorem geomOrlicz_mul_convex_comb_le (M : PaperLib.MusielakOrliczSeq.OrliczFun) {α β : GeomReal}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (x y : GeomReal) :
    geomOrlicz M (α * x + β * y) ≤ α * geomOrlicz M x + β * geomOrlicz M y := by
  have hα' : 0 ≤ α.toReal := by simpa using GeomReal.toReal_le_toReal.2 hα
  have hβ' : 0 ≤ β.toReal := by simpa using GeomReal.toReal_le_toReal.2 hβ
  have hsum : α.toReal + β.toReal = 1 := by simpa using congrArg GeomReal.toReal hαβ
  simpa only [Algebra.smul_def, GeomReal.algebraMap_apply, GeomReal.ofReal_toReal] using
    geomOrlicz_convex_comb_le M hα' hβ' hsum x y

/-- Nonnegativity of `geomPow x p` in `GeomReal`. -/
theorem geomPow_nonneg (x : GeomReal) (p : ℝ) : 0 ≤ geomPow x p := by
  rw [geomPow_def, ← map_zero GeomReal.ofReal]
  exact GeomReal.ofReal.monotone' (Real.rpow_nonneg (le_max_left 0 _) p)

@[simp] theorem geomPow_zero_right (x : GeomReal) : geomPow x 0 = 1 := by simp [geomPow_def]

/-- Vanishing of `geomPow 0 p` for `p ≠ 0`. -/
theorem geomPow_zero_left {p : ℝ} (hp : p ≠ 0) : geomPow 0 p = 0 := by
  simp [geomPow_def, Real.zero_rpow hp]

/-- Monotonicity of `x ↦ geomPow x p` whenever `0 ≤ p`. -/
theorem geomPow_monotone {p : ℝ} (hp : 0 ≤ p) : Monotone (fun x ↦ geomPow x p) := by
  intro x y hxy
  dsimp only
  rw [geomPow_def, geomPow_def]
  exact GeomReal.ofReal.monotone'
    (Real.rpow_le_rpow (le_max_left 0 _)
      (max_le_max le_rfl (Real.log_le_log x.pos (GeomReal.val_le_val.2 hxy))) hp)

end GeomOrliczAndPow

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: evaluating the Cesàro geometric mean of `(1, 3)` over `{0, 1}` yields
`GeomReal.ofReal 2`. -/
theorem geomMean_cesaro_witness :
    geomMean (fun k ↦ (k : ℝ) + 1) (fun k ↦ Finset.range (k + 1))
      (fun k ↦ GeomReal.ofReal (2 * (k : ℝ) + 1)) 1 = GeomReal.ofReal 2 := by
  rw [geomMean_ofReal, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  norm_num

/-- Positive witness: `geomOrlicz (OrliczFun.power 2) (ofReal 2) = ofReal 4`. -/
theorem geomOrlicz_power_two_witness :
    geomOrlicz (PaperLib.MusielakOrliczSeq.OrliczFun.power 2 (by norm_num)) (GeomReal.ofReal 2) =
      GeomReal.ofReal 4 := by
  rw [geomOrlicz_ofReal_of_nonneg _ (by norm_num), PaperLib.MusielakOrliczSeq.OrliczFun.power_apply]
  congr 1
  norm_num

/-- Negative witness: clamping negative logarithmic arguments to `0` makes `geomOrlicz M` fail
strict monotonicity globally on `GeomReal`. -/
theorem not_strictMono_geomOrlicz (M : PaperLib.MusielakOrliczSeq.OrliczFun) :
    ¬ StrictMono (geomOrlicz M) := by
  intro hstrict
  have hlt : GeomReal.ofReal (-1) < (0 : GeomReal) := by
    rw [← GeomReal.toReal_lt_toReal, GeomReal.toReal_ofReal, GeomReal.toReal_zero]
    norm_num
  have heq : geomOrlicz M (GeomReal.ofReal (-1)) = geomOrlicz M 0 := by
    rw [geomOrlicz_ofReal, geomOrlicz_zero, max_eq_left (by norm_num), M.map_zero, map_zero]
  exact (hstrict hlt).ne heq

/-- Negative witness: `geomPow · (-1)` is not monotone on `GeomReal`. -/
theorem not_monotone_geomPow_neg_one : ¬ Monotone (fun x ↦ geomPow x (-1)) := by
  intro hmono
  have hle : GeomReal.ofReal 1 ≤ GeomReal.ofReal 2 := GeomReal.ofReal.monotone' (by norm_num)
  have hpow := hmono hle
  dsimp only at hpow
  rw [geomPow_ofReal_of_nonneg (by norm_num), geomPow_ofReal_of_nonneg (by norm_num)] at hpow
  have hreal : (1 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    GeomReal.expOrderRingIso.map_le_map_iff'.1 hpow
  norm_num at hreal

end Witnesses

end GeometricCalculus
