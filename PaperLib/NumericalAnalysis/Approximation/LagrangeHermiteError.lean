module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box2D
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# One-Dimensional Quadratic Lagrange and Cubic Hermite Interpolation Error Bounds

Three-node quadratic Lagrange interpolation (`NumericalAnalysis.quadLagrange1D`) and two-node cubic
Hermite interpolation (`NumericalAnalysis.cubicHermite1D`) on `NumericalAnalysis.RealInterval`, with
cardinal basis expansions, polynomial reproduction, sharp Cauchy--Rolle uniform remainder bounds,
width-scaled derivative error bounds, and sharpness witnesses on `[-1, 1]`, under standard axioms.

## Main declarations

- `NumericalAnalysis.quadLagrange1D`, `NumericalAnalysis.quadLagrangeBasis0`,
  `NumericalAnalysis.quadLagrangeBasis1`, `NumericalAnalysis.quadLagrangeBasis2`,
  `NumericalAnalysis.quadLagrange1D_eq_basis_sum`, `NumericalAnalysis.quadLagrange1D_quadratic_eq`,
  `NumericalAnalysis.abs_sub_quadLagrange1D_le`, `NumericalAnalysis.quadLagrangeDerivConst`,
  `NumericalAnalysis.abs_iteratedDeriv_sub_quadLagrange1D_le`.
- `NumericalAnalysis.cubicHermite1D`, `NumericalAnalysis.cubicHermiteBasisVal0`,
  `NumericalAnalysis.cubicHermiteBasisVal1`, `NumericalAnalysis.cubicHermiteBasisDer0`,
  `NumericalAnalysis.cubicHermiteBasisDer1`, `NumericalAnalysis.cubicHermite1D_eq_basis_sum`,
  `NumericalAnalysis.deriv_cubicHermite1D_lo`, `NumericalAnalysis.deriv_cubicHermite1D_hi`,
  `NumericalAnalysis.cubicHermite1D_cubic_eq`, `NumericalAnalysis.abs_sub_cubicHermite1D_le`,
  `NumericalAnalysis.cubicHermiteDerivConst`,
  `NumericalAnalysis.abs_iteratedDeriv_sub_cubicHermite1D_le`.
- `NumericalAnalysis.quadLagrange1D_sharp_unitInterval`,
  `NumericalAnalysis.cubicHermite1D_sharp_unitInterval`.
-/

public section

namespace NumericalAnalysis
noncomputable section

/-! ### Private calculus, polynomial, and Rolle helpers -/

private def centeredCubic (c₀ c₁ c₂ c₃ m x : ℝ) : ℝ :=
  c₀ + c₁ * (x - m) + c₂ * (x - m) ^ 2 + c₃ * (x - m) ^ 3

private lemma contDiff_centeredCubic (c₀ c₁ c₂ c₃ m : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (centeredCubic c₀ c₁ c₂ c₃ m) := by unfold centeredCubic; fun_prop

private lemma contDiff_ite_rad {I : RealInterval} {c : ℝ} {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x ↦ if I.rad = 0 then c else f x) := by
  by_cases hr : I.rad = 0 <;> simp only [hr, ↓reduceIte]; exacts [contDiff_const, hf]

private lemma hasDerivAt_centeredCubic (c₀ c₁ c₂ c₃ m x : ℝ) :
    HasDerivAt (centeredCubic c₀ c₁ c₂ c₃ m) (centeredCubic c₁ (2 * c₂) (3 * c₃) 0 m x) x := by
  unfold centeredCubic; have hs : HasDerivAt (fun t ↦ t - m) 1 x := (hasDerivAt_id x).sub_const m
  convert ((hasDerivAt_const x c₀).add (hs.const_mul c₁) |>.add
    ((hs.pow 2).const_mul c₂) |>.add ((hs.pow 3).const_mul c₃)) using 1; ring

private lemma deriv_centeredCubic (c₀ c₁ c₂ c₃ m : ℝ) :
    deriv (centeredCubic c₀ c₁ c₂ c₃ m) = centeredCubic c₁ (2 * c₂) (3 * c₃) 0 m :=
  funext fun x ↦ (hasDerivAt_centeredCubic c₀ c₁ c₂ c₃ m x).deriv

private lemma iteratedDeriv_two_centeredCubic (c₀ c₁ c₂ c₃ m : ℝ) :
    iteratedDeriv 2 (centeredCubic c₀ c₁ c₂ c₃ m) = centeredCubic (2 * c₂) (6 * c₃) 0 0 m := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_centeredCubic, deriv_centeredCubic]; ext x; unfold centeredCubic; ring

private lemma iteratedDeriv_three_centeredCubic (c₀ c₁ c₂ c₃ m : ℝ) :
    iteratedDeriv 3 (centeredCubic c₀ c₁ c₂ c₃ m) = fun _ ↦ 6 * c₃ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_centeredCubic,
    deriv_centeredCubic]; ext x; unfold centeredCubic; ring

private lemma iteratedDeriv_eq_zero_centeredCubic {k : ℕ} (hk : 4 ≤ k) (c₀ c₁ c₂ c₃ m x : ℝ) :
    iteratedDeriv k (centeredCubic c₀ c₁ c₂ c₃ m) x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩; clear hk
  have hfn : iteratedDeriv (j + 4) (centeredCubic c₀ c₁ c₂ c₃ m) = fun _ ↦ 0 := by
    induction j with
    | zero => rw [zero_add, show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_three_centeredCubic]; ext y; exact deriv_const y _
    | succ j ih => rw [Nat.succ_add, iteratedDeriv_succ, ih]; ext y; exact deriv_const y 0
  exact congrFun hfn x

private lemma iteratedDeriv_eq_zero_centeredQuad {k : ℕ} (hk : 3 ≤ k) (c₀ c₁ c₂ m x : ℝ) :
    iteratedDeriv k (centeredCubic c₀ c₁ c₂ 0 m) x = 0 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [iteratedDeriv_three_centeredCubic]; ring
  · exact iteratedDeriv_eq_zero_centeredCubic hgt c₀ c₁ c₂ 0 m x

private lemma abs_iteratedDeriv_err_eq {k : ℕ} {g P Q : ℝ → ℝ} {c₃ x : ℝ} (hP : ContDiff ℝ k P)
    (hQ : Q = fun t ↦ P t - centeredCubic (g x) (deriv g x) (iteratedDeriv 2 g x / 2) c₃ x t)
    (hk : k = 1 ∨ k = 2 ∨ (k = 3 ∧ c₃ = iteratedDeriv 3 g x / 6)) :
    |iteratedDeriv k g x - iteratedDeriv k P x| = |iteratedDeriv k Q x| := by
  rw [hQ, iteratedDeriv_fun_sub hP.contDiffAt (contDiff_centeredCubic _ _ _ _ _).contDiffAt,
    ← abs_neg, neg_sub]; congr 1
  rcases hk with rfl | rfl | ⟨rfl, rfl⟩
  · simp only [iteratedDeriv_one, deriv_centeredCubic]; unfold centeredCubic; ring
  · rw [iteratedDeriv_two_centeredCubic]; unfold centeredCubic; ring
  · rw [iteratedDeriv_three_centeredCubic]; ring

private lemma rad_eq_zero_imp_lo_hi {I : RealInterval} (h : I.rad = 0) :
    I.lo = I.mid ∧ I.hi = I.mid := by
  rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad, h]; exact ⟨by ring, by ring⟩

private lemma sq_sub_mid_le_sq_rad {I : RealInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    (x - I.mid) ^ 2 ≤ I.rad ^ 2 := sq_le_sq.mpr (by
  rw [abs_of_nonneg I.rad_nonneg]; exact I.abs_sub_mid_le_rad ((I.mem_toSet_iff x).mp hx))

private lemma abs_sub_le_wid {I : RealInterval} {x t : ℝ} (hx : x ∈ I.toSet) (ht : t ∈ I.toSet) :
    |t - x| ≤ I.wid := by
  rw [RealInterval.mem_toSet_iff, RealInterval.mem_def] at hx ht
  rw [RealInterval.wid_def, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

private lemma abs_div_le_of_pos {a b c : ℝ} (hb : 0 < b) (h : |a| ≤ c * b) : |a / b| ≤ c := by
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h

private lemma abs_div_mul_le {a b d A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hd : 0 < d)
    (hA : 0 ≤ A) : |(a / d) * b| ≤ A * B / d := by
  rw [abs_mul, abs_div, abs_of_pos hd, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) hA) hd.le

private lemma uIcc_subset_toSet {I : RealInterval} {x t : ℝ} (hx : x ∈ I.toSet)
    (ht : t ∈ I.toSet) : Set.uIcc x t ⊆ I.toSet := fun y hy ↦ by
  rw [RealInterval.toSet_def, Set.mem_Icc] at hx ht ⊢; rw [Set.uIcc, Set.mem_Icc] at hy
  exact ⟨le_trans (le_min hx.1 ht.1) hy.1, le_trans hy.2 (max_le hx.2 ht.2)⟩

private lemma rolle_on_open {f : ℝ → ℝ} {Ω : Set ℝ} {a b : ℝ} (hsub : Set.Icc a b ⊆ Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ ξ ∈ Set.Ioo a b, deriv f ξ = 0 :=
  exists_deriv_eq_zero hab (hf.continuousOn.mono hsub) (ha.trans hb.symm)

private lemma exists_iteratedDeriv_three_eq_zero_of_four_zeros {h : ℝ → ℝ} {Ω : Set ℝ}
    {a b c d : ℝ} (hΩ : IsOpen Ω) (hsub : Set.Icc a d ⊆ Ω) (hh : ContDiffOn ℝ 3 h Ω)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : h a = 0) (hb : h b = 0) (hc : h c = 0) (hd : h d = 0) :
    ∃ ζ ∈ Set.Ioo a d, iteratedDeriv 3 h ζ = 0 := by
  have hh1 : ContDiffOn ℝ 1 h Ω := hh.of_le (by norm_num)
  have hh'2 : ContDiffOn ℝ 2 (deriv h) Ω := hh.deriv_of_isOpen hΩ (by norm_num)
  have hh'1 : ContDiffOn ℝ 1 (deriv h) Ω := hh'2.of_le (by norm_num)
  have hh''1 : ContDiffOn ℝ 1 (deriv (deriv h)) Ω := hh'2.deriv_of_isOpen hΩ (by norm_num)
  obtain ⟨u₁, hu₁, hdu₁⟩ := rolle_on_open
    ((Set.Icc_subset_Icc_right (le_trans hbc.le hcd.le)).trans hsub) hh1 hab ha hb
  obtain ⟨u₂, hu₂, hdu₂⟩ := rolle_on_open
    ((Set.Icc_subset_Icc hab.le hcd.le).trans hsub) hh1 hbc hb hc
  obtain ⟨u₃, hu₃, hdu₃⟩ := rolle_on_open
    ((Set.Icc_subset_Icc_left (le_trans hab.le hbc.le)).trans hsub) hh1 hcd hc hd
  obtain ⟨v₁, hv₁, hddv₁⟩ := rolle_on_open
    ((Set.Icc_subset_Icc hu₁.1.le (le_trans hu₂.2.le hcd.le)).trans hsub)
    hh'1 (lt_trans hu₁.2 hu₂.1) hdu₁ hdu₂
  obtain ⟨v₂, hv₂, hddv₂⟩ := rolle_on_open
    ((Set.Icc_subset_Icc (le_trans hab.le hu₂.1.le) hu₃.2.le).trans hsub)
    hh'1 (lt_trans hu₂.2 hu₃.1) hdu₂ hdu₃
  obtain ⟨ζ, hζ, hdddζ⟩ := rolle_on_open
    ((Set.Icc_subset_Icc (le_trans hu₁.1.le hv₁.1.le) (le_trans hv₂.2.le hu₃.2.le)).trans hsub)
    hh''1 (lt_trans hv₁.2 hv₂.1) hddv₁ hddv₂
  refine ⟨ζ, ⟨lt_trans (lt_trans hu₁.1 hv₁.1) hζ.1, lt_trans hζ.2 (lt_trans hv₂.2 hu₃.2)⟩, ?_⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; exact hdddζ

private lemma abs_taylor_remainder_wid_le {g : ℝ → ℝ} {I : RealInterval} {Ω : Set ℝ} {n : ℕ}
    {M : ℝ} (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω) (hg : ContDiffOn ℝ (n + 1) g Ω) (hM0 : 0 ≤ M)
    (hM : ∀ ξ ∈ I.toSet, |iteratedDeriv (n + 1) g ξ| ≤ M) {x t : ℝ}
    (hx : x ∈ I.toSet) (ht : t ∈ I.toSet) :
    |g t - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (t - x) ^ k) *
        iteratedDeriv k g x| ≤ (M / (n + 1).factorial) * I.wid ^ (n + 1) := by
  have hfac : (0 : ℝ) < (n + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpt : |g t - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (t - x) ^ k) *
      iteratedDeriv k g x| ≤ (M / (n + 1).factorial) * |t - x| ^ (n + 1) := by
    rcases eq_or_ne x t with rfl | hxt
    · rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [zero_pow hb]) (by simp)]; simp
    · have hu : Set.uIcc x t ⊆ I.toSet := uIcc_subset_toSet hx ht
      obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxt
        (n := n) (hg.mono (hu.trans hsub))
      have heval : taylorWithinEval g n (Set.uIcc x t) x t = ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * (t - x) ^ k) * iteratedDeriv k g x := by
        rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hgk : ContDiffAt ℝ k g x := (hg.contDiffAt (hΩ.mem_nhds (hsub hx))).of_le
          (by have := Finset.mem_range.mp hk; norm_cast; omega)
        rw [smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv,
          iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxt) hgk Set.left_mem_uIcc]
      rw [heval] at hrem; rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos hfac, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hM ξ (hu ⟨hξ.1.le, hξ.2.le⟩)) hfac.le)
        (pow_nonneg (abs_nonneg _) _)
  exact hpt.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_wid hx ht) (n + 1)) (div_nonneg hM0 hfac.le))

private lemma abs_taylor_two_wid_le {g : ℝ → ℝ} {I : RealInterval} {Ω : Set ℝ} {M₃ : ℝ}
    (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω) (hg : ContDiffOn ℝ 3 g Ω) (hM₃_0 : 0 ≤ M₃)
    (hM₃ : ∀ ξ ∈ I.toSet, |iteratedDeriv 3 g ξ| ≤ M₃) {x t : ℝ}
    (hx : x ∈ I.toSet) (ht : t ∈ I.toSet) :
    |g t - centeredCubic (g x) (deriv g x) (iteratedDeriv 2 g x / 2) 0 x t| ≤
      (M₃ / 6) * I.wid ^ 3 := by
  have h := abs_taylor_remainder_wid_le (n := 2) hΩ hsub hg hM₃_0 hM₃ hx ht
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, iteratedDeriv_zero, iteratedDeriv_one] at h
  exact (by unfold centeredCubic; ring_nf : |g t - _| = _).trans_le (h.trans_eq (by norm_num))

private lemma abs_taylor_three_wid_le {g : ℝ → ℝ} {I : RealInterval} {Ω : Set ℝ} {M₄ : ℝ}
    (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω) (hg : ContDiffOn ℝ 4 g Ω) (hM₄_0 : 0 ≤ M₄)
    (hM₄ : ∀ ξ ∈ I.toSet, |iteratedDeriv 4 g ξ| ≤ M₄) {x t : ℝ}
    (hx : x ∈ I.toSet) (ht : t ∈ I.toSet) :
    |g t - centeredCubic (g x) (deriv g x) (iteratedDeriv 2 g x / 2)
      (iteratedDeriv 3 g x / 6) x t| ≤ (M₄ / 24) * I.wid ^ 4 := by
  have h := abs_taylor_remainder_wid_le (n := 3) hΩ hsub hg hM₄_0 hM₄ hx ht
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, iteratedDeriv_zero, iteratedDeriv_one] at h
  exact (by unfold centeredCubic; ring_nf : |g t - _| = _).trans_le (h.trans_eq (by norm_num))

/-! ### Part 1: Three-node quadratic Lagrange interpolation (`quadLagrange1D`) -/

/-- Three-node quadratic Lagrange interpolant of `g` at `{I.lo, I.mid, I.hi}` (`g I.mid` at
`I.rad = 0`). -/
def quadLagrange1D (g : ℝ → ℝ) (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then g I.mid
  else g I.mid + ((g I.hi - g I.lo) / (2 * I.rad)) * (x - I.mid) +
    ((g I.hi - 2 * g I.mid + g I.lo) / (2 * I.rad ^ 2)) * (x - I.mid) ^ 2

theorem quadLagrange1D_def (g : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    quadLagrange1D g I x = if I.rad = 0 then g I.mid
      else g I.mid + ((g I.hi - g I.lo) / (2 * I.rad)) * (x - I.mid) +
        ((g I.hi - 2 * g I.mid + g I.lo) / (2 * I.rad ^ 2)) * (x - I.mid) ^ 2 := by rfl

private lemma quadLagrange1D_eq_centeredCubic (g : ℝ → ℝ) (I : RealInterval) :
    quadLagrange1D g I = if I.rad = 0 then centeredCubic (g I.mid) 0 0 0 I.mid
      else centeredCubic (g I.mid) ((g I.hi - g I.lo) / (2 * I.rad))
        ((g I.hi - 2 * g I.mid + g I.lo) / (2 * I.rad ^ 2)) 0 I.mid := by
  ext x; unfold quadLagrange1D centeredCubic; split_ifs <;> ring

/-- Left-endpoint quadratic Lagrange cardinal basis polynomial on `I` (`0` at `I.rad = 0`). -/
def quadLagrangeBasis0 (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then 0 else ((x - I.mid) * (x - I.hi)) / (2 * I.rad ^ 2)

/-- Midpoint quadratic Lagrange cardinal basis polynomial on `I` (`1` at `I.rad = 0`). -/
def quadLagrangeBasis1 (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then 1 else 1 - (x - I.mid) ^ 2 / I.rad ^ 2

/-- Right-endpoint quadratic Lagrange cardinal basis polynomial on `I` (`0` at `I.rad = 0`). -/
def quadLagrangeBasis2 (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then 0 else ((x - I.lo) * (x - I.mid)) / (2 * I.rad ^ 2)

theorem quadLagrangeBasis0_def (I : RealInterval) (x : ℝ) : quadLagrangeBasis0 I x =
    if I.rad = 0 then 0 else ((x - I.mid) * (x - I.hi)) / (2 * I.rad ^ 2) := by rfl

theorem quadLagrangeBasis1_def (I : RealInterval) (x : ℝ) : quadLagrangeBasis1 I x =
    if I.rad = 0 then 1 else 1 - (x - I.mid) ^ 2 / I.rad ^ 2 := by rfl

theorem quadLagrangeBasis2_def (I : RealInterval) (x : ℝ) : quadLagrangeBasis2 I x =
    if I.rad = 0 then 0 else ((x - I.lo) * (x - I.mid)) / (2 * I.rad ^ 2) := by rfl

/-- Cardinal three-node basis expansion of `quadLagrange1D` for every `I : RealInterval`. -/
theorem quadLagrange1D_eq_basis_sum (g : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    quadLagrange1D g I x = g I.lo * quadLagrangeBasis0 I x +
      g I.mid * quadLagrangeBasis1 I x + g I.hi * quadLagrangeBasis2 I x := by
  unfold quadLagrange1D quadLagrangeBasis0 quadLagrangeBasis1 quadLagrangeBasis2
  split_ifs with hr; · ring
  rw [show x - I.lo = (x - I.mid) + I.rad by linarith [I.lo_eq_mid_sub_rad],
    show x - I.hi = (x - I.mid) - I.rad by linarith [I.hi_eq_mid_add_rad]]; field_simp [hr]; ring

/-- Constant reproduction of `quadLagrange1D` for every `I : RealInterval`. -/
theorem quadLagrange1D_const (c : ℝ) (I : RealInterval) (x : ℝ) :
    quadLagrange1D (fun _ ↦ c) I x = c := by unfold quadLagrange1D; split_ifs <;> ring

/-- Partition of unity for the three quadratic Lagrange cardinal basis functions. -/
theorem quadLagrangeBasis_sum_eq_one (I : RealInterval) (x : ℝ) :
    quadLagrangeBasis0 I x + quadLagrangeBasis1 I x + quadLagrangeBasis2 I x = 1 := by
  have h := quadLagrange1D_eq_basis_sum (fun _ ↦ 1) I x; rw [quadLagrange1D_const] at h; linarith

/-- Smoothness of `quadLagrangeBasis0 I` on `ℝ`. -/
theorem contDiff_quadLagrangeBasis0 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadLagrangeBasis0 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `quadLagrangeBasis1 I` on `ℝ`. -/
theorem contDiff_quadLagrangeBasis1 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadLagrangeBasis1 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `quadLagrangeBasis2 I` on `ℝ`. -/
theorem contDiff_quadLagrangeBasis2 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadLagrangeBasis2 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `quadLagrange1D g I` on `ℝ`. -/
theorem contDiff_quadLagrange1D (g : ℝ → ℝ) (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadLagrange1D g I) := by
  rw [quadLagrange1D_eq_centeredCubic]
  by_cases hr : I.rad = 0 <;> simp only [hr, ↓reduceIte] <;> exact contDiff_centeredCubic _ _ _ _ _

/-- Nodal interpolation of `quadLagrange1D` at `I.lo` (all `I : RealInterval`). -/
@[simp] theorem quadLagrange1D_lo (g : ℝ → ℝ) (I : RealInterval) :
    quadLagrange1D g I I.lo = g I.lo := by
  unfold quadLagrange1D; split_ifs with hr; · exact congrArg g (rad_eq_zero_imp_lo_hi hr).1.symm
  rw [show I.lo - I.mid = -I.rad by linarith [I.lo_eq_mid_sub_rad]]; field_simp [hr]; ring

/-- Nodal interpolation of `quadLagrange1D` at `I.mid` (all `I : RealInterval`). -/
@[simp] theorem quadLagrange1D_mid (g : ℝ → ℝ) (I : RealInterval) :
    quadLagrange1D g I I.mid = g I.mid := by unfold quadLagrange1D; split_ifs <;> ring

/-- Nodal interpolation of `quadLagrange1D` at `I.hi` (all `I : RealInterval`). -/
@[simp] theorem quadLagrange1D_hi (g : ℝ → ℝ) (I : RealInterval) :
    quadLagrange1D g I I.hi = g I.hi := by
  unfold quadLagrange1D; split_ifs with hr; · exact congrArg g (rad_eq_zero_imp_lo_hi hr).2.symm
  rw [show I.hi - I.mid = I.rad by linarith [I.hi_eq_mid_add_rad]]; field_simp [hr]; ring

/-- Additivity of `quadLagrange1D` in the interpolated function. -/
theorem quadLagrange1D_add (g₁ g₂ : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    quadLagrange1D (fun t ↦ g₁ t + g₂ t) I x = quadLagrange1D g₁ I x + quadLagrange1D g₂ I x := by
  rw [quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum]; ring

/-- Subtractivity of `quadLagrange1D` in the interpolated function. -/
theorem quadLagrange1D_sub (g₁ g₂ : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    quadLagrange1D (fun t ↦ g₁ t - g₂ t) I x = quadLagrange1D g₁ I x - quadLagrange1D g₂ I x := by
  rw [quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum]; ring

/-- Homogeneous scalar linearity of `quadLagrange1D` in the interpolated function. -/
theorem quadLagrange1D_const_mul (c : ℝ) (g : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    quadLagrange1D (fun t ↦ c * g t) I x = c * quadLagrange1D g I x := by
  rw [quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum]; ring

/-- Commutation of `iteratedDeriv k` with the cardinal basis expansion of `quadLagrange1D`. -/
theorem iteratedDeriv_quadLagrange1D_eq_basis_sum (g : ℝ → ℝ) (I : RealInterval) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (quadLagrange1D g I) x = g I.lo * iteratedDeriv k (quadLagrangeBasis0 I) x +
      g I.mid * iteratedDeriv k (quadLagrangeBasis1 I) x +
      g I.hi * iteratedDeriv k (quadLagrangeBasis2 I) x := by
  have hc (c : ℝ) {b : ℝ → ℝ} (hb : ContDiff ℝ k b) : ContDiffAt ℝ k (fun t ↦ c * b t) x :=
    (contDiff_const.mul hb).contDiffAt
  have h0 := hc (g I.lo) (contDiff_quadLagrangeBasis0 I)
  have h1 := hc (g I.mid) (contDiff_quadLagrangeBasis1 I)
  rw [funext (quadLagrange1D_eq_basis_sum g I),
    iteratedDeriv_fun_add (h0.add h1) (hc (g I.hi) (contDiff_quadLagrangeBasis2 I)),
    iteratedDeriv_fun_add h0 h1, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]

private lemma quadLagrange1D_centeredQuad_eq {I : RealInterval} (hr : 0 < I.rad)
    (c₀ c₁ c₂ a : ℝ) : quadLagrange1D (centeredCubic c₀ c₁ c₂ 0 a) I =
      centeredCubic c₀ c₁ c₂ 0 a := by
  ext x; unfold quadLagrange1D centeredCubic; simp only [hr.ne', ↓reduceIte]
  rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad]; field_simp [hr.ne']; ring

/-- Exact reproduction of quadratic polynomials `c₀ + c₁ * t + c₂ * t ^ 2` for `0 < I.rad`. -/
theorem quadLagrange1D_quadratic_eq {I : RealInterval} (hr : 0 < I.rad) (c₀ c₁ c₂ x : ℝ) :
    quadLagrange1D (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) I x = c₀ + c₁ * x + c₂ * x ^ 2 := by
  rw [show (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) = centeredCubic c₀ c₁ c₂ 0 0 by
    ext t; unfold centeredCubic; ring, quadLagrange1D_centeredQuad_eq hr]
  unfold centeredCubic; ring

/-- Vanishing of `iteratedDeriv k (quadLagrange1D g I)` for every derivative order `3 ≤ k`. -/
theorem iteratedDeriv_quadLagrange1D_eq_zero {k : ℕ} (hk : 3 ≤ k) (g : ℝ → ℝ) (I : RealInterval)
    (x : ℝ) : iteratedDeriv k (quadLagrange1D g I) x = 0 := by
  rw [quadLagrange1D_eq_centeredCubic]
  split_ifs <;> exact iteratedDeriv_eq_zero_centeredQuad hk _ _ _ _ x

private lemma abs_lagrange_nodal_cubic_le {I : RealInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    |(x - I.lo) * (x - I.mid) * (x - I.hi)| ≤ (2 * Real.sqrt 3 / 9) * I.rad ^ 3 := by
  set u := x - I.mid; set r := I.rad
  have hprod : (x - I.lo) * (x - I.mid) * (x - I.hi) = u ^ 3 - r ^ 2 * u := by
    rw [show x - I.lo = u + r by dsimp [u, r]; linarith [I.lo_eq_mid_sub_rad],
      show x - I.hi = u - r by dsimp [u, r]; linarith [I.hi_eq_mid_add_rad]]; dsimp [u]; ring
  have hdiff : 0 ≤ (4 / 27 : ℝ) * r ^ 6 - (u ^ 3 - r ^ 2 * u) ^ 2 := by
    rw [show (4 / 27 : ℝ) * r ^ 6 - (u ^ 3 - r ^ 2 * u) ^ 2 =
      (3 * u ^ 2 - r ^ 2) ^ 2 * (4 * r ^ 2 - 3 * u ^ 2) / 27 by ring]
    exact div_nonneg (mul_nonneg (sq_nonneg _)
      (by linarith [sq_sub_mid_le_sq_rad hx, sq_nonneg u])) (by norm_num)
  have hrhs : 0 ≤ (2 * Real.sqrt 3 / 9) * r ^ 3 :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)) (by norm_num))
      (pow_nonneg I.rad_nonneg 3)
  rw [hprod, ← abs_of_nonneg hrhs, ← sq_le_sq,
    show ((2 * Real.sqrt 3 / 9) * r ^ 3) ^ 2 = (4 * Real.sqrt 3 ^ 2 / 81) * r ^ 6 by ring,
    Real.sq_sqrt (by norm_num)]; linarith

/-- Sharp Cauchy--Rolle uniform error bound for three-node quadratic Lagrange interpolation on
any `I : RealInterval`: `|g x - quadLagrange1D g I x| ≤ (Real.sqrt 3 / 27) * I.rad ^ 3 * M₃`. -/
theorem abs_sub_quadLagrange1D_le {g : ℝ → ℝ} {I : RealInterval} {Ω : Set ℝ} {M₃ : ℝ}
    (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω) (hg : ContDiffOn ℝ 3 g Ω)
    (hM₃_nonneg : 0 ≤ M₃) (hM₃ : ∀ ξ ∈ I.toSet, |iteratedDeriv 3 g ξ| ≤ M₃)
    {x : ℝ} (hx : x ∈ I.toSet) :
    |g x - quadLagrange1D g I x| ≤ (Real.sqrt 3 / 27) * I.rad ^ 3 * M₃ := by
  have hrhs_nonneg : 0 ≤ (Real.sqrt 3 / 27) * I.rad ^ 3 * M₃ :=
    mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num))
      (pow_nonneg I.rad_nonneg 3)) hM₃_nonneg
  by_cases hnode : x = I.lo ∨ x = I.mid ∨ x = I.hi
  · rcases hnode with rfl | rfl | rfl <;>
      { simp only [quadLagrange1D_lo, quadLagrange1D_mid, quadLagrange1D_hi, sub_self, abs_zero]
        exact hrhs_nonneg }
  · push Not at hnode; rcases hnode with ⟨hx_lo, hx_mid, hx_hi⟩
    have hx_mem : I.lo ≤ x ∧ x ≤ I.hi := (RealInterval.mem_def I x).mp ((I.mem_toSet_iff x).mp hx)
    have hlo_lt_x : I.lo < x := lt_of_le_of_ne hx_mem.1 (Ne.symm hx_lo)
    have hx_lt_hi : x < I.hi := lt_of_le_of_ne hx_mem.2 hx_hi
    have hr_pos : 0 < I.rad := by rw [RealInterval.rad_def]; linarith
    set w : ℝ → ℝ := fun t ↦ (t - I.lo) * (t - I.mid) * (t - I.hi)
    have hw_eq : w = centeredCubic 0 (-I.rad ^ 2) 0 1 I.mid := by
      ext t; unfold w centeredCubic; rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad]; ring
    have hwx_ne : w x ≠ 0 := mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hx_lo) (sub_ne_zero.mpr hx_mid)) (sub_ne_zero.mpr hx_hi)
    set K : ℝ := (g x - quadLagrange1D g I x) / w x
    set φ : ℝ → ℝ := fun t ↦ g t - (quadLagrange1D g I t + K * w t)
    have hφ_x : φ x = 0 := by simp only [φ, K]; rw [div_mul_cancel₀ _ hwx_ne]; ring
    have hw_cd : ContDiff ℝ 3 w := hw_eq ▸ contDiff_centeredCubic _ _ _ _ _
    have hφ_cd : ContDiffOn ℝ 3 φ Ω :=
      hg.sub ((contDiff_quadLagrange1D g I).add (contDiff_const.mul hw_cd)).contDiffOn
    obtain ⟨ζ, hζ, hφ3ζ⟩ : ∃ ζ ∈ Set.Ioo I.lo I.hi, iteratedDeriv 3 φ ζ = 0 := by
      rcases lt_or_gt_of_ne hx_mid with hx_lt_mid | hmid_lt_x
      · exact exists_iteratedDeriv_three_eq_zero_of_four_zeros hΩ (I.toSet_def ▸ hsub) hφ_cd
          hlo_lt_x hx_lt_mid (by linarith [I.hi_eq_mid_add_rad])
          (by simp [φ, w]) hφ_x (by simp [φ, w]) (by simp [φ, w])
      · exact exists_iteratedDeriv_three_eq_zero_of_four_zeros hΩ (I.toSet_def ▸ hsub) hφ_cd
          (by linarith [I.lo_eq_mid_sub_rad]) hmid_lt_x hx_lt_hi
          (by simp [φ, w]) (by simp [φ, w]) hφ_x (by simp [φ, w])
    have hζ_mem : ζ ∈ I.toSet := by rw [RealInterval.toSet_def]; exact ⟨hζ.1.le, hζ.2.le⟩
    have hg_at : ContDiffAt ℝ 3 g ζ := hg.contDiffAt (hΩ.mem_nhds (hsub hζ_mem))
    have hw_at : ContDiffAt ℝ 3 (fun t ↦ K * w t) ζ := (contDiff_const.mul hw_cd).contDiffAt
    have hq_at : ContDiffAt ℝ 3 (quadLagrange1D g I) ζ := (contDiff_quadLagrange1D g I).contDiffAt
    have h3φ : iteratedDeriv 3 φ ζ = iteratedDeriv 3 g ζ - 6 * K := by
      change iteratedDeriv 3 (fun t ↦ g t - (quadLagrange1D g I t + K * w t)) ζ = _
      rw [iteratedDeriv_fun_sub hg_at (hq_at.add hw_at), iteratedDeriv_fun_add hq_at hw_at,
        iteratedDeriv_quadLagrange1D_eq_zero le_rfl g I ζ,
        iteratedDeriv_const_mul_field, hw_eq, iteratedDeriv_three_centeredCubic]; ring
    have herr : g x - quadLagrange1D g I x = (iteratedDeriv 3 g ζ / 6) * w x := by
      have hmul : K * w x = g x - quadLagrange1D g I x := div_mul_cancel₀ _ hwx_ne
      rw [← hmul, show K = iteratedDeriv 3 g ζ / 6 by linarith [hφ3ζ, h3φ]]
    rw [herr, abs_mul, abs_div, show |(6 : ℝ)| = 6 by norm_num]
    exact (mul_le_mul (div_le_div_of_nonneg_right (hM₃ ζ hζ_mem) (by norm_num))
      (abs_lagrange_nodal_cubic_le hx) (abs_nonneg _)
      (div_nonneg hM₃_nonneg (by norm_num))).trans_eq (by ring)

/-- Explicit width-scaled derivative error constant for `quadLagrange1D`: `√3 / 216`, `5 / 3`,
`8 / 3`. -/
def quadLagrangeDerivConst (k : ℕ) : ℝ :=
  if k = 0 then Real.sqrt 3 / 216 else if k = 1 then 5 / 3 else 8 / 3

theorem quadLagrangeDerivConst_def (k : ℕ) : quadLagrangeDerivConst k =
    if k = 0 then Real.sqrt 3 / 216 else if k = 1 then 5 / 3 else 8 / 3 := by rfl

/-- Strict positivity of `quadLagrangeDerivConst k` for every `k : ℕ`. -/
theorem quadLagrangeDerivConst_pos (k : ℕ) : 0 < quadLagrangeDerivConst k := by
  unfold quadLagrangeDerivConst; split_ifs
  · exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  all_goals norm_num

/-- Width-scaled `k`-th derivative error bound (`k ≤ 2`, `0 < I.rad`) for `quadLagrange1D`. -/
theorem abs_iteratedDeriv_sub_quadLagrange1D_le {k : ℕ} (hk : k ≤ 2) {I : RealInterval}
    (hr : 0 < I.rad) {g : ℝ → ℝ} {Ω : Set ℝ} {M₃ : ℝ} (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω)
    (hg : ContDiffOn ℝ 3 g Ω) (hM₃_nonneg : 0 ≤ M₃)
    (hM₃ : ∀ ξ ∈ I.toSet, |iteratedDeriv 3 g ξ| ≤ M₃) {x : ℝ} (hx : x ∈ I.toSet) :
    |iteratedDeriv k g x - iteratedDeriv k (quadLagrange1D g I) x| ≤
      quadLagrangeDerivConst k * I.wid ^ (3 - k) * M₃ := by
  have hw_eq : I.wid = 2 * I.rad := I.wid_eq_two_mul_rad
  have hw_pos : 0 < I.wid := by linarith
  rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk_pos
  · subst h0; simp only [iteratedDeriv_zero, quadLagrangeDerivConst, ↓reduceIte, Nat.sub_zero]
    exact (abs_sub_quadLagrange1D_le hΩ hsub hg hM₃_nonneg hM₃ hx).trans_eq (by rw [hw_eq]; ring)
  · set T₂ : ℝ → ℝ := centeredCubic (g x) (deriv g x) (iteratedDeriv 2 g x / 2) 0 x
    set R : ℝ → ℝ := fun t ↦ g t - T₂ t
    have hQR_eq : quadLagrange1D R I = fun t ↦ quadLagrange1D g I t - T₂ t := by
      ext t; dsimp [R]; rw [quadLagrange1D_sub, quadLagrange1D_centeredQuad_eq hr]
    set q₁ := (R I.hi - R I.lo) / (2 * I.rad)
    set q₂ := (R I.hi - 2 * R I.mid + R I.lo) / (2 * I.rad ^ 2)
    have hQR_cd : quadLagrange1D R I = centeredCubic (R I.mid) q₁ q₂ 0 I.mid := by
      rw [quadLagrange1D_eq_centeredCubic]; simp only [hr.ne', ↓reduceIte]; rfl
    have hR_lo : |R I.lo| ≤ (M₃ / 6) * I.wid ^ 3 :=
      abs_taylor_two_wid_le hΩ hsub hg hM₃_nonneg hM₃ hx ((I.mem_toSet_iff _).mpr I.mem_lo)
    have hR_mid : |R I.mid| ≤ (M₃ / 6) * I.wid ^ 3 :=
      abs_taylor_two_wid_le hΩ hsub hg hM₃_nonneg hM₃ hx I.mem_mid
    have hR_hi : |R I.hi| ≤ (M₃ / 6) * I.wid ^ 3 :=
      abs_taylor_two_wid_le hΩ hsub hg hM₃_nonneg hM₃ hx ((I.mem_toSet_iff _).mpr I.mem_hi)
    have hdiff1 : |R I.hi - R I.lo| ≤ (M₃ / 3) * I.wid ^ 3 := by
      linarith [abs_sub (R I.hi) (R I.lo), hR_hi, hR_lo]
    have hdiff2 : |R I.hi - 2 * R I.mid + R I.lo| ≤ (2 * M₃ / 3) * I.wid ^ 3 := by
      rw [show R I.hi - 2 * R I.mid + R I.lo = (R I.hi - R I.mid) + (R I.lo - R I.mid) by ring]
      linarith [abs_add_le (R I.hi - R I.mid) (R I.lo - R I.mid),
        abs_sub (R I.hi) (R I.mid), abs_sub (R I.lo) (R I.mid)]
    have hu : |x - I.mid| ≤ I.wid / 2 := by
      linarith [RealInterval.abs_sub_mid_le_rad ((I.mem_toSet_iff x).mp hx)]
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [abs_iteratedDeriv_err_eq (contDiff_quadLagrange1D g I) hQR_eq (Or.inl rfl),
        iteratedDeriv_one, hQR_cd, deriv_centeredCubic,
        show centeredCubic q₁ (2 * q₂) (3 * 0) 0 I.mid x =
          (R I.hi - R I.lo) / I.wid +
            ((4 * (R I.hi - 2 * R I.mid + R I.lo)) / I.wid ^ 2) * (x - I.mid) by
          unfold centeredCubic; dsimp [q₁, q₂]; rw [hw_eq]; field_simp [hr.ne']; ring]
      simp only [quadLagrangeDerivConst, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show 3 - 1 = 2 from rfl]
      have ht1 : |(R I.hi - R I.lo) / I.wid| ≤ (1 / 3) * I.wid ^ 2 * M₃ :=
        abs_div_le_of_pos hw_pos (by nlinarith [hdiff1])
      have ht2 : |((4 * (R I.hi - 2 * R I.mid + R I.lo)) / I.wid ^ 2) * (x - I.mid)| ≤
          (4 / 3) * I.wid ^ 2 * M₃ :=
        (abs_div_mul_le (A := (8 * M₃ / 3) * I.wid ^ 3) (B := I.wid / 2)
          (by rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; linarith [hdiff2]) hu (pow_pos hw_pos 2)
          (mul_nonneg (div_nonneg (by linarith) (by norm_num))
            (pow_nonneg hw_pos.le 3))).trans_eq (by field_simp [hw_pos.ne']; ring)
      exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_iteratedDeriv_err_eq (contDiff_quadLagrange1D g I) hQR_eq (Or.inr (Or.inl rfl)),
        hQR_cd, iteratedDeriv_two_centeredCubic,
        show centeredCubic (2 * q₂) (6 * 0) 0 0 I.mid x =
          4 * (R I.hi - 2 * R I.mid + R I.lo) / I.wid ^ 2 by
          unfold centeredCubic; dsimp [q₂]; rw [hw_eq]; field_simp [hr.ne']; ring]
      simp only [quadLagrangeDerivConst, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show 3 - 2 = 1 from rfl, pow_one]
      exact abs_div_le_of_pos (pow_pos hw_pos 2)
        (by rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; nlinarith [hdiff2])

/-! ### Part 2: Two-node cubic Hermite interpolation (`cubicHermite1D`) -/

/-- Two-node cubic Hermite interpolant of value data `g` and derivative data `g'` at `{I.lo, I.hi}`
(`g I.mid` at `I.rad = 0`). -/
def cubicHermite1D (g g' : ℝ → ℝ) (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then g I.mid
  else let u := x - I.mid; let r := I.rad
    ((g I.hi + g I.lo) / 2 - (r / 4) * (g' I.hi - g' I.lo)) +
      (3 * (g I.hi - g I.lo) / (4 * r) - (g' I.hi + g' I.lo) / 4) * u +
      ((g' I.hi - g' I.lo) / (4 * r)) * u ^ 2 +
      (-(g I.hi - g I.lo) / (4 * r ^ 3) + (g' I.hi + g' I.lo) / (4 * r ^ 2)) * u ^ 3

theorem cubicHermite1D_def (g g' : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D g g' I x = if I.rad = 0 then g I.mid
      else let u := x - I.mid; let r := I.rad
        ((g I.hi + g I.lo) / 2 - (r / 4) * (g' I.hi - g' I.lo)) +
          (3 * (g I.hi - g I.lo) / (4 * r) - (g' I.hi + g' I.lo) / 4) * u +
          ((g' I.hi - g' I.lo) / (4 * r)) * u ^ 2 +
          (-(g I.hi - g I.lo) / (4 * r ^ 3) + (g' I.hi + g' I.lo) / (4 * r ^ 2)) * u ^ 3 := by rfl

private lemma cubicHermite1D_eq_centeredCubic (g g' : ℝ → ℝ) (I : RealInterval) :
    cubicHermite1D g g' I = if I.rad = 0 then centeredCubic (g I.mid) 0 0 0 I.mid
      else centeredCubic ((g I.hi + g I.lo) / 2 - (I.rad / 4) * (g' I.hi - g' I.lo))
        (3 * (g I.hi - g I.lo) / (4 * I.rad) - (g' I.hi + g' I.lo) / 4)
        ((g' I.hi - g' I.lo) / (4 * I.rad))
        (-(g I.hi - g I.lo) / (4 * I.rad ^ 3) + (g' I.hi + g' I.lo) / (4 * I.rad ^ 2)) I.mid := by
  ext x; unfold cubicHermite1D centeredCubic; split_ifs <;> ring

/-- Left-endpoint value Hermite cardinal basis polynomial on `I` (`1 / 2` at `I.rad = 0`). -/
def cubicHermiteBasisVal0 (I : RealInterval) (x : ℝ) : ℝ := if I.rad = 0 then 1 / 2
  else ((I.rad - (x - I.mid)) ^ 2 * (2 * I.rad + (x - I.mid))) / (4 * I.rad ^ 3)

/-- Right-endpoint value Hermite cardinal basis polynomial on `I` (`1 / 2` at `I.rad = 0`). -/
def cubicHermiteBasisVal1 (I : RealInterval) (x : ℝ) : ℝ := if I.rad = 0 then 1 / 2
  else ((I.rad + (x - I.mid)) ^ 2 * (2 * I.rad - (x - I.mid))) / (4 * I.rad ^ 3)

/-- Left-endpoint derivative Hermite cardinal basis polynomial on `I` (`0` at `I.rad = 0`). -/
def cubicHermiteBasisDer0 (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then 0 else ((I.rad - (x - I.mid)) ^ 2 * (I.rad + (x - I.mid))) / (4 * I.rad ^ 2)

/-- Right-endpoint derivative Hermite cardinal basis polynomial on `I` (`0` at `I.rad = 0`). -/
def cubicHermiteBasisDer1 (I : RealInterval) (x : ℝ) : ℝ :=
  if I.rad = 0 then 0 else (((x - I.mid) - I.rad) * (I.rad + (x - I.mid)) ^ 2) / (4 * I.rad ^ 2)

theorem cubicHermiteBasisVal0_def (I : RealInterval) (x : ℝ) : cubicHermiteBasisVal0 I x =
    if I.rad = 0 then 1 / 2
    else ((I.rad - (x - I.mid)) ^ 2 * (2 * I.rad + (x - I.mid))) / (4 * I.rad ^ 3) := by rfl

theorem cubicHermiteBasisVal1_def (I : RealInterval) (x : ℝ) : cubicHermiteBasisVal1 I x =
    if I.rad = 0 then 1 / 2
    else ((I.rad + (x - I.mid)) ^ 2 * (2 * I.rad - (x - I.mid))) / (4 * I.rad ^ 3) := by rfl

theorem cubicHermiteBasisDer0_def (I : RealInterval) (x : ℝ) : cubicHermiteBasisDer0 I x =
    if I.rad = 0 then 0
    else ((I.rad - (x - I.mid)) ^ 2 * (I.rad + (x - I.mid))) / (4 * I.rad ^ 2) := by rfl

theorem cubicHermiteBasisDer1_def (I : RealInterval) (x : ℝ) : cubicHermiteBasisDer1 I x =
    if I.rad = 0 then 0
    else (((x - I.mid) - I.rad) * (I.rad + (x - I.mid)) ^ 2) / (4 * I.rad ^ 2) := by rfl

/-- Four-term cardinal Hermite basis expansion of `cubicHermite1D` for every `I : RealInterval`. -/
theorem cubicHermite1D_eq_basis_sum (g g' : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D g g' I x = g I.lo * cubicHermiteBasisVal0 I x +
      g I.hi * cubicHermiteBasisVal1 I x + g' I.lo * cubicHermiteBasisDer0 I x +
      g' I.hi * cubicHermiteBasisDer1 I x := by
  unfold cubicHermite1D cubicHermiteBasisVal0 cubicHermiteBasisVal1
    cubicHermiteBasisDer0 cubicHermiteBasisDer1
  split_ifs with hr
  · obtain ⟨hlo, hhi⟩ := rad_eq_zero_imp_lo_hi hr; rw [hlo, hhi]; ring
  · field_simp [hr]; ring

/-- Smoothness of `cubicHermiteBasisVal0 I` on `ℝ`. -/
theorem contDiff_cubicHermiteBasisVal0 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cubicHermiteBasisVal0 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `cubicHermiteBasisVal1 I` on `ℝ`. -/
theorem contDiff_cubicHermiteBasisVal1 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cubicHermiteBasisVal1 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `cubicHermiteBasisDer0 I` on `ℝ`. -/
theorem contDiff_cubicHermiteBasisDer0 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cubicHermiteBasisDer0 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `cubicHermiteBasisDer1 I` on `ℝ`. -/
theorem contDiff_cubicHermiteBasisDer1 (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cubicHermiteBasisDer1 I) := contDiff_ite_rad (by fun_prop)

/-- Smoothness of `cubicHermite1D g g' I` on `ℝ`. -/
theorem contDiff_cubicHermite1D (g g' : ℝ → ℝ) (I : RealInterval) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cubicHermite1D g g' I) := by
  rw [cubicHermite1D_eq_centeredCubic]
  by_cases hr : I.rad = 0 <;> simp only [hr, ↓reduceIte] <;> exact contDiff_centeredCubic _ _ _ _ _

/-- Endpoint value interpolation of `cubicHermite1D` at `I.lo` (all `I : RealInterval`). -/
@[simp] theorem cubicHermite1D_lo (g g' : ℝ → ℝ) (I : RealInterval) :
    cubicHermite1D g g' I I.lo = g I.lo := by
  unfold cubicHermite1D; split_ifs with hr; · exact congrArg g (rad_eq_zero_imp_lo_hi hr).1.symm
  simp only [show I.lo - I.mid = -I.rad by linarith [I.lo_eq_mid_sub_rad]]; field_simp [hr]; ring

/-- Endpoint value interpolation of `cubicHermite1D` at `I.hi` (all `I : RealInterval`). -/
@[simp] theorem cubicHermite1D_hi (g g' : ℝ → ℝ) (I : RealInterval) :
    cubicHermite1D g g' I I.hi = g I.hi := by
  unfold cubicHermite1D; split_ifs with hr; · exact congrArg g (rad_eq_zero_imp_lo_hi hr).2.symm
  simp only [show I.hi - I.mid = I.rad by linarith [I.hi_eq_mid_add_rad]]; field_simp [hr]; ring

/-- Endpoint derivative interpolation of `cubicHermite1D` at `I.lo` for `0 < I.rad`. -/
theorem deriv_cubicHermite1D_lo {I : RealInterval} (hr : 0 < I.rad) (g g' : ℝ → ℝ) :
    deriv (cubicHermite1D g g' I) I.lo = g' I.lo := by
  rw [cubicHermite1D_eq_centeredCubic]; simp only [hr.ne', ↓reduceIte]; rw [deriv_centeredCubic]
  unfold centeredCubic; rw [show I.lo - I.mid = -I.rad by linarith [I.lo_eq_mid_sub_rad]]
  field_simp [hr.ne']; ring

/-- Endpoint derivative interpolation of `cubicHermite1D` at `I.hi` for `0 < I.rad`. -/
theorem deriv_cubicHermite1D_hi {I : RealInterval} (hr : 0 < I.rad) (g g' : ℝ → ℝ) :
    deriv (cubicHermite1D g g' I) I.hi = g' I.hi := by
  rw [cubicHermite1D_eq_centeredCubic]; simp only [hr.ne', ↓reduceIte]; rw [deriv_centeredCubic]
  unfold centeredCubic; rw [show I.hi - I.mid = I.rad by linarith [I.hi_eq_mid_add_rad]]
  field_simp [hr.ne']; ring

/-- Constant reproduction of `cubicHermite1D` for every `I : RealInterval`. -/
theorem cubicHermite1D_const (c : ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D (fun _ ↦ c) (fun _ ↦ 0) I x = c := by unfold cubicHermite1D; split_ifs <;> ring

/-- Partition of unity for the two value Hermite cardinal basis functions. -/
theorem cubicHermiteBasisVal_sum_eq_one (I : RealInterval) (x : ℝ) :
    cubicHermiteBasisVal0 I x + cubicHermiteBasisVal1 I x = 1 := by
  have h := cubicHermite1D_eq_basis_sum (fun _ ↦ 1) (fun _ ↦ 0) I x
  rw [cubicHermite1D_const] at h; linarith

/-- Joint additivity of `cubicHermite1D` in `(g, g')`. -/
theorem cubicHermite1D_add (g₁ g₁' g₂ g₂' : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D (fun t ↦ g₁ t + g₂ t) (fun t ↦ g₁' t + g₂' t) I x =
      cubicHermite1D g₁ g₁' I x + cubicHermite1D g₂ g₂' I x := by
  rw [cubicHermite1D_eq_basis_sum, cubicHermite1D_eq_basis_sum, cubicHermite1D_eq_basis_sum]; ring

/-- Joint subtractivity of `cubicHermite1D` in `(g, g')`. -/
theorem cubicHermite1D_sub (g₁ g₁' g₂ g₂' : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D (fun t ↦ g₁ t - g₂ t) (fun t ↦ g₁' t - g₂' t) I x =
      cubicHermite1D g₁ g₁' I x - cubicHermite1D g₂ g₂' I x := by
  rw [cubicHermite1D_eq_basis_sum, cubicHermite1D_eq_basis_sum, cubicHermite1D_eq_basis_sum]; ring

/-- Joint scalar homogeneity of `cubicHermite1D` in `(g, g')`. -/
theorem cubicHermite1D_const_mul (c : ℝ) (g g' : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D (fun t ↦ c * g t) (fun t ↦ c * g' t) I x = c * cubicHermite1D g g' I x := by
  rw [cubicHermite1D_eq_basis_sum, cubicHermite1D_eq_basis_sum]; ring

/-- Commutation of `iteratedDeriv k` with the cardinal basis expansion of `cubicHermite1D`. -/
theorem iteratedDeriv_cubicHermite1D_eq_basis_sum (g g' : ℝ → ℝ) (I : RealInterval) (k : ℕ)
    (x : ℝ) : iteratedDeriv k (cubicHermite1D g g' I) x =
      g I.lo * iteratedDeriv k (cubicHermiteBasisVal0 I) x +
        g I.hi * iteratedDeriv k (cubicHermiteBasisVal1 I) x +
        g' I.lo * iteratedDeriv k (cubicHermiteBasisDer0 I) x +
        g' I.hi * iteratedDeriv k (cubicHermiteBasisDer1 I) x := by
  have hc (c : ℝ) {b : ℝ → ℝ} (hb : ContDiff ℝ k b) : ContDiffAt ℝ k (fun t ↦ c * b t) x :=
    (contDiff_const.mul hb).contDiffAt
  have hv0 := hc (g I.lo) (contDiff_cubicHermiteBasisVal0 I)
  have hv1 := hc (g I.hi) (contDiff_cubicHermiteBasisVal1 I)
  have hd0 := hc (g' I.lo) (contDiff_cubicHermiteBasisDer0 I)
  rw [funext (cubicHermite1D_eq_basis_sum g g' I),
    iteratedDeriv_fun_add ((hv0.add hv1).add hd0) (hc (g' I.hi) (contDiff_cubicHermiteBasisDer1 I)),
    iteratedDeriv_fun_add (hv0.add hv1) hd0, iteratedDeriv_fun_add hv0 hv1,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma cubicHermite1D_centeredCubic_eq {I : RealInterval} (hr : 0 < I.rad)
    (c₀ c₁ c₂ c₃ a : ℝ) :
    cubicHermite1D (centeredCubic c₀ c₁ c₂ c₃ a) (deriv (centeredCubic c₀ c₁ c₂ c₃ a)) I =
      centeredCubic c₀ c₁ c₂ c₃ a := by
  rw [deriv_centeredCubic]; ext x; unfold cubicHermite1D centeredCubic
  simp only [hr.ne', ↓reduceIte]; rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad]
  field_simp [hr.ne']; ring

/-- Exact reproduction of cubic polynomials `c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3`. -/
theorem cubicHermite1D_cubic_eq {I : RealInterval} (hr : 0 < I.rad) (c₀ c₁ c₂ c₃ x : ℝ) :
    cubicHermite1D (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)
      (fun t ↦ c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2) I x =
      c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 := by
  unfold cubicHermite1D; simp only [hr.ne', ↓reduceIte]
  rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad]; field_simp [hr.ne']; ring

/-- Exact reproduction of cubic polynomials when passing `deriv` as the second argument. -/
theorem cubicHermite1D_deriv_cubic_eq {I : RealInterval} (hr : 0 < I.rad) (c₀ c₁ c₂ c₃ x : ℝ) :
    cubicHermite1D (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)
      (deriv (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) I x =
      c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 := by
  rw [show (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) = centeredCubic c₀ c₁ c₂ c₃ 0 by
    ext t; unfold centeredCubic; ring, cubicHermite1D_centeredCubic_eq hr]
  unfold centeredCubic; ring

/-- Vanishing of `iteratedDeriv k (cubicHermite1D g g' I)` for every derivative order `4 ≤ k`. -/
theorem iteratedDeriv_cubicHermite1D_eq_zero {k : ℕ} (hk : 4 ≤ k) (g g' : ℝ → ℝ)
    (I : RealInterval) (x : ℝ) : iteratedDeriv k (cubicHermite1D g g' I) x = 0 := by
  rw [cubicHermite1D_eq_centeredCubic]
  split_ifs <;> exact iteratedDeriv_eq_zero_centeredCubic hk _ _ _ _ _ x

private lemma hasDerivAt_hermite_nodal_quartic (I : RealInterval) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - I.lo) ^ 2 * (s - I.hi) ^ 2)
      (centeredCubic 0 (-4 * I.rad ^ 2) 0 4 I.mid t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - I.lo) ^ 2) (2 * (t - I.lo) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const I.lo).pow 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - I.hi) ^ 2) (2 * (t - I.hi) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const I.hi).pow 2
  convert h1.fun_mul h2 using 1
  unfold centeredCubic; rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad]; ring

private lemma hermite_nodal_quartic_le {I : RealInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    (x - I.lo) ^ 2 * (x - I.hi) ^ 2 ≤ I.rad ^ 4 := by
  rw [show (x - I.lo) ^ 2 * (x - I.hi) ^ 2 = (I.rad ^ 2 - (x - I.mid) ^ 2) ^ 2 by
    rw [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad]; ring]
  nlinarith [sq_nonneg (x - I.mid), sq_sub_mid_le_sq_rad hx]

/-- Sharp Cauchy--Rolle uniform error bound for two-node cubic Hermite interpolation on any
`I : RealInterval`: `|g x - cubicHermite1D g (deriv g) I x| ≤ (1 / 24) * I.rad ^ 4 * M₄`. -/
theorem abs_sub_cubicHermite1D_le {g : ℝ → ℝ} {I : RealInterval} {Ω : Set ℝ} {M₄ : ℝ}
    (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω) (hg : ContDiffOn ℝ 4 g Ω)
    (hM₄_nonneg : 0 ≤ M₄) (hM₄ : ∀ ξ ∈ I.toSet, |iteratedDeriv 4 g ξ| ≤ M₄)
    {x : ℝ} (hx : x ∈ I.toSet) :
    |g x - cubicHermite1D g (deriv g) I x| ≤ (1 / 24) * I.rad ^ 4 * M₄ := by
  have hrhs_nonneg : 0 ≤ (1 / 24) * I.rad ^ 4 * M₄ :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg I.rad_nonneg 4)) hM₄_nonneg
  by_cases hnode : x = I.lo ∨ x = I.hi
  · rcases hnode with rfl | rfl <;>
      { simp only [cubicHermite1D_lo, cubicHermite1D_hi, sub_self, abs_zero]; exact hrhs_nonneg }
  · push Not at hnode; rcases hnode with ⟨hx_lo, hx_hi⟩
    have hx_mem : I.lo ≤ x ∧ x ≤ I.hi := (RealInterval.mem_def I x).mp ((I.mem_toSet_iff x).mp hx)
    have hlo_lt_x : I.lo < x := lt_of_le_of_ne hx_mem.1 (Ne.symm hx_lo)
    have hx_lt_hi : x < I.hi := lt_of_le_of_ne hx_mem.2 hx_hi
    have hr_pos : 0 < I.rad := by rw [RealInterval.rad_def]; linarith
    set w : ℝ → ℝ := fun t ↦ (t - I.lo) ^ 2 * (t - I.hi) ^ 2
    have hw_deriv : deriv w = centeredCubic 0 (-4 * I.rad ^ 2) 0 4 I.mid :=
      funext fun t ↦ (hasDerivAt_hermite_nodal_quartic I t).deriv
    have hwx_pos : 0 < w x := mul_pos
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_lo)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_hi))
    set H : ℝ → ℝ := cubicHermite1D g (deriv g) I
    set K : ℝ := (g x - H x) / w x
    set φ : ℝ → ℝ := fun t ↦ g t - (H t + K * w t)
    have hφ_x : φ x = 0 := by simp only [φ, K]; rw [div_mul_cancel₀ _ hwx_pos.ne']; ring
    have hw_cd : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n w := by unfold w; fun_prop
    have hφ_cd4 : ContDiffOn ℝ 4 φ Ω :=
      hg.sub ((contDiff_cubicHermite1D g (deriv g) I).add (contDiff_const.mul hw_cd)).contDiffOn
    have hφ_cd1 : ContDiffOn ℝ 1 φ Ω := hφ_cd4.of_le (by norm_num)
    obtain ⟨ξ₁, hξ₁, hdξ₁⟩ := rolle_on_open
      ((Set.Icc_subset_Icc_right hx_lt_hi.le).trans (I.toSet_def ▸ hsub))
      hφ_cd1 hlo_lt_x (by simp [φ, H, w]) hφ_x
    obtain ⟨ξ₂, hξ₂, hdξ₂⟩ := rolle_on_open
      ((Set.Icc_subset_Icc_left hlo_lt_x.le).trans (I.toSet_def ▸ hsub))
      hφ_cd1 hx_lt_hi hφ_x (by simp [φ, H, w])
    have hderiv_φ_on : ∀ t ∈ I.toSet,
        deriv φ t = deriv g t - (deriv H t + K * centeredCubic 0 (-4 * I.rad ^ 2) 0 4 I.mid t) := by
      intro t ht
      have hg_d := ((hg.contDiffAt (hΩ.mem_nhds (hsub ht))).differentiableAt (by simp)).hasDerivAt
      have hH_d := ((contDiff_cubicHermite1D g (deriv g) I (n := (1 : ℕ))).contDiffAt (x := t)
        |>.differentiableAt (by simp)).hasDerivAt
      exact (hg_d.sub (hH_d.add ((hasDerivAt_hermite_nodal_quartic I t).const_mul K))).deriv
    have hdφ_lo : deriv φ I.lo = 0 := by
      rw [hderiv_φ_on I.lo ((I.mem_toSet_iff I.lo).mpr I.mem_lo), deriv_cubicHermite1D_lo hr_pos]
      unfold centeredCubic; rw [I.lo_eq_mid_sub_rad]; ring
    have hdφ_hi : deriv φ I.hi = 0 := by
      rw [hderiv_φ_on I.hi ((I.mem_toSet_iff I.hi).mpr I.mem_hi), deriv_cubicHermite1D_hi hr_pos]
      unfold centeredCubic; rw [I.hi_eq_mid_add_rad]; ring
    obtain ⟨ζ, hζ, hφ4ζ⟩ := exists_iteratedDeriv_three_eq_zero_of_four_zeros hΩ
      (I.toSet_def ▸ hsub) (hφ_cd4.deriv_of_isOpen hΩ (by norm_num))
      hξ₁.1 (lt_trans hξ₁.2 hξ₂.1) hξ₂.2 hdφ_lo hdξ₁ hdξ₂ hdφ_hi
    have hζ_mem : ζ ∈ I.toSet := by rw [RealInterval.toSet_def]; exact ⟨hζ.1.le, hζ.2.le⟩
    have hg_at : ContDiffAt ℝ 4 g ζ := hg.contDiffAt (hΩ.mem_nhds (hsub hζ_mem))
    have hH_at : ContDiffAt ℝ 4 H ζ := (contDiff_cubicHermite1D g (deriv g) I).contDiffAt
    have hw_at : ContDiffAt ℝ 4 (fun t ↦ K * w t) ζ := (contDiff_const.mul hw_cd).contDiffAt
    have hw4 : iteratedDeriv 4 w ζ = 24 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hw_deriv,
        iteratedDeriv_three_centeredCubic]; ring
    have h4φ : iteratedDeriv 4 φ ζ = iteratedDeriv 4 g ζ - 24 * K := by
      change iteratedDeriv 4 (fun t ↦ g t - (H t + K * w t)) ζ = _
      rw [iteratedDeriv_fun_sub hg_at (hH_at.add hw_at), iteratedDeriv_fun_add hH_at hw_at,
        iteratedDeriv_cubicHermite1D_eq_zero le_rfl g (deriv g) I ζ,
        iteratedDeriv_const_mul_field, hw4]; ring
    have herr : g x - H x = (iteratedDeriv 4 g ζ / 24) * w x := by
      have h4φ_zero : iteratedDeriv 4 φ ζ = 0 := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ']; exact hφ4ζ
      have hmul : K * w x = g x - H x := div_mul_cancel₀ _ hwx_pos.ne'
      rw [← hmul, show K = iteratedDeriv 4 g ζ / 24 by linarith [h4φ, h4φ_zero]]
    rw [herr, abs_mul, abs_div, show |(24 : ℝ)| = 24 by norm_num, abs_of_pos hwx_pos]
    exact (mul_le_mul (div_le_div_of_nonneg_right (hM₄ ζ hζ_mem) (by norm_num))
      (hermite_nodal_quartic_le hx) hwx_pos.le
      (div_nonneg hM₄_nonneg (by norm_num))).trans_eq (by ring)

/-- Explicit width-scaled derivative error constant for `cubicHermite1D`: `1 / 384`, `3 / 4`,
`11 / 6`, `3`. -/
def cubicHermiteDerivConst (k : ℕ) : ℝ :=
  if k = 0 then 1 / 384 else if k = 1 then 3 / 4 else if k = 2 then 11 / 6 else 3

theorem cubicHermiteDerivConst_def (k : ℕ) : cubicHermiteDerivConst k =
    if k = 0 then 1 / 384 else if k = 1 then 3 / 4 else if k = 2 then 11 / 6 else 3 := by rfl

/-- Strict positivity of `cubicHermiteDerivConst k` for every `k : ℕ`. -/
theorem cubicHermiteDerivConst_pos (k : ℕ) : 0 < cubicHermiteDerivConst k := by
  unfold cubicHermiteDerivConst; split_ifs <;> norm_num

/-- Width-scaled `k`-th derivative error bound (`k ≤ 3`, `0 < I.rad`) for `cubicHermite1D`. -/
theorem abs_iteratedDeriv_sub_cubicHermite1D_le {k : ℕ} (hk : k ≤ 3) {I : RealInterval}
    (hr : 0 < I.rad) {g : ℝ → ℝ} {Ω : Set ℝ} {M₄ : ℝ} (hΩ : IsOpen Ω) (hsub : I.toSet ⊆ Ω)
    (hg : ContDiffOn ℝ 4 g Ω) (hM₄_nonneg : 0 ≤ M₄)
    (hM₄ : ∀ ξ ∈ I.toSet, |iteratedDeriv 4 g ξ| ≤ M₄) {x : ℝ} (hx : x ∈ I.toSet) :
    |iteratedDeriv k g x - iteratedDeriv k (cubicHermite1D g (deriv g) I) x| ≤
      cubicHermiteDerivConst k * I.wid ^ (4 - k) * M₄ := by
  have hw_eq : I.wid = 2 * I.rad := I.wid_eq_two_mul_rad
  have hw_pos : 0 < I.wid := by linarith
  rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk_pos
  · subst h0; simp only [iteratedDeriv_zero, cubicHermiteDerivConst, ↓reduceIte, Nat.sub_zero]
    exact (abs_sub_cubicHermite1D_le hΩ hsub hg hM₄_nonneg hM₄ hx).trans_eq (by rw [hw_eq]; ring)
  · set T₃ : ℝ → ℝ := centeredCubic (g x) (deriv g x)
      (iteratedDeriv 2 g x / 2) (iteratedDeriv 3 g x / 6) x
    set R : ℝ → ℝ := fun t ↦ g t - T₃ t; set R' : ℝ → ℝ := fun t ↦ deriv g t - deriv T₃ t
    have hHR_eq : cubicHermite1D R R' I = fun t ↦ cubicHermite1D g (deriv g) I t - T₃ t := by
      ext t; dsimp [R, R']; rw [cubicHermite1D_sub, cubicHermite1D_centeredCubic_eq hr]
    set c₁ := 3 * (R I.hi - R I.lo) / (4 * I.rad) - (R' I.hi + R' I.lo) / 4
    set c₂ := (R' I.hi - R' I.lo) / (4 * I.rad)
    set c₃ := -(R I.hi - R I.lo) / (4 * I.rad ^ 3) + (R' I.hi + R' I.lo) / (4 * I.rad ^ 2)
    have hHR_cd : cubicHermite1D R R' I = centeredCubic
        ((R I.hi + R I.lo) / 2 - (I.rad / 4) * (R' I.hi - R' I.lo)) c₁ c₂ c₃ I.mid := by
      rw [cubicHermite1D_eq_centeredCubic]; simp only [hr.ne', ↓reduceIte]; rfl
    have hlo_mem : I.lo ∈ I.toSet := (I.mem_toSet_iff I.lo).mpr I.mem_lo
    have hhi_mem : I.hi ∈ I.toSet := (I.mem_toSet_iff I.hi).mpr I.mem_hi
    have hR_lo := abs_taylor_three_wid_le hΩ hsub hg hM₄_nonneg hM₄ hx hlo_mem
    have hR_hi := abs_taylor_three_wid_le hΩ hsub hg hM₄_nonneg hM₄ hx hhi_mem
    have hR_diff : |R I.hi - R I.lo| ≤ (M₄ / 12) * I.wid ^ 4 := by
      dsimp [R, T₃]; linarith [abs_sub (R I.hi) (R I.lo), hR_hi, hR_lo]
    have hg' : ContDiffOn ℝ 3 (deriv g) Ω := hg.deriv_of_isOpen hΩ (by norm_num)
    have hM₄_g' : ∀ ξ ∈ I.toSet, |iteratedDeriv 3 (deriv g) ξ| ≤ M₄ := fun ξ hξ ↦ by
      rw [← iteratedDeriv_succ']; exact hM₄ ξ hξ
    have hdT₃ : deriv T₃ = centeredCubic (deriv g x) (deriv (deriv g) x)
        (iteratedDeriv 2 (deriv g) x / 2) 0 x := by
      rw [deriv_centeredCubic, show iteratedDeriv 2 g x = deriv (deriv g) x by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one],
        show iteratedDeriv 3 g x = iteratedDeriv 2 (deriv g) x by
          rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ']]
      ext t; unfold centeredCubic; ring
    have hR'_lo : |R' I.lo| ≤ (M₄ / 6) * I.wid ^ 3 := by
      dsimp [R']; rw [hdT₃]; exact abs_taylor_two_wid_le hΩ hsub hg' hM₄_nonneg hM₄_g' hx hlo_mem
    have hR'_hi : |R' I.hi| ≤ (M₄ / 6) * I.wid ^ 3 := by
      dsimp [R']; rw [hdT₃]; exact abs_taylor_two_wid_le hΩ hsub hg' hM₄_nonneg hM₄_g' hx hhi_mem
    have hR'_diff : |R' I.hi - R' I.lo| ≤ (M₄ / 3) * I.wid ^ 3 := by
      linarith [abs_sub (R' I.hi) (R' I.lo), hR'_hi, hR'_lo]
    have hR'_sum : |R' I.hi + R' I.lo| ≤ (M₄ / 3) * I.wid ^ 3 := by
      linarith [abs_add_le (R' I.hi) (R' I.lo), hR'_hi, hR'_lo]
    have hu : |x - I.mid| ≤ I.wid / 2 := by
      linarith [RealInterval.abs_sub_mid_le_rad ((I.mem_toSet_iff x).mp hx)]
    have hc₃_bound : |6 * c₃| ≤ 3 * I.wid * M₄ := by
      rw [show 6 * c₃ = (-12 * (R I.hi - R I.lo) + 6 * (R' I.hi + R' I.lo) * I.wid) / I.wid ^ 3 by
        dsimp [c₃]; rw [hw_eq]; field_simp [hr.ne']; ring]
      refine abs_div_le_of_pos (pow_pos hw_pos 3) ((abs_add_le _ _).trans ?_)
      rw [abs_mul, show |(-12 : ℝ)| = 12 by norm_num, abs_mul, abs_mul,
        show |(6 : ℝ)| = 6 by norm_num, abs_of_pos hw_pos]; nlinarith [hR_diff, hR'_sum]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rw [abs_iteratedDeriv_err_eq (contDiff_cubicHermite1D g (deriv g) I) hHR_eq (Or.inl rfl),
        iteratedDeriv_one, hHR_cd, deriv_centeredCubic, show centeredCubic c₁ (2 * c₂) (3 * c₃) 0
          I.mid x = (3 * (R I.hi - R I.lo) / (2 * I.wid) - (R' I.hi + R' I.lo) / 4) +
          ((R' I.hi - R' I.lo) / I.wid) * (x - I.mid) + ((6 * c₃) / 2) * (x - I.mid) ^ 2 by
            unfold centeredCubic; dsimp [c₁, c₂, c₃]; rw [hw_eq]; field_simp [hr.ne']; ring]
      simp only [cubicHermiteDerivConst, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show 4 - 1 = 3 from rfl]
      have ha : |3 * (R I.hi - R I.lo) / (2 * I.wid)| ≤ (1 / 8) * I.wid ^ 3 * M₄ :=
        abs_div_le_of_pos (by linarith)
          (by rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]; nlinarith [hR_diff])
      have hb : |(R' I.hi + R' I.lo) / 4| ≤ (1 / 12) * I.wid ^ 3 * M₄ :=
        abs_div_le_of_pos (by norm_num) (by linarith [hR'_sum])
      have ht1 : |3 * (R I.hi - R I.lo) / (2 * I.wid) - (R' I.hi + R' I.lo) / 4| ≤
          (5 / 24) * I.wid ^ 3 * M₄ := (abs_sub _ _).trans (by linarith)
      have ht2 : |((R' I.hi - R' I.lo) / I.wid) * (x - I.mid)| ≤ (1 / 6) * I.wid ^ 3 * M₄ :=
        (abs_div_mul_le hR'_diff hu hw_pos (mul_nonneg (div_nonneg hM₄_nonneg (by norm_num))
          (pow_nonneg hw_pos.le 3))).trans_eq (by field_simp [hw_pos.ne']; ring)
      have hu2 : |(x - I.mid) ^ 2| ≤ (I.wid / 2) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have ht3 : |((6 * c₃) / 2) * (x - I.mid) ^ 2| ≤ (3 / 8) * I.wid ^ 3 * M₄ :=
        (abs_div_mul_le (d := 2) hc₃_bound hu2 (by norm_num)
          (mul_nonneg (mul_nonneg (by norm_num) hw_pos.le) hM₄_nonneg)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans (by linarith))
    · rw [abs_iteratedDeriv_err_eq (contDiff_cubicHermite1D g (deriv g) I) hHR_eq
          (Or.inr (Or.inl rfl)), hHR_cd, iteratedDeriv_two_centeredCubic,
        show centeredCubic (2 * c₂) (6 * c₃) 0 0 I.mid x =
          (R' I.hi - R' I.lo) / I.wid + (6 * c₃) * (x - I.mid) by
            unfold centeredCubic; dsimp [c₂, c₃]; rw [hw_eq]; field_simp [hr.ne']; ring]
      simp only [cubicHermiteDerivConst, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show 4 - 2 = 2 from rfl]
      have ht1 : |(R' I.hi - R' I.lo) / I.wid| ≤ (1 / 3) * I.wid ^ 2 * M₄ :=
        abs_div_le_of_pos hw_pos (by nlinarith [hR'_diff])
      have ht2 : |(6 * c₃) * (x - I.mid)| ≤ (3 / 2) * I.wid ^ 2 * M₄ := by
        rw [abs_mul]; exact (mul_le_mul hc₃_bound hu (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hw_pos.le) hM₄_nonneg)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_iteratedDeriv_err_eq (contDiff_cubicHermite1D g (deriv g) I) hHR_eq
          (Or.inr (Or.inr ⟨rfl, rfl⟩)), hHR_cd, iteratedDeriv_three_centeredCubic]
      simp only [cubicHermiteDerivConst, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        show 4 - 3 = 1 from rfl, pow_one]
      exact hc₃_bound

/-! ### Part 3: Sharpness witnesses on `RealInterval.unitInterval` -/

/-- Sharpness of `abs_sub_quadLagrange1D_le` on `unitInterval = [-1, 1]` for `g(t) = t ^ 3` at
`x = 1 / Real.sqrt 3`. -/
theorem quadLagrange1D_sharp_unitInterval :
    |(1 / Real.sqrt 3) ^ 3 -
        quadLagrange1D (fun t ↦ t ^ 3) RealInterval.unitInterval (1 / Real.sqrt 3)| =
      (Real.sqrt 3 / 27) * 1 ^ 3 * 6 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold quadLagrange1D; rw [RealInterval.rad_unitInterval, RealInterval.mid_unitInterval,
    RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]; simp only [one_ne_zero, ↓reduceIte]
  have hval : (1 / Real.sqrt 3) ^ 3 -
      ((0 : ℝ) ^ 3 + ((1 ^ 3 - (-1) ^ 3) / (2 * 1)) * (1 / Real.sqrt 3 - 0) +
        ((1 ^ 3 - 2 * 0 ^ 3 + (-1) ^ 3) / (2 * 1 ^ 2)) * (1 / Real.sqrt 3 - 0) ^ 2) =
      -(2 * Real.sqrt 3 / 9) := by
    field_simp [hs3_pos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hval, abs_neg, abs_of_pos (div_pos (mul_pos (by norm_num) hs3_pos) (by norm_num))]; ring

/-- Sharpness of `abs_sub_cubicHermite1D_le` on `unitInterval = [-1, 1]` for `g(t) = t ^ 4` at
`x = 0`. -/
theorem cubicHermite1D_sharp_unitInterval :
    |(0 : ℝ) ^ 4 -
        cubicHermite1D (fun t ↦ t ^ 4) (fun t ↦ 4 * t ^ 3) RealInterval.unitInterval 0| =
      (1 / 24) * 1 ^ 4 * 24 := by
  unfold cubicHermite1D; rw [RealInterval.rad_unitInterval, RealInterval.mid_unitInterval,
    RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]
  simp only [one_ne_zero, ↓reduceIte]; norm_num

end
end NumericalAnalysis
