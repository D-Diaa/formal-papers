module

public import PaperLib.NumberTheory.EpsteinZeta.PlanarThetaHorizontal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Vertical Monotonicity and Montgomery's Minimal Theta Theorem

This module proves vertical strict monotonicity along the rhombic boundary `x = 1 / 2` of the
modular half fundamental domain and completes H. L. Montgomery's minimal theta theorem (1988) for
unit-covolume planar Euclidean lattices under standard Lean axioms:

1. **Vertical strict monotonicity on `[Real.sqrt 3 / 2, 1]`**: grouping the `ℤ × ℤ` lattice theta
   series at `x = 1 / 2` into `C₃`-orbits of `(m, n) ↦ (-m - n, m)` and certifying positivity of
   each finite 3-term orbit derivative via a bivariate Bernstein polynomial decomposition shows that
   `y ↦ latticeTheta (planarParamLattice (1 / 2) y) t` is strictly increasing on
   `[Real.sqrt 3 / 2, 1]` for all `1 ≤ t`.
2. **Vertical strict monotonicity on `[1, ∞)`**: combining direct coordinate-series differentiation
   for `(2 / 3) * y ≤ t` with partial Poisson differentiation in the first coordinate for
   `(3 / 2) * t ≤ y` shows strict increase on `[1, ∞)` for `1 ≤ t`, and planar theta inversion
   `latticeTheta_planar_inv` extends vertical strict monotonicity to all `0 < t`.
3. **Global minimality and isometric rigidity**: combining Gauss reduction to
   `halfFundamentalDomain`, horizontal strict decrease
   `strictAntiOn_latticeTheta_planarParamLattice_fst`, and vertical strict increase
   `strictMonoOn_latticeTheta_planarParamLattice_snd` proves
   `latticeTheta unitTriangularLattice t ≤ latticeTheta L t` for every unit-covolume planar lattice
   `L` and `0 < t`, with equality only when `IsIsometric L unitTriangularLattice`.

## Main declarations

* `ZLattice.strictMonoOn_latticeTheta_planarParamLattice_snd`: for `0 < t`,
  `y ↦ latticeTheta (planarParamLattice (1 / 2) y) t` is strictly monotone on
  `Set.Ici (Real.sqrt 3 / 2)`.
* `ZLattice.latticeTheta_unitTriangularLattice_le`: Montgomery's minimal theta inequality and
  isometric rigidity on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.
-/

public section

open Filter MeasureTheory Module Submodule Topology
open scoped Pointwise Real RealInnerProductSpace

namespace ZLattice

open PaperLib.ZLattice

/-! ### Elementary exponential and Gaussian tail bounds -/

section ElementaryBounds

private lemma one_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one, zero_add] at h
  linarith

private lemma exp_neg_three_fourths_le : Real.exp (-(3 / 4 : ℝ)) ≤ 32 / 65 := by
  have h1 : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := one_add_sq_div_two_le_exp (x := 3 / 4) (by norm_num)
    linarith
  rw [Real.exp_neg, show (32 / 65 : ℝ) = (65 / 32 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h1

private lemma exp_neg_three_halves_le : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
  have h1 : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := one_add_sq_div_two_le_exp (x := 3 / 4) (by norm_num)
    linarith
  have h2 : (65 / 32 : ℝ) ^ 2 ≤ Real.exp (3 / 2) := by
    calc (65 / 32 : ℝ) ^ 2 ≤ (Real.exp (3 / 4)) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp (3 / 2) := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (4 : ℝ) ≤ Real.exp (3 / 2) := le_trans (by norm_num) h2
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h4

private lemma exp_neg_nine_fourths_lt : Real.exp (-(9 / 4 : ℝ)) < 1 / 8 := by
  have h1 : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := one_add_sq_div_two_le_exp (x := 3 / 4) (by norm_num)
    linarith
  have h3 : (65 / 32 : ℝ) ^ 3 ≤ Real.exp (9 / 4) := by
    calc (65 / 32 : ℝ) ^ 3 ≤ (Real.exp (3 / 4)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = Real.exp (9 / 4) := by rw [← Real.exp_nat_mul]; norm_num
  have hgt8 : (8 : ℝ) < Real.exp (9 / 4) := lt_of_lt_of_le (by norm_num) h3
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hgt8

private lemma exp_neg_two_le : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have h := one_add_sq_div_two_le_exp (x := 2) (by norm_num)
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h5

private lemma exp_neg_three_le : Real.exp (-3 : ℝ) ≤ 1 / 16 := by
  have h1 : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := one_add_sq_div_two_le_exp (x := 3 / 4) (by norm_num)
    linarith
  have h4 : (65 / 32 : ℝ) ^ 4 ≤ Real.exp 3 := by
    calc (65 / 32 : ℝ) ^ 4 ≤ (Real.exp (3 / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hge16 : (16 : ℝ) ≤ Real.exp 3 := le_trans (by norm_num) h4
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hge16

private lemma summable_exp_int_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ k * Real.exp (-c * (m : ℝ) ^ 2) := by
  have hc' : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hc' k).congr fun m ↦ ?_
  rw [Int.cast_abs]
  congr 2
  field_simp [Real.pi_ne_zero]
  ring

private lemma nat_add_three_sq_le (j : ℕ) :
    ((j + 3 : ℕ) : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hstep : ((j + 4 : ℕ) : ℝ) ^ 2 ≤ 2 * ((j + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc ((j + 1 + 3 : ℕ) : ℝ) ^ 2
        = ((j + 4 : ℕ) : ℝ) ^ 2 := by ring_nf
      _ ≤ 2 * ((j + 3 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 2 * (9 * (2 : ℝ) ^ j) := by linarith
      _ = 9 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

private lemma nat_sq_exp_tail_le {c : ℝ} (hc : 3 / 4 ≤ c) :
    Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) ∧
      ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤ 3 / 5 := by
  let f : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))
  let g : ℕ → ℝ := fun j ↦
    if j = 0 then 4 * Real.exp (-(9 / 4 : ℝ)) else 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ (j - 1)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable fun j : ℕ ↦ 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact hgeom.congr fun j ↦ by simp [g]
  have hfg (j : ℕ) : f j ≤ g j := by
    rcases j with _ | j
    · simp only [f, g, ↓reduceIte, Nat.zero_add, Nat.cast_ofNat]
      have h1 : ((2 : ℝ) ^ 2 : ℝ) = 4 := by norm_num
      rw [h1]; gcongr; linarith
    · simp only [f, g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        add_tsub_cancel_right]
      have hj_eq : j + 1 + 2 = j + 3 := by omega
      rw [hj_eq]
      have hsq_lb : 4 * ((j + 2 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 - 1 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hexp_le : Real.exp (-c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1)) ≤ (1 / 16 : ℝ) ^ (j + 2) := by
        have hc_lb : (3 : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1) := by
          calc (3 : ℝ) * ((j + 2 : ℕ) : ℝ)
              = (3 / 4 : ℝ) * (4 * ((j + 2 : ℕ) : ℝ)) := by ring
            _ ≤ c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1) :=
                mul_le_mul hc hsq_lb (by positivity) (by linarith)
        calc Real.exp (-c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1))
            ≤ Real.exp (-((j + 2 : ℕ) * (3 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-3 : ℝ)) ^ (j + 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 16 : ℝ) ^ (j + 2) :=
                pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le (j + 2)
      calc ((j + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1))
          ≤ (9 * (2 : ℝ) ^ j) * (1 / 16 : ℝ) ^ (j + 2) :=
            mul_le_mul (nat_add_three_sq_le j) hexp_le (Real.exp_pos _).le (by positivity)
        _ = 9 * (1 / 16 : ℝ) ^ 2 * ((2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) := by rw [pow_add]; ring
        _ = 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [f]; positivity) hfg hg_sum
  refine ⟨hf_sum, (hf_sum.tsum_le_tsum hfg hg_sum).trans ?_⟩
  rw [hg_sum.tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, g (j + 1)) = 9 * (1 / 16 : ℝ) ^ 2 * ∑' j : ℕ, (1 / 8 : ℝ) ^ j := by
    rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by simp [g]
  rw [hshift, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp [g]; linarith [exp_neg_nine_fourths_lt]

private lemma tsum_exp_neg_sq_le {c q : ℝ} (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hec : Real.exp (-c) ≤ q) :
    (∑' m : ℤ, Real.exp (-c * (m : ℝ) ^ 2)) ≤ 1 + 2 * q / (1 - q) := by
  let termZ : ℤ → ℝ := fun m ↦ Real.exp (-c * (m : ℝ) ^ 2)
  have hsum : Summable termZ :=
    (summable_exp_int_sq (c := c) hc 0).congr fun m ↦ by simp [termZ]
  have hhs := hsum.hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hhs
  have htZ0 : termZ 0 = 1 := by simp [termZ]
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero, htZ0] at hhs
  have hpair (n : ℕ) :
      termZ ↑(n + 1) + termZ (-↑(n + 1)) =
        2 * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp [termZ]; push_cast; rw [neg_sq]; ring
  simp_rw [hpair] at hhs
  have hts := hhs.tsum_eq
  rw [tsum_mul_left] at hts
  have hdecomp : (∑' m : ℤ, Real.exp (-c * (m : ℝ) ^ 2)) =
      1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp [termZ] at hts; linarith
  have hnat_sum : Summable fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (hsum.comp_injective fun a b h ↦ Nat.succ.inj (Int.ofNat_inj.mp h)).congr fun n ↦ by
      dsimp [termZ]; push_cast; rfl
  have hgeom : Summable fun n : ℕ ↦ q * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hle_geom (n : ℕ) : Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ q * q ^ n := by
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    calc Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
        ≤ Real.exp (-c * ((n + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (-c)) ^ (n + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ q ^ (n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hec (n + 1)
      _ = q * q ^ n := by rw [pow_succ']
  have htsum_le : (∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤ q / (1 - q) := by
    refine (hnat_sum.tsum_le_tsum hle_geom hgeom).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rw [hdecomp, mul_div_assoc]
  linarith

end ElementaryBounds

/-! ### Part A: Vertical strict monotonicity on `[Real.sqrt 3 / 2, 1]` via `C₃` orbits -/

section VerticalCompact

private def hexOrbitEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1 - p.2, p.1)
  invFun p := (p.2, -p.1 - p.2)
  left_inv := fun ⟨_, _⟩ ↦ by
    apply Prod.ext
    · rfl
    · dsimp; omega
  right_inv := fun ⟨_, _⟩ ↦ by
    apply Prod.ext
    · dsimp; omega
    · rfl

private def hexNormSq (p : ℤ × ℤ) : ℝ :=
  (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2

private lemma hexNormSq_hexOrbitEquiv (p : ℤ × ℤ) :
    hexNormSq (hexOrbitEquiv p) = hexNormSq p := by
  dsimp [hexNormSq, hexOrbitEquiv]
  push_cast; ring

private lemma half_shift_sq_eq_hexNormSq (p : ℤ × ℤ) :
    ((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2 = hexNormSq p - (3 / 4) * (p.2 : ℝ) ^ 2 := by
  dsimp [hexNormSq]; ring

private lemma sort_nonneg_pair {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ 1 ≤ b ∧
      (u : ℝ) ^ 2 + (u : ℝ) * (v : ℝ) + (v : ℝ) ^ 2 = a ^ 2 + a * b + b ^ 2 ∧
      ∀ Φ : ℝ → ℝ,
        Φ ((u : ℝ) ^ 2) + Φ ((v : ℝ) ^ 2) + Φ (((u + v : ℤ) : ℝ) ^ 2) =
          Φ (a ^ 2) + Φ (b ^ 2) + Φ ((a + b) ^ 2) := by
  rcases le_total u v with hle | hle
  · have hv1 : 1 ≤ v := by omega
    refine ⟨(u : ℝ), (v : ℝ), by exact_mod_cast hu, by exact_mod_cast hle,
      by exact_mod_cast hv1, rfl, fun Φ ↦ ?_⟩
    push_cast; ring
  · have hu1 : 1 ≤ u := by omega
    refine ⟨(v : ℝ), (u : ℝ), by exact_mod_cast hv, by exact_mod_cast hle,
      by exact_mod_cast hu1, by ring, fun Φ ↦ ?_⟩
    rw [show ((u + v : ℤ) : ℝ) = (v : ℝ) + (u : ℝ) by push_cast; ring]
    ring

private lemma exists_nonneg_orbit_rep {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ 1 ≤ b ∧
      hexNormSq p = a ^ 2 + a * b + b ^ 2 ∧
      ∀ Φ : ℝ → ℝ,
        Φ ((p.2 : ℝ) ^ 2) + Φ (((hexOrbitEquiv p).2 : ℝ) ^ 2) +
            Φ (((hexOrbitEquiv (hexOrbitEquiv p)).2 : ℝ) ^ 2) =
          Φ (a ^ 2) + Φ (b ^ 2) + Φ ((a + b) ^ 2) := by
  rcases p with ⟨m, n⟩
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
  have horb2 : (hexOrbitEquiv (hexOrbitEquiv (m, n))).2 = -m - n := rfl
  dsimp only [hexNormSq]
  rw [show (hexOrbitEquiv (m, n)).2 = m from rfl, horb2]
  rcases le_or_gt 0 m with hm | hm
  · rcases le_or_gt 0 n with hn | hn
    · obtain ⟨a, b, ha, hab, hb1, hq, hΦ⟩ := sort_nonneg_pair hn hm hmn.symm
      refine ⟨a, b, ha, hab, hb1, by linarith, fun Φ ↦ ?_⟩
      rw [show ((-m - n : ℤ) : ℝ) ^ 2 = ((n + m : ℤ) : ℝ) ^ 2 by push_cast; ring]
      exact hΦ Φ
    · rcases le_or_gt 0 (m + n) with hsum | hsum
      · obtain ⟨a, b, ha, hab, hb1, hq, hΦ⟩ :=
          sort_nonneg_pair (u := -n) (v := m + n) (by omega) (by omega) (by omega)
        refine ⟨a, b, ha, hab, hb1, by rw [← hq]; push_cast; ring, fun Φ ↦ ?_⟩
        rw [← hΦ Φ]
        have h1 : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
        have h2 : ((m + n : ℤ) : ℝ) ^ 2 = ((-m - n : ℤ) : ℝ) ^ 2 := by push_cast; ring
        have h3 : ((-n + (m + n) : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by push_cast; ring
        rw [h1, h2, h3]; ring
      · obtain ⟨a, b, ha, hab, hb1, hq, hΦ⟩ :=
          sort_nonneg_pair (u := m) (v := -m - n) hm (by omega) (by omega)
        refine ⟨a, b, ha, hab, hb1, by rw [← hq]; push_cast; ring, fun Φ ↦ ?_⟩
        rw [← hΦ Φ]
        have h3 : ((m + (-m - n) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
        rw [h3]; ring
  · rcases le_or_gt 0 n with hn | hn
    · rcases le_or_gt 0 (m + n) with hsum | hsum
      · obtain ⟨a, b, ha, hab, hb1, hq, hΦ⟩ :=
          sort_nonneg_pair (u := -m) (v := m + n) (by omega) (by omega) (by omega)
        refine ⟨a, b, ha, hab, hb1, by rw [← hq]; push_cast; ring, fun Φ ↦ ?_⟩
        rw [← hΦ Φ]
        have h1 : ((-m : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by push_cast; ring
        have h2 : ((m + n : ℤ) : ℝ) ^ 2 = ((-m - n : ℤ) : ℝ) ^ 2 := by push_cast; ring
        have h3 : ((-m + (m + n) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
        rw [h1, h2, h3]; ring
      · obtain ⟨a, b, ha, hab, hb1, hq, hΦ⟩ :=
          sort_nonneg_pair (u := n) (v := -m - n) hn (by omega) (by omega)
        refine ⟨a, b, ha, hab, hb1, by rw [← hq]; push_cast; ring, fun Φ ↦ ?_⟩
        rw [← hΦ Φ]
        have h3 : ((n + (-m - n) : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by push_cast; ring
        rw [h3]; ring
    · obtain ⟨a, b, ha, hab, hb1, hq, hΦ⟩ :=
        sort_nonneg_pair (u := -n) (v := -m) (by omega) (by omega) (by omega)
      refine ⟨a, b, ha, hab, hb1, by rw [← hq]; push_cast; ring, fun Φ ↦ ?_⟩
      rw [← hΦ Φ]
      have h1 : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
      have h2 : ((-m : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by push_cast; ring
      have h3 : ((-n + -m : ℤ) : ℝ) ^ 2 = ((-m - n : ℤ) : ℝ) ^ 2 := by push_cast; ring
      rw [h1, h2, h3]

private lemma bernstein_hex_orbit_u0_pos {s w : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1) :
    let u₀ : ℝ := (3 / 4) * w
    let B₁ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w) * s ^ 2
    let B₂ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w)
    let B₃ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w) * (1 + s) ^ 2
    0 < B₁ + B₂ * Real.exp (-(1 - s ^ 2) * u₀) + B₃ * Real.exp (-(1 + 2 * s) * u₀) := by
  intro u₀ B₁ B₂ B₃
  have hs_sub : 0 ≤ 1 - s := by linarith
  have hw_sub : 0 ≤ 1 - w := by linarith
  have hs2_sub : 0 ≤ 1 - s ^ 2 := by nlinarith
  let a : ℝ := (1 - s ^ 2) * u₀
  let b : ℝ := (1 + 2 * s) * u₀
  have ha_nn : 0 ≤ a := by dsimp [a, u₀]; positivity
  have hb_nn : 0 ≤ b := by dsimp [b, u₀]; positivity
  have hexp_a_lb : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have hexp_a_ub : Real.exp (-a) ≤ (1 + a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp a])
  have hexp_b_ub : Real.exp (-b) ≤ (1 + b)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp b])
  have hB2_split : B₂ = 4 * s * (1 + s) - (2 + w) := by dsimp [B₂]; ring
  have hB3_neg : B₃ ≤ 0 := by
    have : B₃ = -(2 + 8 * s + 2 * s ^ 2 + w * (1 + s) ^ 2) := by dsimp [B₃]; ring
    rw [this]; nlinarith [sq_nonneg (1 + s)]
  have hrat_lb : B₁ + 4 * s * (1 + s) * (1 - a) - (2 + w) * (1 + a)⁻¹ + B₃ * (1 + b)⁻¹ ≤
      B₁ + B₂ * Real.exp (-a) + B₃ * Real.exp (-b) := by
    have hP2 : 4 * s * (1 + s) * (1 - a) ≤ 4 * s * (1 + s) * Real.exp (-a) :=
      mul_le_mul_of_nonneg_left hexp_a_lb (by positivity)
    have hN2 : (2 + w) * Real.exp (-a) ≤ (2 + w) * (1 + a)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_a_ub (by positivity)
    have hB3 : B₃ * (1 + b)⁻¹ ≤ B₃ * Real.exp (-b) :=
      mul_le_mul_of_nonpos_left hexp_b_ub hB3_neg
    rw [hB2_split, sub_mul]
    linarith
  have ha1_pos : 0 < 1 + a := by linarith
  have hb1_pos : 0 < 1 + b := by linarith
  let Da : ℝ := 4 + 3 * w * (1 - s ^ 2)
  let Db : ℝ := 4 + 3 * w * (1 + 2 * s)
  have hDa_eq : Da = 4 * (1 + a) := by dsimp [Da, a, u₀]; ring
  have hDb_eq : Db = 4 * (1 + b) := by dsimp [Db, b, u₀]; ring
  have hDa_pos : 0 < Da := by linarith
  have hDb_pos : 0 < Db := by linarith
  have hnum_id : 4 * Da * Db *
      (B₁ + 4 * s * (1 + s) * (1 - a) - (2 + w) * (1 + a)⁻¹ + B₃ * (1 + b)⁻¹) =
      w * (64 +
        48 * (1 - s) ^ 7 * w * (1 - w) + 48 * (1 - s) ^ 7 * w ^ 2 +
        256 * s * (1 - s) ^ 6 * (1 - w) ^ 2 + 944 * s * (1 - s) ^ 6 * w * (1 - w) +
        580 * s * (1 - s) ^ 6 * w ^ 2 + 1984 * s ^ 2 * (1 - s) ^ 5 * (1 - w) ^ 2 +
        5384 * s ^ 2 * (1 - s) ^ 5 * w * (1 - w) + 2392 * s ^ 2 * (1 - s) ^ 5 * w ^ 2 +
        6464 * s ^ 3 * (1 - s) ^ 4 * (1 - w) ^ 2 + 14920 * s ^ 3 * (1 - s) ^ 4 * w * (1 - w) +
        4964 * s ^ 3 * (1 - s) ^ 4 * w ^ 2 + 11328 * s ^ 4 * (1 - s) ^ 3 * (1 - w) ^ 2 +
        23592 * s ^ 4 * (1 - s) ^ 3 * w * (1 - w) + 6900 * s ^ 4 * (1 - s) ^ 3 * w ^ 2 +
        11200 * s ^ 5 * (1 - s) ^ 2 * (1 - w) ^ 2 + 21944 * s ^ 5 * (1 - s) ^ 2 * w * (1 - w) +
        7540 * s ^ 5 * (1 - s) ^ 2 * w ^ 2 + 5888 * s ^ 6 * (1 - s) * (1 - w) ^ 2 +
        11056 * s ^ 6 * (1 - s) * w * (1 - w) + 4952 * s ^ 6 * (1 - s) * w ^ 2 +
        1280 * s ^ 7 * (1 - w) ^ 2 + 2272 * s ^ 7 * w * (1 - w) + 992 * s ^ 7 * w ^ 2) := by
    rw [hDa_eq, hDb_eq]
    dsimp [B₁, B₃, a, b, u₀]
    field_simp [ha1_pos.ne', hb1_pos.ne']
    ring
  have hnum_pos : 0 < 4 * Da * Db *
      (B₁ + 4 * s * (1 + s) * (1 - a) - (2 + w) * (1 + a)⁻¹ + B₃ * (1 + b)⁻¹) := by
    rw [hnum_id]
    positivity
  have hrat_pos : 0 < B₁ + 4 * s * (1 + s) * (1 - a) - (2 + w) * (1 + a)⁻¹ + B₃ * (1 + b)⁻¹ :=
    pos_of_mul_pos_right hnum_pos (by positivity)
  rw [show -(1 - s ^ 2) * u₀ = -a by dsimp [a]; ring,
    show -(1 + 2 * s) * u₀ = -b by dsimp [b]; ring]
  exact lt_of_lt_of_le hrat_pos hrat_lb

private lemma bernstein_hex_orbit_delta_pos {s w Δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hΔ : (3 / 4) * w ≤ Δ) :
    let B₁ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w) * s ^ 2
    let B₂ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w)
    let B₃ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w) * (1 + s) ^ 2
    0 < B₁ + B₂ * Real.exp (-(1 - s ^ 2) * Δ) + B₃ * Real.exp (-(1 + 2 * s) * Δ) := by
  intro B₁ B₂ B₃
  let u₀ : ℝ := (3 / 4) * w
  have hu0_pos := bernstein_hex_orbit_u0_pos hs0 hs1 hw0 hw1
  dsimp only at hu0_pos
  let α₁ : ℝ := 1 - s ^ 2
  let β₁ : ℝ := 1 + 2 * s
  have hα_nn : 0 ≤ α₁ := by dsimp [α₁]; nlinarith
  have hαβ : α₁ ≤ β₁ := by dsimp [α₁, β₁]; nlinarith
  let r₁ : ℝ := Real.exp (-α₁ * (Δ - u₀))
  let r₂ : ℝ := Real.exp (-β₁ * (Δ - u₀))
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  have hr₁_le_one : r₁ ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ α₁ * (Δ - u₀) := mul_nonneg hα_nn (by dsimp [u₀]; linarith)
    linarith
  have hr₂_le_r₁ : r₂ ≤ r₁ := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : 0 ≤ Δ - u₀ := by dsimp [u₀]; linarith
    nlinarith
  have hexp1 : Real.exp (-α₁ * Δ) = r₁ * Real.exp (-α₁ * u₀) := by
    dsimp [r₁]; rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-β₁ * Δ) = r₂ * Real.exp (-β₁ * u₀) := by
    dsimp [r₂]; rw [← Real.exp_add]; congr 1; ring
  have hB1_pos : 0 < B₁ := by
    have h1 : B₁ = 4 * (1 - s) + (2 - w) * s ^ 2 + 4 * s * (2 - s) := by dsimp [B₁]; ring
    rw [h1]
    have : 0 ≤ (2 - w) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
    nlinarith
  have hB3_neg : B₃ ≤ 0 := by
    have : B₃ = -(2 + 8 * s + 2 * s ^ 2 + w * (1 + s) ^ 2) := by dsimp [B₃]; ring
    rw [this]; nlinarith [sq_nonneg (1 + s)]
  have hB3_step : B₃ * (r₁ * Real.exp (-β₁ * u₀)) ≤ B₃ * (r₂ * Real.exp (-β₁ * u₀)) := by
    refine mul_le_mul_of_nonpos_left ?_ hB3_neg
    exact mul_le_mul_of_nonneg_right hr₂_le_r₁ (Real.exp_pos _).le
  change 0 < B₁ + B₂ * Real.exp (-α₁ * Δ) + B₃ * Real.exp (-β₁ * Δ)
  rw [hexp1, hexp2]
  have hcomb : (1 - r₁) * B₁ +
      r₁ * (B₁ + B₂ * Real.exp (-α₁ * u₀) + B₃ * Real.exp (-β₁ * u₀)) ≤
      B₁ + B₂ * (r₁ * Real.exp (-α₁ * u₀)) + B₃ * (r₂ * Real.exp (-β₁ * u₀)) := by
    linarith
  have h1_nn : 0 ≤ (1 - r₁) * B₁ := mul_nonneg (by linarith) hB1_pos.le
  have h2_pos : 0 < r₁ * (B₁ + B₂ * Real.exp (-α₁ * u₀) + B₃ * Real.exp (-β₁ * u₀)) :=
    mul_pos hr₁_pos hu0_pos
  linarith

private noncomputable def hexSortedOrbitTerm (t a b y : ℝ) : ℝ :=
  let R : ℝ := a ^ 2 + a * b + b ^ 2
  Real.exp (-Real.pi * t * (R / y + (y - 3 / (4 * y)) * a ^ 2)) +
    Real.exp (-Real.pi * t * (R / y + (y - 3 / (4 * y)) * b ^ 2)) +
    Real.exp (-Real.pi * t * (R / y + (y - 3 / (4 * y)) * (a + b) ^ 2))

private lemma strictMonoOn_hexSortedOrbitTerm {t a b : ℝ} (ht : 1 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : 1 ≤ b) :
    StrictMonoOn (hexSortedOrbitTerm t a b) (Set.Icc (Real.sqrt 3 / 2) 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  let R : ℝ := a ^ 2 + a * b + b ^ 2
  let termQ : ℝ → ℝ → ℝ := fun q y ↦ Real.exp (-Real.pi * t * (R / y + (y - 3 / (4 * y)) * q))
  let termQ' : ℝ → ℝ → ℝ := fun q y ↦
    (Real.pi * t / (4 * y ^ 2)) * (4 * R - (4 * y ^ 2 + 3) * q) * termQ q y
  have hderivQ (q y : ℝ) (hy : 0 < y) : HasDerivAt (termQ q) (termQ' q y) y := by
    have hy_ne : y ≠ 0 := hy.ne'
    have h1 : HasDerivAt (fun z : ℝ ↦ R * z⁻¹) (R * -(y ^ 2)⁻¹) y :=
      (hasDerivAt_inv hy_ne).const_mul R
    have h2 : HasDerivAt (fun z : ℝ ↦ z - (3 / 4 : ℝ) * z⁻¹)
        (1 - (3 / 4 : ℝ) * -(y ^ 2)⁻¹) y :=
      (hasDerivAt_id' y).sub ((hasDerivAt_inv hy_ne).const_mul (3 / 4 : ℝ))
    have h3 : HasDerivAt (fun z : ℝ ↦ -Real.pi * t * (R / z + (z - 3 / (4 * z)) * q))
        (-Real.pi * t * (R * -(y ^ 2)⁻¹ + (1 - (3 / 4 : ℝ) * -(y ^ 2)⁻¹) * q)) y := by
      have hlin := (h1.add (h2.mul_const q)).const_mul (-Real.pi * t)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with z hz
      simp only [Pi.add_apply]
      congr 1; field_simp [hz.ne']
    exact (h3.exp).congr_deriv (by
      dsimp [termQ', termQ]
      field_simp [hy_ne]
      ring)
  have hall_deriv (y : ℝ) (hy : 0 < y) :
      HasDerivAt (hexSortedOrbitTerm t a b)
        (termQ' (a ^ 2) y + termQ' (b ^ 2) y + termQ' ((a + b) ^ 2) y) y := by
    have hsum := ((hderivQ (a ^ 2) y hy).add (hderivQ (b ^ 2) y hy)).add
      (hderivQ ((a + b) ^ 2) y hy)
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcont : ContinuousOn (hexSortedOrbitTerm t a b) (Set.Icc (Real.sqrt 3 / 2) 1) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    exact (hall_deriv y hy_pos).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun y hy ↦ ?_
  rw [interior_Icc] at hy
  have hy_pos : 0 < y := lt_trans (by positivity) hy.1
  rw [(hall_deriv y hy_pos).deriv]
  set s : ℝ := a / b
  have hs0 : 0 ≤ s := div_nonneg ha hb_pos.le
  have hs1 : s ≤ 1 := (div_le_one hb_pos).mpr hab
  have ha_eq : a = s * b := by dsimp [s]; field_simp [hb_pos.ne']
  set w : ℝ := 4 * y ^ 2 - 3
  have hw0 : 0 < w := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < y ^ 2 := pow_lt_pow_left₀ hy.1 (by positivity) two_ne_zero
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    dsimp [w]; linarith
  have hw1 : w ≤ 1 := by
    have hsq : y ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hy_pos.le hy.2.le 2
    dsimp [w]; linarith
  set Δ : ℝ := Real.pi * t * b ^ 2 * w / (4 * y)
  have hΔ_ge : (3 / 4) * w ≤ Δ := by
    dsimp [Δ]
    rw [le_div_iff₀ (by positivity : 0 < 4 * y)]
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have hpt : 3 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
    have hptb : 3 ≤ Real.pi * t * b ^ 2 := by nlinarith
    have h1 : 3 * w ≤ (Real.pi * t * b ^ 2) * w :=
      mul_le_mul_of_nonneg_right hptb hw0.le
    have h2 : (3 / 4) * w * (4 * y) ≤ 3 * w := by
      have : (3 / 4) * w * (4 * y) = 3 * w * y := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hy.2.le
    linarith
  let E₀ : ℝ := Real.exp (-Real.pi * t * R / y - s ^ 2 * Δ)
  let B₁ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w) * s ^ 2
  let B₂ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w)
  let B₃ : ℝ := 4 * (1 + s + s ^ 2) - (6 + w) * (1 + s) ^ 2
  have hR_eq : R = b ^ 2 * (1 + s + s ^ 2) := by dsimp [R]; rw [ha_eq]; ring
  have hw_eq : 4 * y ^ 2 + 3 = 6 + w := by dsimp [w]; ring
  have ht1 : termQ (a ^ 2) y = E₀ := by
    dsimp [termQ, E₀, Δ, w]; rw [ha_eq]; congr 1; field_simp [hy_pos.ne']; ring
  have ht2 : termQ (b ^ 2) y = E₀ * Real.exp (-(1 - s ^ 2) * Δ) := by
    dsimp [termQ, E₀, Δ, w]; rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
  have ht3 : termQ ((a + b) ^ 2) y = E₀ * Real.exp (-(1 + 2 * s) * Δ) := by
    dsimp [termQ, E₀, Δ, w]; rw [ha_eq, ← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
  have hfactor : termQ' (a ^ 2) y + termQ' (b ^ 2) y + termQ' ((a + b) ^ 2) y =
      (Real.pi * t * b ^ 2 / (4 * y ^ 2)) * E₀ *
        (B₁ + B₂ * Real.exp (-(1 - s ^ 2) * Δ) + B₃ * Real.exp (-(1 + 2 * s) * Δ)) := by
    dsimp only [termQ']
    rw [ht1, ht2, ht3, hw_eq, hR_eq, ha_eq]
    dsimp [B₁, B₂, B₃]
    ring
  rw [hfactor]
  have hbern := bernstein_hex_orbit_delta_pos hs0 hs1 hw0 hw1 hΔ_ge
  have hpref : 0 < (Real.pi * t * b ^ 2 / (4 * y ^ 2)) * E₀ := by dsimp [E₀]; positivity
  exact mul_pos hpref hbern

private lemma strictMonoOn_planarTheta_snd_Icc {t : ℝ} (ht : 1 ≤ t) :
    StrictMonoOn (fun y ↦ latticeTheta (planarParamLattice (1 / 2) y) t)
      (Set.Icc (Real.sqrt 3 / 2) 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hy₁.1
  have hy₂_pos : 0 < y₂ := lt_trans hy₁_pos hlt
  let F : ℝ → ℤ × ℤ → ℝ := fun y p ↦
    Real.exp (-Real.pi * t * (((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2 / y + (p.2 : ℝ) ^ 2 * y))
  let G : ℝ → ℤ × ℤ → ℝ := fun y p ↦
    F y p + F y (hexOrbitEquiv p) + F y (hexOrbitEquiv (hexOrbitEquiv p))
  have hsumF (y : ℝ) (hy : 0 < y) : Summable (F y) :=
    summable_planarTheta_prod (1 / 2) hy ht_pos
  have hsumG (y : ℝ) (hy : 0 < y) : Summable (G y) := by
    have h1 := hsumF y hy
    have h2 : Summable fun p ↦ F y (hexOrbitEquiv p) := hexOrbitEquiv.summable_iff.mpr h1
    have h3 : Summable fun p ↦ F y (hexOrbitEquiv (hexOrbitEquiv p)) :=
      hexOrbitEquiv.summable_iff.mpr h2
    exact (h1.add h2).add h3
  have hthree (y : ℝ) (hy : 0 < y) :
      3 * latticeTheta (planarParamLattice (1 / 2) y) t = ∑' p : ℤ × ℤ, G y p := by
    have h1 := hsumF y hy
    have h2 : Summable fun p ↦ F y (hexOrbitEquiv p) := hexOrbitEquiv.summable_iff.mpr h1
    have h3 : Summable fun p ↦ F y (hexOrbitEquiv (hexOrbitEquiv p)) :=
      hexOrbitEquiv.summable_iff.mpr h2
    dsimp only [G]
    rw [(h1.add h2).tsum_add h3, h1.tsum_add h2,
      hexOrbitEquiv.tsum_eq (fun p ↦ F y (hexOrbitEquiv p)), hexOrbitEquiv.tsum_eq (F y),
      ← latticeTheta_planarParamLattice_eq_tsum (1 / 2) hy t]
    ring
  have hFp (y : ℝ) (hy : 0 < y) (q : ℤ × ℤ) :
      F y q = Real.exp (-Real.pi * t * (hexNormSq q / y + (y - 3 / (4 * y)) * (q.2 : ℝ) ^ 2)) := by
    dsimp [F]
    rw [half_shift_sq_eq_hexNormSq]
    congr 1; field_simp [hy.ne']; ring
  have hG_orbit (p : ℤ × ℤ) (hp : p ≠ (0, 0)) : G y₁ p < G y₂ p := by
    obtain ⟨a, b, ha, hab, hb1, hR_eq, hrep⟩ := exists_nonneg_orbit_rep hp
    have hG_eq (y : ℝ) (hy : 0 < y) : G y p = hexSortedOrbitTerm t a b y := by
      dsimp only [G]
      rw [hFp y hy p, hFp y hy (hexOrbitEquiv p), hFp y hy (hexOrbitEquiv (hexOrbitEquiv p)),
        hexNormSq_hexOrbitEquiv (hexOrbitEquiv p), hexNormSq_hexOrbitEquiv p, hR_eq]
      exact hrep (fun s ↦
        Real.exp (-Real.pi * t * ((a ^ 2 + a * b + b ^ 2) / y + (y - 3 / (4 * y)) * s)))
    rw [hG_eq y₁ hy₁_pos, hG_eq y₂ hy₂_pos]
    exact strictMonoOn_hexSortedOrbitTerm ht ha hab hb1 hy₁ hy₂ hlt
  have hG_le (p : ℤ × ℤ) : G y₁ p ≤ G y₂ p := by
    by_cases hp : p = (0, 0)
    · subst hp
      have h0 : hexOrbitEquiv (0, 0) = (0, 0) := rfl
      simp [G, F, h0]
    · exact (hG_orbit p hp).le
  have htsum_lt := (hsumG y₁ hy₁_pos).tsum_lt_tsum (i := (1, 0)) hG_le
    (hG_orbit (1, 0) (by decide)) (hsumG y₂ hy₂_pos)
  dsimp only
  linarith [hthree y₁ hy₁_pos, hthree y₂ hy₂_pos]

end VerticalCompact

/-! ### Part B: Vertical strict monotonicity on `[1, ∞)` -/

section VerticalUnbounded

private noncomputable def planarThetaSndDerivTerm (t y : ℝ) (p : ℤ × ℤ) : ℝ :=
  Real.pi * t * (((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2 / y ^ 2 - (p.2 : ℝ) ^ 2) *
    Real.exp (-Real.pi * t * (((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2 / y + (p.2 : ℝ) ^ 2 * y))

private lemma hasDerivAt_planarTheta_snd {t y₀ : ℝ} (ht : 0 < t) (hy₀ : 0 < y₀) :
    HasDerivAt (fun z ↦ latticeTheta (planarParamLattice (1 / 2) z) t)
      (∑' p : ℤ × ℤ, planarThetaSndDerivTerm t y₀ p) y₀ ∧
    Summable (planarThetaSndDerivTerm t y₀) := by
  let S : Set ℝ := Set.Ioo (y₀ / 2) (2 * y₀)
  let Q : ℤ × ℤ → ℝ := fun p ↦
    ((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2 / y₀ + (p.2 : ℝ) ^ 2 * y₀
  let B : ℤ × ℤ → ℝ := fun p ↦
    (20 / y₀) * Real.exp (-Real.pi * (t / 4) * Q p)
  have hB_sum : Summable B :=
    (summable_planarTheta_prod (1 / 2) hy₀ (by positivity : 0 < t / 4)).mul_left (20 / y₀)
  let f : ℤ × ℤ → ℝ → ℝ := fun p z ↦
    Real.exp (-Real.pi * t * (((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2 / z + (p.2 : ℝ) ^ 2 * z))
  have hf_deriv (p : ℤ × ℤ) (z : ℝ) (hz : z ∈ S) :
      HasDerivAt (f p) (planarThetaSndDerivTerm t z p) z := by
    have hz_pos : 0 < z := lt_trans (half_pos hy₀) hz.1
    have hz_ne : z ≠ 0 := hz_pos.ne'
    let A : ℝ := ((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2
    have h1 : HasDerivAt (fun w : ℝ ↦ A * w⁻¹ + (p.2 : ℝ) ^ 2 * w)
        (A * -(z ^ 2)⁻¹ + (p.2 : ℝ) ^ 2 * 1) z :=
      ((hasDerivAt_inv hz_ne).const_mul A).add ((hasDerivAt_id' z).const_mul ((p.2 : ℝ) ^ 2))
    have h2 : HasDerivAt (fun w : ℝ ↦ -Real.pi * t * (A / w + (p.2 : ℝ) ^ 2 * w))
        (-Real.pi * t * (A * -(z ^ 2)⁻¹ + (p.2 : ℝ) ^ 2 * 1)) z := by
      simpa only [div_eq_mul_inv] using h1.const_mul (-Real.pi * t)
    exact (h2.exp).congr_deriv (by
      dsimp [planarThetaSndDerivTerm, A]
      field_simp [hz_ne]
      ring)
  have hf_bound (p : ℤ × ℤ) (z : ℝ) (hz : z ∈ S) :
      ‖planarThetaSndDerivTerm t z p‖ ≤ B p := by
    have hz_gt : y₀ / 2 < z := hz.1
    have hz_lt : z < 2 * y₀ := hz.2
    have hz_pos : 0 < z := lt_trans (half_pos hy₀) hz_gt
    let A : ℝ := ((p.1 : ℝ) + (p.2 : ℝ) * (1 / 2)) ^ 2
    have hA_nn : 0 ≤ A := sq_nonneg _
    have hQ_nn : 0 ≤ Q p := by dsimp [Q]; positivity
    have hcoef_le : |A / z ^ 2 - (p.2 : ℝ) ^ 2| ≤ (5 / y₀) * Q p := by
      have hz2_lb : (y₀ / 2) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_gt.le 2
      have hinv_z2 : (z ^ 2)⁻¹ ≤ ((y₀ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hz2_lb
      have hAz2 : A / z ^ 2 ≤ (4 / y₀) * (A / y₀) := by
        calc A / z ^ 2 = A * (z ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ A * ((y₀ / 2) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_z2 hA_nn
          _ = (4 / y₀) * (A / y₀) := by field_simp [hy₀.ne']; ring
      have hn2 : (p.2 : ℝ) ^ 2 = (1 / y₀) * ((p.2 : ℝ) ^ 2 * y₀) := by field_simp [hy₀.ne']
      calc |A / z ^ 2 - (p.2 : ℝ) ^ 2|
          ≤ |A / z ^ 2| + |(p.2 : ℝ) ^ 2| := abs_sub _ _
        _ = A / z ^ 2 + (p.2 : ℝ) ^ 2 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
        _ ≤ (4 / y₀) * (A / y₀) + (1 / y₀) * ((p.2 : ℝ) ^ 2 * y₀) := by rw [← hn2]; gcongr
        _ ≤ (5 / y₀) * (A / y₀ + (p.2 : ℝ) ^ 2 * y₀) := by
            have h1 : 0 ≤ (1 / y₀) * (A / y₀) := by positivity
            have h2 : 0 ≤ (4 / y₀) * ((p.2 : ℝ) ^ 2 * y₀) := by positivity
            have hid : (5 / y₀) * (A / y₀ + (p.2 : ℝ) ^ 2 * y₀) =
                (4 / y₀) * (A / y₀) + (1 / y₀) * (A / y₀) +
                  (1 / y₀) * ((p.2 : ℝ) ^ 2 * y₀) + (4 / y₀) * ((p.2 : ℝ) ^ 2 * y₀) := by ring
            linarith
        _ = (5 / y₀) * Q p := rfl
    have hexp_lb : (1 / 2) * Q p ≤ A / z + (p.2 : ℝ) ^ 2 * z := by
      have hinv_z : (2 * y₀)⁻¹ ≤ z⁻¹ := inv_anti₀ hz_pos hz_lt.le
      have hAz : A / (2 * y₀) ≤ A / z := by
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_z hA_nn
      have hnz : (p.2 : ℝ) ^ 2 * (y₀ / 2) ≤ (p.2 : ℝ) ^ 2 * z :=
        mul_le_mul_of_nonneg_left hz_gt.le (sq_nonneg _)
      calc (1 / 2) * Q p = A / (2 * y₀) + (p.2 : ℝ) ^ 2 * (y₀ / 2) := by
            dsimp [Q, A]; field_simp [hy₀.ne']
        _ ≤ A / z + (p.2 : ℝ) ^ 2 * z := add_le_add hAz hnz
    have hexp_le : Real.exp (-Real.pi * t * (A / z + (p.2 : ℝ) ^ 2 * z)) ≤
        Real.exp (-Real.pi * t * ((1 / 2) * Q p)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos ht])
    have hlin_exp : (Real.pi * t / 4) * Q p ≤ Real.exp ((Real.pi * t / 4) * Q p) := by
      linarith [Real.add_one_le_exp ((Real.pi * t / 4) * Q p)]
    rw [Real.norm_eq_abs]
    dsimp [planarThetaSndDerivTerm, B]
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos Real.pi_pos ht), abs_of_pos (Real.exp_pos _)]
    calc Real.pi * t * |A / z ^ 2 - (p.2 : ℝ) ^ 2| *
          Real.exp (-Real.pi * t * (A / z + (p.2 : ℝ) ^ 2 * z))
        ≤ Real.pi * t * ((5 / y₀) * Q p) * Real.exp (-Real.pi * t * ((1 / 2) * Q p)) := by
          gcongr
      _ = (20 / y₀) * ((Real.pi * t / 4) * Q p) *
            Real.exp (-Real.pi * (t / 2) * Q p) := by
          rw [show -Real.pi * t * ((1 / 2) * Q p) = -Real.pi * (t / 2) * Q p by ring]
          ring
      _ ≤ (20 / y₀) * Real.exp ((Real.pi * t / 4) * Q p) *
            Real.exp (-Real.pi * (t / 2) * Q p) := by gcongr
      _ = (20 / y₀) * Real.exp (-Real.pi * (t / 4) * Q p) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hy₀_mem : y₀ ∈ S := ⟨by linarith, by linarith⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hB_sum isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hf_deriv hf_bound hy₀_mem (summable_planarTheta_prod (1 / 2) hy₀ ht) hy₀_mem
  have hd_theta : HasDerivAt (fun z ↦ latticeTheta (planarParamLattice (1 / 2) z) t)
      (∑' p : ℤ × ℤ, planarThetaSndDerivTerm t y₀ p) y₀ := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy₀] with z hz
    exact latticeTheta_planarParamLattice_eq_tsum (1 / 2) hz t
  exact ⟨hd_theta, Summable.of_norm_bounded hB_sum fun p ↦ hf_bound p y₀ hy₀_mem⟩

private lemma shiftedPlanarTheta_le_three_halves {α : ℝ} (hα : 2 / 3 ≤ α) (u : ℝ) :
    shiftedPlanarTheta α u ≤ 3 / 2 := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have hcos_le : shiftedPlanarTheta α u ≤ shiftedPlanarTheta α 0 := by
    rw [shiftedPlanarTheta_eq_fourier hα_pos u, shiftedPlanarTheta_eq_fourier hα_pos 0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_k : Summable fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 / α) :=
      (summable_exp_int_sq (c := Real.pi / α) (div_pos Real.pi_pos hα_pos) 0).congr fun k ↦ by
        simp only [pow_zero, one_mul]; congr 1; ring
    have hsum_u : Summable fun k : ℤ ↦
        Real.exp (-Real.pi * (k : ℝ) ^ 2 / α) * Real.cos (2 * Real.pi * (k : ℝ) * u) :=
      Summable.of_norm_bounded hsum_k fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hsum_0 : Summable fun k : ℤ ↦
        Real.exp (-Real.pi * (k : ℝ) ^ 2 / α) * Real.cos (2 * Real.pi * (k : ℝ) * 0) :=
      hsum_k.congr fun k ↦ by simp
    refine hsum_u.tsum_le_tsum (fun k ↦ ?_) hsum_0
    simp only [mul_zero, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  refine hcos_le.trans ?_
  rw [shiftedPlanarTheta_def]
  have hpa : 2 ≤ Real.pi * α := by nlinarith [Real.pi_gt_three]
  have hec : Real.exp (-(Real.pi * α)) ≤ 1 / 5 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_two_le
  have h0 : (∑' m : ℤ, Real.exp (-Real.pi * α * ((m : ℝ) + 0) ^ 2)) =
      ∑' m : ℤ, Real.exp (-(Real.pi * α) * (m : ℝ) ^ 2) :=
    tsum_congr fun m ↦ by congr 1; ring
  rw [h0]
  refine (tsum_exp_neg_sq_le (by positivity) (by norm_num) (by norm_num) hec).trans ?_
  norm_num

private lemma shiftedPlanarTheta_half_le {α : ℝ} (hα : 2 / 3 ≤ α) :
    shiftedPlanarTheta α (1 / 2) ≤ (32 / 15) * Real.exp (-Real.pi * α / 4) := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ ↦ (k : ℤ)) (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))
      invFun := fun m ↦ if 0 ≤ m then .inl m.toNat else .inr ((-m - 1).toNat)
      left_inv := fun s ↦ by rcases s with k | k <;> simp; omega
      right_inv := fun m ↦ by
        dsimp; split_ifs with h
        · simp [Int.toNat_of_nonneg h]
        · simp; omega }
  let g : ℕ → ℝ := fun r ↦ Real.exp (-Real.pi * α * ((r : ℝ) + 1 / 2) ^ 2)
  have hsum_Z := summable_shiftedPlanarTheta hα_pos (1 / 2)
  have hsum_e := e.summable_iff.mpr hsum_Z
  have hinl (r : ℕ) :
      Real.exp (-Real.pi * α * ((e (.inl r) : ℝ) + 1 / 2) ^ 2) = g r := by
    dsimp [e, g]; rw [Int.cast_natCast]
  have hinr (r : ℕ) :
      Real.exp (-Real.pi * α * ((e (.inr r) : ℝ) + 1 / 2) ^ 2) = g r := by
    dsimp [e, g]; push_cast
    congr 1; ring
  have hg_sum : Summable g := (hsum_e.comp_injective Sum.inl_injective).congr hinl
  let F : ℕ ⊕ ℕ → ℝ := fun s ↦ Real.exp (-Real.pi * α * ((e s : ℝ) + 1 / 2) ^ 2)
  have hhs_inl : HasSum (fun r : ℕ ↦ F (.inl r)) (∑' r : ℕ, g r) := hg_sum.hasSum.congr_fun hinl
  have hhs_inr : HasSum (fun r : ℕ ↦ F (.inr r)) (∑' r : ℕ, g r) := hg_sum.hasSum.congr_fun hinr
  have hhs_sum : HasSum F ((∑' r : ℕ, g r) + ∑' r : ℕ, g r) := hhs_inl.sum hhs_inr
  have hhs_Z := (e.hasSum_iff
    (f := fun m : ℤ ↦ Real.exp (-Real.pi * α * ((m : ℝ) + 1 / 2) ^ 2))).mp hhs_sum
  have htwo : shiftedPlanarTheta α (1 / 2) = 2 * ∑' r : ℕ, g r := by
    rw [shiftedPlanarTheta_def, hhs_Z.tsum_eq]; ring
  rw [htwo]
  have hgeom : Summable fun r : ℕ ↦ Real.exp (-Real.pi * α / 4) * (1 / 16 : ℝ) ^ r :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle (r : ℕ) : g r ≤ Real.exp (-Real.pi * α / 4) * (1 / 16 : ℝ) ^ r := by
    dsimp [g]
    have hsplit : -Real.pi * α * ((r : ℝ) + 1 / 2) ^ 2 =
        (-Real.pi * α / 4) + (-Real.pi * α * ((r : ℝ) * ((r : ℝ) + 1))) := by ring
    rw [hsplit, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hr_lb : 2 * (r : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) := by
      rcases r with _ | r'
      · simp
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r']
    have hpa : 2 ≤ Real.pi * α := by nlinarith [Real.pi_gt_three]
    have h3r : 3 * (r : ℝ) ≤ Real.pi * α * ((r : ℝ) * ((r : ℝ) + 1)) := by
      have h1 : 2 * (2 * (r : ℝ)) ≤ (Real.pi * α) * ((r : ℝ) * ((r : ℝ) + 1)) :=
        mul_le_mul hpa hr_lb (by positivity) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) r]
    calc Real.exp (-Real.pi * α * ((r : ℝ) * ((r : ℝ) + 1)))
        ≤ Real.exp (-(r : ℝ) * 3) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-3 : ℝ)) ^ r := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 16 : ℝ) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le r
  have htsum_le := (hg_sum.tsum_le_tsum hle hgeom).trans (by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)])
  linarith

private lemma row_tail_ratios_lt_two {t y : ℝ} (ht : 1 ≤ t) (hy1 : 1 ≤ y) :
    (64 / 15 : ℝ) * (1 - 1 / (4 * y ^ 2)) * Real.exp (-Real.pi * t * (y + 1 / (4 * y))) +
        (9 / 5 : ℝ) * Real.exp (-3 * Real.pi * t * y) <
      (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hinv_y : 1 / y ≤ 1 := (div_le_one hy_pos).mpr hy1
  have hpt3 : 3 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
  set δ : ℝ := y - 1
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
  have hy_eq : y = 1 + δ := by dsimp [δ]; ring
  have hr1 : (64 / 15 : ℝ) * (1 - 1 / (4 * y ^ 2)) *
      Real.exp (-Real.pi * t * (y + 1 / (4 * y))) ≤
      (256 / 325 : ℝ) * (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by
    have h94 : 9 / (4 * y) ≤ 9 / 4 := by
      rw [show 9 / (4 * y) = (9 / 4) * (1 / y) by ring]; linarith
    have h34 : 3 / (4 * y) ≤ 3 / 4 := by
      rw [show 3 / (4 * y) = (1 / 3) * (9 / (4 * y)) by ring]; linarith
    have hdiff_nn : 0 ≤ y - 3 / (4 * y) := by linarith
    have hexp_step : Real.exp (-Real.pi * t * (y + 1 / (4 * y))) ≤
        Real.exp (-Real.pi * t / y) * (Real.exp (-(3 / 4 : ℝ)) * Real.exp (-3 * δ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 3 * (y - 3 / (4 * y)) ≤ Real.pi * t * (y - 3 / (4 * y)) :=
        mul_le_mul_of_nonneg_right hpt3 hdiff_nn
      have h3y : 3 * y = 3 + 3 * δ := by rw [hy_eq]; ring
      have hid : -Real.pi * t * (y + 1 / (4 * y)) - (-Real.pi * t / y) =
          -(Real.pi * t * (y - 3 / (4 * y))) := by field_simp [hy_pos.ne']; ring
      linarith
    have hpoly_exp : 4 * y ^ 2 - 1 ≤ 3 * Real.exp (3 * δ) := by
      have hq := one_add_sq_div_two_le_exp (x := 3 * δ) (by positivity)
      rw [hy_eq]; nlinarith
    have hrew1 : (64 / 15 : ℝ) * (1 - 1 / (4 * y ^ 2)) =
        (16 / 15 : ℝ) * (4 * y ^ 2 - 1) / y ^ 2 := by field_simp [hy_pos.ne']; ring
    rw [hrew1]
    calc (16 / 15 : ℝ) * (4 * y ^ 2 - 1) / y ^ 2 *
          Real.exp (-Real.pi * t * (y + 1 / (4 * y)))
        ≤ (16 / 15 : ℝ) * (3 * Real.exp (3 * δ)) / y ^ 2 *
            (Real.exp (-Real.pi * t / y) *
              (Real.exp (-(3 / 4 : ℝ)) * Real.exp (-3 * δ))) := by
          refine mul_le_mul ?_ hexp_step (Real.exp_pos _).le (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly_exp (by norm_num)) (sq_nonneg y)
      _ = (8 / 5 : ℝ) * Real.exp (-(3 / 4 : ℝ)) * (2 / y ^ 2) *
            Real.exp (-Real.pi * t / y) * (Real.exp (3 * δ) * Real.exp (-3 * δ)) := by ring
      _ = (8 / 5 : ℝ) * Real.exp (-(3 / 4 : ℝ)) * (2 / y ^ 2) *
            Real.exp (-Real.pi * t / y) := by
          rw [← Real.exp_add, show 3 * δ + -3 * δ = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (8 / 5 : ℝ) * (32 / 65) * (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by
          gcongr; exact exp_neg_three_fourths_le
      _ = (256 / 325 : ℝ) * (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by ring
  have hr2 : (9 / 5 : ℝ) * Real.exp (-3 * Real.pi * t * y) ≤
      (9 / 2560 : ℝ) * (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by
    have hdiff_nn : 0 ≤ 3 * y - 1 / y := by linarith
    have hexp_step : Real.exp (-3 * Real.pi * t * y) ≤
        Real.exp (-Real.pi * t / y) * (Real.exp (-6 : ℝ) * Real.exp (-9 * δ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 3 * (3 * y - 1 / y) ≤ Real.pi * t * (3 * y - 1 / y) :=
        mul_le_mul_of_nonneg_right hpt3 hdiff_nn
      have h9y : 9 * y = 9 + 9 * δ := by rw [hy_eq]; ring
      have hid : -3 * Real.pi * t * y - (-Real.pi * t / y) =
          -(Real.pi * t * (3 * y - 1 / y)) := by field_simp [hy_pos.ne']; ring
      linarith
    have hy2_exp : y ^ 2 ≤ Real.exp (9 * δ) := by
      have hq := one_add_sq_div_two_le_exp (x := 9 * δ) (by positivity)
      rw [hy_eq]; nlinarith
    have he6 : Real.exp (-6 : ℝ) ≤ 1 / 256 := by
      calc Real.exp (-6 : ℝ) = (Real.exp (-3 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le 2
        _ = 1 / 256 := by norm_num
    have hy2_inv : Real.exp (-9 * δ) ≤ 1 / y ^ 2 := by
      rw [show -9 * δ = -(9 * δ) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hy2_exp
    calc (9 / 5 : ℝ) * Real.exp (-3 * Real.pi * t * y)
        ≤ (9 / 5 : ℝ) * (Real.exp (-Real.pi * t / y) *
            (Real.exp (-6 : ℝ) * Real.exp (-9 * δ))) :=
          mul_le_mul_of_nonneg_left hexp_step (by norm_num)
      _ ≤ (9 / 5 : ℝ) * (Real.exp (-Real.pi * t / y) * ((1 / 256 : ℝ) * (1 / y ^ 2))) := by
          gcongr
      _ = (9 / 2560 : ℝ) * (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by ring
  have hpos : 0 < (2 / y ^ 2) * Real.exp (-Real.pi * t / y) := by positivity
  linarith

private lemma planarThetaRowDeriv_ge2_lb {t y : ℝ} (ht_pos : 0 < t) (hy_pos : 0 < y)
    (hα_ge : 2 / 3 ≤ t / y) (j : ℕ)
    (hrow_m : Summable fun m : ℤ ↦ planarThetaSndDerivTerm t y (m, ↑(j + 2))) :
    -(3 * Real.pi * t * ((j + 2 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * t * y * ((j + 2 : ℕ) : ℝ) ^ 2)) ≤
      2 * ∑' m : ℤ, planarThetaSndDerivTerm t y (m, ↑(j + 2)) := by
  have hα_pos : 0 < t / y := div_pos ht_pos hy_pos
  let k : ℤ := ↑(j + 2)
  have hmaj_sum : Summable fun m : ℤ ↦
      -Real.pi * t * (k : ℝ) ^ 2 * Real.exp (-Real.pi * t * y * (k : ℝ) ^ 2) *
        Real.exp (-Real.pi * (t / y) * ((m : ℝ) + (k : ℝ) * (1 / 2)) ^ 2) :=
    (summable_shiftedPlanarTheta hα_pos ((k : ℝ) * (1 / 2))).mul_left _
  have hmaj_le (m : ℤ) :
      -Real.pi * t * (k : ℝ) ^ 2 * Real.exp (-Real.pi * t * y * (k : ℝ) ^ 2) *
          Real.exp (-Real.pi * (t / y) * ((m : ℝ) + (k : ℝ) * (1 / 2)) ^ 2) ≤
        planarThetaSndDerivTerm t y (m, k) := by
    dsimp [planarThetaSndDerivTerm]
    have hexp_eq :
        Real.exp (-Real.pi * t * (((m : ℝ) + (k : ℝ) * (1 / 2)) ^ 2 / y + (k : ℝ) ^ 2 * y)) =
          Real.exp (-Real.pi * t * y * (k : ℝ) ^ 2) *
            Real.exp (-Real.pi * (t / y) * ((m : ℝ) + (k : ℝ) * (1 / 2)) ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
    rw [hexp_eq]
    have hnn : 0 ≤ ((m : ℝ) + (k : ℝ) * (1 / 2)) ^ 2 / y ^ 2 := by positivity
    have hpos : 0 ≤ Real.pi * t * (Real.exp (-Real.pi * t * y * (k : ℝ) ^ 2) *
        Real.exp (-Real.pi * (t / y) * ((m : ℝ) + (k : ℝ) * (1 / 2)) ^ 2)) := by positivity
    nlinarith
  have hts := hmaj_sum.tsum_le_tsum hmaj_le hrow_m
  rw [tsum_mul_left, ← shiftedPlanarTheta_def] at hts
  have hth_ub := shiftedPlanarTheta_le_three_halves hα_ge ((k : ℝ) * (1 / 2))
  have hk_cast : (k : ℝ) = ((j + 2 : ℕ) : ℝ) := Int.cast_natCast (j + 2)
  have hnonpos : -Real.pi * t * (k : ℝ) ^ 2 * Real.exp (-Real.pi * t * y * (k : ℝ) ^ 2) ≤ 0 := by
    have : 0 ≤ Real.pi * t * (k : ℝ) ^ 2 * Real.exp (-Real.pi * t * y * (k : ℝ) ^ 2) := by
      positivity
    linarith
  have hmul := mul_le_mul_of_nonpos_left hth_ub hnonpos
  rw [← hk_cast]
  linarith

private lemma deriv_planarTheta_snd_pos_of_two_thirds_mul_le {t y : ℝ}
    (ht : 1 ≤ t) (hy1 : 1 ≤ y) (hty : (2 / 3) * y ≤ t) :
    0 < deriv (fun z ↦ latticeTheta (planarParamLattice (1 / 2) z) t) y := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hα_ge : 2 / 3 ≤ t / y := (le_div_iff₀ hy_pos).mpr hty
  have hα_pos : 0 < t / y := div_pos ht_pos hy_pos
  obtain ⟨hd, hsum_p⟩ := hasDerivAt_planarTheta_snd ht_pos hy_pos
  rw [hd.deriv, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  have hswap : Summable fun p : ℤ × ℤ ↦ planarThetaSndDerivTerm t y (Equiv.prodComm ℤ ℤ p) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsum_p
  rw [hswap.tsum_prod]
  let row : ℤ → ℝ := fun n ↦ ∑' m : ℤ, planarThetaSndDerivTerm t y (m, n)
  have hrow_sum : Summable row := hswap.prod
  have hrow_m_sum (n : ℤ) : Summable fun m : ℤ ↦ planarThetaSndDerivTerm t y (m, n) :=
    hswap.prod_factor n
  have hrow_even (n : ℤ) : row (-n) = row n := by
    dsimp [row]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp [planarThetaSndDerivTerm]
    simp only [Equiv.neg_apply, Int.cast_neg]
    have hsq : (-(m : ℝ) + -(n : ℝ) * (1 / 2)) ^ 2 = ((m : ℝ) + (n : ℝ) * (1 / 2)) ^ 2 := by ring
    rw [hsq, neg_sq]
  have hrow0_lb : Real.pi * t * (2 / y ^ 2) * Real.exp (-Real.pi * t / y) ≤ row 0 := by
    dsimp [row]
    have hnn (m : ℤ) : 0 ≤ planarThetaSndDerivTerm t y (m, 0) := by
      dsimp [planarThetaSndDerivTerm]; simp only [Int.cast_zero, zero_mul, add_zero, sq (0 : ℝ),
        sub_zero]; positivity
    have hpair_le := (hrow_m_sum 0).sum_le_tsum ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ)
      (fun m _ ↦ hnn m)
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)] at hpair_le
    refine le_trans ?_ hpair_le
    dsimp [planarThetaSndDerivTerm]
    norm_num; ring_nf; rfl
  have hrow1_lb : -Real.pi * t * (1 - 1 / (4 * y ^ 2)) *
      Real.exp (-Real.pi * t * y) * shiftedPlanarTheta (t / y) (1 / 2) ≤ row 1 := by
    let maj : ℤ → ℝ := fun m ↦ -Real.pi * t * (1 - 1 / (4 * y ^ 2)) *
      Real.exp (-Real.pi * t * y) * Real.exp (-Real.pi * (t / y) * ((m : ℝ) + 1 / 2) ^ 2)
    have hmaj_sum : Summable maj :=
      (summable_shiftedPlanarTheta hα_pos (1 / 2)).mul_left _
    have hmaj_le (m : ℤ) : maj m ≤ planarThetaSndDerivTerm t y (m, 1) := by
      dsimp [maj, planarThetaSndDerivTerm]
      simp only [Int.cast_one, one_mul, one_pow]
      have hodd_ne : (2 * m + 1 : ℤ) ≠ 0 := by omega
      have hodd_abs : (1 : ℤ) ≤ |2 * m + 1| := Int.one_le_abs hodd_ne
      have hodd_r : (1 : ℝ) ≤ |(2 : ℝ) * (m : ℝ) + 1| := by exact_mod_cast hodd_abs
      have hsq_ge : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ ((2 : ℝ) * (m : ℝ) + 1) ^ 2 := by
          nlinarith [sq_abs ((2 : ℝ) * (m : ℝ) + 1)]
        nlinarith
      have hcoef : -(1 - 1 / (4 * y ^ 2)) ≤ ((m : ℝ) + 1 / 2) ^ 2 / y ^ 2 - 1 := by
        have hdiv : (1 / 4 : ℝ) / y ^ 2 ≤ ((m : ℝ) + 1 / 2) ^ 2 / y ^ 2 :=
          div_le_div_of_nonneg_right hsq_ge (sq_nonneg y)
        rw [show (1 / 4 : ℝ) / y ^ 2 = 1 / (4 * y ^ 2) by ring] at hdiv
        linarith
      have hexp_eq : Real.exp (-Real.pi * t * (((m : ℝ) + 1 / 2) ^ 2 / y + y)) =
          Real.exp (-Real.pi * t * y) *
            Real.exp (-Real.pi * (t / y) * ((m : ℝ) + 1 / 2) ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
      rw [hexp_eq]
      have hpos : 0 ≤ Real.pi * t * (Real.exp (-Real.pi * t * y) *
          Real.exp (-Real.pi * (t / y) * ((m : ℝ) + 1 / 2) ^ 2)) := by positivity
      nlinarith
    have hts := hmaj_sum.tsum_le_tsum hmaj_le (hrow_m_sum 1)
    dsimp [maj] at hts
    rw [tsum_mul_left, ← shiftedPlanarTheta_def] at hts
    exact hts
  have hrow_ge2_lb (j : ℕ) :
      -(3 * Real.pi * t * ((j + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * t * y * ((j + 2 : ℕ) : ℝ) ^ 2)) ≤
        row ↑(j + 2) + row (-↑(j + 2)) := by
    rw [hrow_even ↑(j + 2), ← two_mul]
    exact planarThetaRowDeriv_ge2_lb ht_pos hy_pos hα_ge j (hrow_m_sum ↑(j + 2))
  have hhs := hrow_sum.hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 2] at hhs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    Nat.cast_one, neg_zero] at hhs
  have hsum_j : Summable fun j : ℕ ↦ row ↑(j + 2) + row (-↑(j + 2)) := hhs.summable
  have hdecomp : (∑' n : ℤ, row n) =
      row 0 + 2 * row 1 + ∑' j : ℕ, (row ↑(j + 2) + row (-↑(j + 2))) := by
    have hts := hhs.tsum_eq
    rw [hrow_even 1] at hts
    linarith
  obtain ⟨hf2_sum, hf2_le⟩ := nat_sq_exp_tail_le (c := Real.pi * (t * y) / 3) (by
    have : 1 ≤ t * y := by nlinarith
    nlinarith [Real.pi_gt_three])
  have htail_lb : -((9 / 5 : ℝ) * Real.pi * t * Real.exp (-3 * Real.pi * t * y)) ≤
      ∑' j : ℕ, (row ↑(j + 2) + row (-↑(j + 2))) := by
    let c₀ : ℝ := -(3 * Real.pi * t * Real.exp (-3 * Real.pi * t * y))
    let dom : ℕ → ℝ := fun j ↦ c₀ *
      (((j + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(Real.pi * (t * y) / 3) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)))
    have hdom_sum : Summable dom := hf2_sum.mul_left c₀
    have hdom_le (j : ℕ) : dom j ≤ row ↑(j + 2) + row (-↑(j + 2)) := by
      refine le_trans ?_ (hrow_ge2_lb j)
      dsimp [dom, c₀]
      have hj2 : (3 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 - 1 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hexp_le : Real.exp (-Real.pi * t * y * ((j + 2 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-3 * Real.pi * t * y) *
            Real.exp (-(Real.pi * (t * y) / 3) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hpty : 0 < Real.pi * (t * y) := by positivity
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hexp_le
        (by positivity : 0 ≤ 3 * Real.pi * t * ((j + 2 : ℕ) : ℝ) ^ 2)
      linarith
    have hts : c₀ * (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(Real.pi * (t * y) / 3) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤
        ∑' j : ℕ, (row ↑(j + 2) + row (-↑(j + 2))) := by
      rw [← tsum_mul_left]
      exact hdom_sum.tsum_le_tsum hdom_le hsum_j
    have hc₀_np : c₀ ≤ 0 := by
      dsimp [c₀]
      have : 0 ≤ 3 * Real.pi * t * Real.exp (-3 * Real.pi * t * y) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonpos_left hf2_le hc₀_np
    have hc₀_def : c₀ = -(3 * Real.pi * t * Real.exp (-3 * Real.pi * t * y)) := rfl
    rw [hc₀_def] at hts hmul
    linarith
  have hn1_comb : -((64 / 15 : ℝ) * Real.pi * t * (1 - 1 / (4 * y ^ 2)) *
      Real.exp (-Real.pi * t * (y + 1 / (4 * y)))) ≤ 2 * row 1 := by
    have hth_half := shiftedPlanarTheta_half_le hα_ge
    have hy_fac : 0 ≤ 1 - 1 / (4 * y ^ 2) := by
      have hy2 : 1 ≤ 4 * y ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hy2
    have hpref_nn : 0 ≤ Real.pi * t * (1 - 1 / (4 * y ^ 2)) * Real.exp (-Real.pi * t * y) :=
      mul_nonneg (mul_nonneg (by positivity) hy_fac) (Real.exp_pos _).le
    have hmul : Real.pi * t * (1 - 1 / (4 * y ^ 2)) * Real.exp (-Real.pi * t * y) *
        shiftedPlanarTheta (t / y) (1 / 2) ≤
        (32 / 15 : ℝ) * Real.pi * t * (1 - 1 / (4 * y ^ 2)) *
          Real.exp (-Real.pi * t * (y + 1 / (4 * y))) := by
      calc Real.pi * t * (1 - 1 / (4 * y ^ 2)) * Real.exp (-Real.pi * t * y) *
            shiftedPlanarTheta (t / y) (1 / 2)
          ≤ Real.pi * t * (1 - 1 / (4 * y ^ 2)) * Real.exp (-Real.pi * t * y) *
              ((32 / 15 : ℝ) * Real.exp (-Real.pi * (t / y) / 4)) :=
            mul_le_mul_of_nonneg_left hth_half hpref_nn
        _ = (32 / 15 : ℝ) * Real.pi * t * (1 - 1 / (4 * y ^ 2)) *
              (Real.exp (-Real.pi * t * y) * Real.exp (-Real.pi * (t / y) / 4)) := by ring
        _ = (32 / 15 : ℝ) * Real.pi * t * (1 - 1 / (4 * y ^ 2)) *
              Real.exp (-Real.pi * t * (y + 1 / (4 * y))) := by
            congr 1; rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
    linarith
  change 0 < ∑' n : ℤ, row n
  rw [hdecomp]
  have hrat := mul_lt_mul_of_pos_left (row_tail_ratios_lt_two ht hy1) (mul_pos Real.pi_pos ht_pos)
  linarith

private noncomputable def dualGridSum (t z : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
    Real.exp (-Real.pi * (t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t) * z)

private lemma summable_dualGrid_dom {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * (t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t) * z) := by
  have h1 : Summable fun n : ℤ ↦ Real.exp (-(Real.pi * t * z) * (n : ℝ) ^ 2) :=
    (summable_exp_int_sq (c := Real.pi * t * z) (by positivity) 0).congr fun n ↦ by simp
  have h2 : Summable fun k : ℤ ↦ Real.exp (-(Real.pi * (z / t)) * (k : ℝ) ^ 2) :=
    (summable_exp_int_sq (c := Real.pi * (z / t)) (by positivity) 0).congr fun k ↦ by simp
  refine (Summable.mul_of_nonneg h1 h2 (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).congr fun ⟨n, k⟩ ↦ ?_
  dsimp only
  rw [← Real.exp_add]; congr 1; ring

private lemma planarTheta_half_eq_dualGridSum {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    latticeTheta (planarParamLattice (1 / 2) z) t =
      (Real.sqrt t)⁻¹ * Real.sqrt z * dualGridSum t z := by
  have hprod := summable_planarTheta_prod (1 / 2) hz ht
  rw [latticeTheta_planarParamLattice_eq_tsum (1 / 2) hz t, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  have hswap : Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * t * (((p.2 : ℝ) + (p.1 : ℝ) * (1 / 2)) ^ 2 / z + (p.1 : ℝ) ^ 2 * z)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hprod
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hswap.tsum_prod]
  have hrow (n : ℤ) :
      (∑' m : ℤ, Real.exp (-Real.pi * t * (((m : ℝ) + (n : ℝ) * (1 / 2)) ^ 2 / z +
          (n : ℝ) ^ 2 * z))) =
        (Real.sqrt t)⁻¹ * Real.sqrt z * ∑' k : ℤ,
          Real.cos (Real.pi * (n : ℝ) * (k : ℝ)) *
            Real.exp (-Real.pi * (t * (n : ℝ) ^ 2 + (k : ℝ) ^ 2 / t) * z) := by
    have h1 : (∑' m : ℤ, Real.exp (-Real.pi * t * (((m : ℝ) + (n : ℝ) * (1 / 2)) ^ 2 / z +
        (n : ℝ) ^ 2 * z))) =
        Real.exp (-Real.pi * t * z * (n : ℝ) ^ 2) *
          shiftedPlanarTheta (t / z) ((n : ℝ) * (1 / 2)) := by
      rw [shiftedPlanarTheta_def, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [← Real.exp_add]; congr 1; field_simp [hz.ne']; ring
    rw [h1, shiftedPlanarTheta_eq_fourier (div_pos ht hz)]
    have hsqrt : (Real.sqrt (t / z))⁻¹ = (Real.sqrt t)⁻¹ * Real.sqrt z := by
      rw [Real.sqrt_div ht.le, inv_div, div_eq_inv_mul]
    rw [hsqrt, ← mul_assoc, mul_comm (Real.exp _) ((Real.sqrt t)⁻¹ * Real.sqrt z), mul_assoc,
      ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [show 2 * Real.pi * (k : ℝ) * ((n : ℝ) * (1 / 2)) = Real.pi * (n : ℝ) * (k : ℝ) by ring]
    have hexp_prod : Real.exp (-Real.pi * t * z * (n : ℝ) ^ 2) *
        Real.exp (-Real.pi * (k : ℝ) ^ 2 / (t / z)) =
        Real.exp (-Real.pi * (t * (n : ℝ) ^ 2 + (k : ℝ) ^ 2 / t) * z) := by
      rw [← Real.exp_add]; congr 1; field_simp [ht.ne', hz.ne']; ring
    calc Real.exp (-Real.pi * t * z * (n : ℝ) ^ 2) *
          (Real.exp (-Real.pi * (k : ℝ) ^ 2 / (t / z)) *
            Real.cos (Real.pi * (n : ℝ) * (k : ℝ)))
        = Real.cos (Real.pi * (n : ℝ) * (k : ℝ)) *
            (Real.exp (-Real.pi * t * z * (n : ℝ) ^ 2) *
              Real.exp (-Real.pi * (k : ℝ) ^ 2 / (t / z))) := by ring
      _ = Real.cos (Real.pi * (n : ℝ) * (k : ℝ)) *
            Real.exp (-Real.pi * (t * (n : ℝ) ^ 2 + (k : ℝ) ^ 2 / t) * z) := by rw [hexp_prod]
  simp_rw [hrow]
  rw [tsum_mul_left]
  congr 1
  have hgrid_sum : Summable fun p : ℤ × ℤ ↦
      Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
        Real.exp (-Real.pi * (t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t) * z) :=
    Summable.of_norm_bounded (summable_dualGrid_dom ht hz) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  exact hgrid_sum.tsum_prod.symm

private lemma dualGrid_nonzero_tail_le {t y : ℝ} (ht : 1 ≤ t) (hy : (3 / 2) * t ≤ y) :
    let c : ℤ × ℤ → ℝ := fun p ↦ t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t
    let hterm : ℤ × ℤ → ℝ := fun p ↦
      Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
        (1 - 2 * Real.pi * c p * y) * Real.exp (-Real.pi * c p * y)
    |∑' p : ℤ × ℤ, (if p = (0, 0) then 0 else hterm p)| ≤ 32 / 45 := by
  intro c hterm
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let domP : ℤ × ℤ → ℝ := fun p ↦
    if p = (0, 0) then 0
    else (5 / 2 : ℝ) * (Real.exp (-3 * (p.1 : ℝ) ^ 2) * Real.exp (-3 * (p.2 : ℝ) ^ 2))
  have hprod3 : Summable fun p : ℤ × ℤ ↦
      Real.exp (-3 * (p.1 : ℝ) ^ 2) * Real.exp (-3 * (p.2 : ℝ) ^ 2) := by
    have h1 : Summable fun m : ℤ ↦ Real.exp (-3 * (m : ℝ) ^ 2) :=
      (summable_exp_int_sq (c := 3) (by norm_num) 0).congr fun m ↦ by simp
    exact Summable.mul_of_nonneg h1 h1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hdomP_sum : Summable domP :=
    Summable.of_nonneg_of_le (fun p ↦ by dsimp [domP]; split_ifs <;> positivity)
      (fun p ↦ by dsimp [domP]; split_ifs <;> [positivity; exact le_rfl])
      (hprod3.mul_left (5 / 2 : ℝ))
  have hite_bd (p : ℤ × ℤ) : ‖(if p = (0, 0) then 0 else hterm p)‖ ≤ domP p := by
    rw [Real.norm_eq_abs]
    dsimp [domP]
    split_ifs with hp
    · simp
    · dsimp [hterm]
      set Z : ℝ := Real.pi * c p * y
      have hZ_rew1 : -Real.pi * c p * y = -Z := by dsimp [Z]; ring
      have hZ_rew2 : 2 * Real.pi * c p * y = 2 * Z := by dsimp [Z]; ring
      rw [hZ_rew1, hZ_rew2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hp_sq : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        have hp_int : (1 : ℤ) ≤ p.1 ^ 2 + p.2 ^ 2 := by
          rcases p with ⟨m, k⟩
          have hmk : m ≠ 0 ∨ k ≠ 0 := by
            by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
          rcases hmk with hm | hk
          · have : 1 ≤ m ^ 2 := by nlinarith [Int.one_le_abs hm, sq_abs m]
            nlinarith [sq_nonneg k]
          · have : 1 ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk, sq_abs k]
            nlinarith [sq_nonneg m]
        exact_mod_cast hp_int
      have hty_ge : (3 / 2 : ℝ) ≤ t * y := by nlinarith
      have hyt_ge : (3 / 2 : ℝ) ≤ y / t := (le_div_iff₀ ht_pos).mpr hy
      have hZ_split : Z = Real.pi * (t * y) * (p.1 : ℝ) ^ 2 +
          Real.pi * (y / t) * (p.2 : ℝ) ^ 2 := by
        dsimp [Z, c]; field_simp [ht_pos.ne']
      have hA_ge : (9 / 2 : ℝ) ≤ Real.pi * (t * y) := by nlinarith [Real.pi_gt_three]
      have hB_ge : (9 / 2 : ℝ) ≤ Real.pi * (y / t) := by nlinarith [Real.pi_gt_three]
      have hZ_ge : (9 / 2 : ℝ) ≤ Z := by
        rw [hZ_split]
        have h1 := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg (p.1 : ℝ))
        have h2 := mul_le_mul_of_nonneg_right hB_ge (sq_nonneg (p.2 : ℝ))
        nlinarith
      have hZ_exp : (1 + 2 * Z) * Real.exp (-Z) ≤ (5 / 2 : ℝ) * Real.exp (-(2 / 3) * Z) := by
        let w : ℝ := (Z - 9 / 2) / 3
        have hw_nn : 0 ≤ w := by dsimp [w]; linarith
        have h1 : 1 + 2 * Z ≤ 10 * Real.exp w := by
          have hew := Real.add_one_le_exp w
          have : 1 + 2 * Z = 10 + 6 * w := by dsimp [w]; ring
          linarith
        have h2 : 10 * Real.exp w * Real.exp (-Z) =
            10 * Real.exp (-(3 / 2 : ℝ)) * Real.exp (-(2 / 3) * Z) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; dsimp [w]; ring
        calc (1 + 2 * Z) * Real.exp (-Z)
            ≤ 10 * Real.exp w * Real.exp (-Z) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 10 * Real.exp (-(3 / 2 : ℝ)) * Real.exp (-(2 / 3) * Z) := h2
          _ ≤ 10 * (1 / 4 : ℝ) * Real.exp (-(2 / 3) * Z) := by
              gcongr; exact exp_neg_three_halves_le
          _ = (5 / 2 : ℝ) * Real.exp (-(2 / 3) * Z) := by ring
      have htwo_thirds : Real.exp (-(2 / 3) * Z) ≤
          Real.exp (-3 * (p.1 : ℝ) ^ 2) * Real.exp (-3 * (p.2 : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [hZ_split]
        have h1 := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg (p.1 : ℝ))
        have h2 := mul_le_mul_of_nonneg_right hB_ge (sq_nonneg (p.2 : ℝ))
        linarith
      have habs_sub : |1 - 2 * Z| ≤ 1 + 2 * Z := by
        calc |1 - 2 * Z| ≤ |1| + |-(2 * Z)| := abs_add_le 1 (-(2 * Z))
          _ = 1 + 2 * Z := by rw [abs_one, abs_neg, abs_of_nonneg (by linarith)]
      calc |Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ))| * |1 - 2 * Z| * Real.exp (-Z)
          ≤ 1 * (1 + 2 * Z) * Real.exp (-Z) := by
            gcongr; exact Real.abs_cos_le_one _
        _ = (1 + 2 * Z) * Real.exp (-Z) := by ring
        _ ≤ (5 / 2 : ℝ) * Real.exp (-(2 / 3) * Z) := hZ_exp
        _ ≤ (5 / 2 : ℝ) * (Real.exp (-3 * (p.1 : ℝ) ^ 2) *
              Real.exp (-3 * (p.2 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left htwo_thirds (by norm_num)
  have hnorm_sum : Summable fun p : ℤ × ℤ ↦ ‖(if p = (0, 0) then 0 else hterm p)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hite_bd hdomP_sum
  have hdomP_tsum : ∑' p : ℤ × ℤ, domP p ≤ 32 / 45 := by
    have hsplit := (hprod3.mul_left (5 / 2 : ℝ)).tsum_eq_add_tsum_ite (0, 0)
    have h0_val : (5 / 2 : ℝ) * (Real.exp (-3 * ((0 : ℤ) : ℝ) ^ 2) *
        Real.exp (-3 * ((0 : ℤ) : ℝ) ^ 2)) = 5 / 2 := by norm_num
    have hite_eq : (∑' p : ℤ × ℤ, domP p) =
        (5 / 2 : ℝ) * (∑' p : ℤ × ℤ,
          Real.exp (-3 * (p.1 : ℝ) ^ 2) * Real.exp (-3 * (p.2 : ℝ) ^ 2)) - 5 / 2 := by
      rw [tsum_mul_left] at hsplit
      have hcongr : (∑' p : ℤ × ℤ, domP p) =
          ∑' p : ℤ × ℤ, if p = (0, 0) then 0
            else (5 / 2 : ℝ) * (Real.exp (-3 * (p.1 : ℝ) ^ 2) *
              Real.exp (-3 * (p.2 : ℝ) ^ 2)) := rfl
      rw [hcongr]; linarith
    have hsq_eq : (∑' p : ℤ × ℤ,
        Real.exp (-3 * (p.1 : ℝ) ^ 2) * Real.exp (-3 * (p.2 : ℝ) ^ 2)) =
        (∑' m : ℤ, Real.exp (-3 * (m : ℝ) ^ 2)) ^ 2 := by
      rw [hprod3.tsum_prod]
      simp_rw [tsum_mul_left, tsum_mul_right, sq]
    have h17_15 : (∑' m : ℤ, Real.exp (-3 * (m : ℝ) ^ 2)) ≤ 17 / 15 := by
      refine (tsum_exp_neg_sq_le (by norm_num) (by norm_num) (by norm_num)
        exp_neg_three_le).trans ?_
      norm_num
    have h1d_nn : 0 ≤ ∑' m : ℤ, Real.exp (-3 * (m : ℝ) ^ 2) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hsq_le : (∑' m : ℤ, Real.exp (-3 * (m : ℝ) ^ 2)) ^ 2 ≤ (17 / 15 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h1d_nn h17_15 2
    rw [hite_eq, hsq_eq]
    linarith
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hite_bd hdomP_sum).trans hdomP_tsum)

private lemma deriv_planarTheta_snd_pos_of_three_halves_mul_le {t y : ℝ}
    (ht : 1 ≤ t) (hy : (3 / 2) * t ≤ y) :
    0 < deriv (fun z ↦ latticeTheta (planarParamLattice (1 / 2) z) t) y := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  let S : Set ℝ := Set.Ioo (y / 2) (2 * y)
  let c : ℤ × ℤ → ℝ := fun p ↦ t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t
  let g : ℤ × ℤ → ℝ → ℝ := fun p z ↦
    Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) * Real.exp (-Real.pi * c p * z)
  let g' : ℤ × ℤ → ℝ → ℝ := fun p z ↦
    -Real.pi * c p * Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) * Real.exp (-Real.pi * c p * z)
  let B : ℤ × ℤ → ℝ := fun p ↦ (4 / y) * Real.exp (-Real.pi * c p * (y / 4))
  have hB_sum : Summable B :=
    (summable_dualGrid_dom ht_pos (by positivity : 0 < y / 4)).mul_left (4 / y)
  have hg_deriv (p : ℤ × ℤ) (z : ℝ) (_ : z ∈ S) : HasDerivAt (g p) (g' p z) z := by
    have h1 : HasDerivAt (fun w : ℝ ↦ -Real.pi * c p * w) (-Real.pi * c p) z := by
      simpa using (hasDerivAt_id' z).const_mul (-Real.pi * c p)
    exact ((h1.exp).const_mul (Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)))).congr_deriv (by
      dsimp [g']; ring)
  have hg_bound (p : ℤ × ℤ) (z : ℝ) (hz : z ∈ S) : ‖g' p z‖ ≤ B p := by
    have hc_nn : 0 ≤ c p := by dsimp [c]; positivity
    have hlin : (Real.pi * c p * y / 4) ≤ Real.exp (Real.pi * c p * y / 4) := by
      linarith [Real.add_one_le_exp (Real.pi * c p * y / 4)]
    have hexp_z : Real.exp (-Real.pi * c p * z) ≤ Real.exp (-Real.pi * c p * (y / 2)) :=
      Real.exp_le_exp.mpr (by
        have hpc_nn : 0 ≤ Real.pi * c p := mul_nonneg Real.pi_pos.le hc_nn
        nlinarith [hz.1])
    rw [Real.norm_eq_abs]
    dsimp [g', B]
    have hneg : -Real.pi * c p * Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
        Real.exp (-Real.pi * c p * z) =
        -(Real.pi * c p * Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
          Real.exp (-Real.pi * c p * z)) := by ring
    rw [hneg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg Real.pi_pos.le hc_nn),
      abs_of_pos (Real.exp_pos _)]
    calc Real.pi * c p * |Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ))| *
          Real.exp (-Real.pi * c p * z)
        ≤ Real.pi * c p * 1 * Real.exp (-Real.pi * c p * (y / 2)) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = (4 / y) * (Real.pi * c p * y / 4) * Real.exp (-Real.pi * c p * (y / 2)) := by
          field_simp [hy_pos.ne']
      _ ≤ (4 / y) * Real.exp (Real.pi * c p * y / 4) * Real.exp (-Real.pi * c p * (y / 2)) := by
          gcongr
      _ = (4 / y) * Real.exp (-Real.pi * c p * (y / 4)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hy_mem : y ∈ S := ⟨by linarith, by linarith⟩
  have hg_sum_y : Summable fun p : ℤ × ℤ ↦ g p y :=
    Summable.of_norm_bounded (summable_dualGrid_dom ht_pos hy_pos) fun p ↦ by
      rw [Real.norm_eq_abs]
      dsimp [g, c]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hd_grid : HasDerivAt (dualGridSum t) (∑' p : ℤ × ℤ, g' p y) y :=
    hasDerivAt_tsum_of_isPreconnected hB_sum isOpen_Ioo (convex_Ioo _ _).isPreconnected
      hg_deriv hg_bound hy_mem hg_sum_y hy_mem
  have hd_sqrt : HasDerivAt (fun z : ℝ ↦ (Real.sqrt t)⁻¹ * Real.sqrt z)
      ((Real.sqrt t)⁻¹ * (1 / (2 * Real.sqrt y))) y :=
    (Real.hasDerivAt_sqrt hy_pos.ne').const_mul (Real.sqrt t)⁻¹
  have hd_prod : HasDerivAt (fun z ↦ latticeTheta (planarParamLattice (1 / 2) z) t)
      (((Real.sqrt t)⁻¹ * (1 / (2 * Real.sqrt y))) * dualGridSum t y +
        ((Real.sqrt t)⁻¹ * Real.sqrt y) * ∑' p : ℤ × ℤ, g' p y) y := by
    refine (hd_sqrt.mul hd_grid).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy_pos] with z hz
    exact planarTheta_half_eq_dualGridSum ht_pos hz
  rw [hd_prod.deriv]
  have hg'_sum_y : Summable fun p : ℤ × ℤ ↦ g' p y :=
    Summable.of_norm_bounded hB_sum fun p ↦ hg_bound p y hy_mem
  let hterm : ℤ × ℤ → ℝ := fun p ↦ g p y + 2 * y * g' p y
  have hterm_sum : Summable hterm := hg_sum_y.add (hg'_sum_y.mul_left (2 * y))
  have hfactor : ((Real.sqrt t)⁻¹ * (1 / (2 * Real.sqrt y))) * dualGridSum t y +
      ((Real.sqrt t)⁻¹ * Real.sqrt y) * ∑' p : ℤ × ℤ, g' p y =
      ((2 * Real.sqrt t * Real.sqrt y)⁻¹) * ∑' p : ℤ × ℤ, hterm p := by
    have hsy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    let c₁ : ℝ := (2 * Real.sqrt t * Real.sqrt y)⁻¹
    have hc1_eq : (Real.sqrt t)⁻¹ * (1 / (2 * Real.sqrt y)) = c₁ := by
      dsimp [c₁]; field_simp [hsy_ne, hst_ne]
    have hc2_eq : (Real.sqrt t)⁻¹ * Real.sqrt y = c₁ * (2 * y) := by
      dsimp [c₁]; field_simp [hsy_ne, hst_ne]; exact Real.sq_sqrt hy_pos.le
    have hgrid_eq : dualGridSum t y = ∑' p : ℤ × ℤ, g p y := rfl
    rw [hgrid_eq, hc1_eq, hc2_eq, mul_assoc c₁ (2 * y), ← mul_add,
      ← tsum_mul_left (a := 2 * y), ← hg_sum_y.tsum_add (hg'_sum_y.mul_left (2 * y))]
  rw [hfactor]
  refine mul_pos (by positivity) ?_
  rw [hterm_sum.tsum_eq_add_tsum_ite (0, 0)]
  have ht0 : hterm (0, 0) = 1 := by dsimp [hterm, g, g', c]; norm_num
  have hterm_eq (p : ℤ × ℤ) : hterm p =
      Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
        (1 - 2 * Real.pi * c p * y) * Real.exp (-Real.pi * c p * y) := by
    dsimp [hterm, g, g']; ring
  have hite_congr : (∑' p : ℤ × ℤ, if p = (0, 0) then 0 else hterm p) =
      ∑' p : ℤ × ℤ, if p = (0, 0) then 0 else
        Real.cos (Real.pi * (p.1 : ℝ) * (p.2 : ℝ)) *
          (1 - 2 * Real.pi * c p * y) * Real.exp (-Real.pi * c p * y) :=
    tsum_congr fun p ↦ by split_ifs <;> [rfl; exact hterm_eq p]
  have habs_ite := dualGrid_nonzero_tail_le ht hy
  dsimp only at habs_ite
  rw [ht0, hite_congr]
  linarith [(abs_le.mp habs_ite).1]

private lemma strictMonoOn_planarTheta_snd_Ici_one {t : ℝ} (ht : 1 ≤ t) :
    StrictMonoOn (fun y ↦ latticeTheta (planarParamLattice (1 / 2) y) t) (Set.Ici 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcont : ContinuousOn (fun y ↦ latticeTheta (planarParamLattice (1 / 2) y) t)
      (Set.Ici 1) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    exact (hasDerivAt_planarTheta_snd ht_pos hy_pos).1.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rcases le_or_gt ((2 / 3 : ℝ) * y) t with hty | hty
  · exact deriv_planarTheta_snd_pos_of_two_thirds_mul_le ht hy.le hty
  · exact deriv_planarTheta_snd_pos_of_three_halves_mul_le ht (by linarith)

end VerticalUnbounded

/-! ### Global vertical monotonicity and Montgomery's minimal theta theorem -/

section MontgomeryMinimalTheta

private lemma strictMonoOn_planarTheta_snd_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    StrictMonoOn (fun y ↦ latticeTheta (planarParamLattice (1 / 2) y) t)
      (Set.Ici (Real.sqrt 3 / 2)) := by
  have hA := strictMonoOn_planarTheta_snd_Icc ht
  have hB := strictMonoOn_planarTheta_snd_Ici_one ht
  have hs3_le_one : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  intro y₁ hy₁ y₂ hy₂ hlt
  rcases le_or_gt y₂ 1 with hy₂1 | hy₂1
  · exact hA ⟨hy₁, by linarith⟩ ⟨hy₂, hy₂1⟩ hlt
  · rcases le_or_gt 1 y₁ with hy₁1 | hy₁1
    · exact hB hy₁1 (hy₁1.trans hlt.le) hlt
    · exact lt_trans (hA ⟨hy₁, hy₁1.le⟩ ⟨hs3_le_one, le_rfl⟩ hy₁1)
        (hB le_rfl hy₂1.le hy₂1)

/-- **Vertical strict monotonicity of `latticeTheta` along `x = 1 / 2`**: for every `0 < t`,
`y ↦ latticeTheta (planarParamLattice (1 / 2) y) t` is strictly monotone on
`Set.Ici (Real.sqrt 3 / 2)`. -/
theorem strictMonoOn_latticeTheta_planarParamLattice_snd {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (fun y ↦ latticeTheta (planarParamLattice (1 / 2) y) t)
      (Set.Ici (Real.sqrt 3 / 2)) := by
  rcases le_or_gt 1 t with ht1 | ht1
  · exact strictMonoOn_planarTheta_snd_of_one_le ht1
  · have htinv1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1.le
    have hmono_inv := strictMonoOn_planarTheta_snd_of_one_le htinv1
    intro y₁ hy₁ y₂ hy₂ hlt
    have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hy₁
    have hy₂_pos : 0 < y₂ := lt_trans hy₁_pos hlt
    dsimp only
    rw [latticeTheta_planar_inv (isUnitCovolume_planarParamLattice (1 / 2) hy₁_pos) ht,
      latticeTheta_planar_inv (isUnitCovolume_planarParamLattice (1 / 2) hy₂_pos) ht]
    exact mul_lt_mul_of_pos_left (hmono_inv hy₁ hy₂ hlt) (inv_pos.mpr ht)

/-- **Montgomery's Minimal Theta Theorem (1988)**: among all unit-covolume lattices in
`EuclideanSpace ℝ (Fin 2)`, the regular hexagonal lattice `unitTriangularLattice` uniquely
minimizes `latticeTheta L t` for every `0 < t` up to linear isometry. -/
theorem latticeTheta_unitTriangularLattice_le
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta unitTriangularLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta unitTriangularLattice t →
        IsIsometric L unitTriangularLattice) := by
  obtain ⟨x, y, hxy, hiso⟩ := exists_mem_halfFundamentalDomain_isIsometric L hL
  have hy_ge : Real.sqrt 3 / 2 ≤ y := sqrt_three_div_two_le_snd_of_mem_halfFundamentalDomain hxy
  obtain ⟨hx0, hx12, _, _⟩ := mem_halfFundamentalDomain.mp hxy
  have hanti_x := strictAntiOn_latticeTheta_planarParamLattice_fst hy_ge ht
  have hmono_y := strictMonoOn_latticeTheta_planarParamLattice_snd ht
  have hx_step : latticeTheta (planarParamLattice (1 / 2) y) t ≤
      latticeTheta (planarParamLattice x y) t := by
    rcases eq_or_lt_of_le hx12 with rfl | hlt
    · exact le_rfl
    · exact (hanti_x ⟨hx0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).le
  have hy_step : latticeTheta unitTriangularLattice t ≤
      latticeTheta (planarParamLattice (1 / 2) y) t := by
    rw [unitTriangularLattice_def]
    rcases eq_or_lt_of_le hy_ge with hyeq | hlt
    · rw [← hyeq]
    · exact (hmono_y (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy_ge) hlt).le
  rw [ZLattice.IsIsometric.latticeTheta_eq hiso]
  refine ⟨hy_step.trans hx_step, fun heq ↦ ?_⟩
  have hx_eq : x = 1 / 2 := by
    by_contra hne
    have hlt : x < 1 / 2 := lt_of_le_of_ne hx12 hne
    have hstrict := hanti_x ⟨hx0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    dsimp only at hstrict
    linarith
  have hy_eq : y = Real.sqrt 3 / 2 := by
    by_contra hne
    have hlt : Real.sqrt 3 / 2 < y := lt_of_le_of_ne hy_ge (Ne.symm hne)
    have hstrict := hmono_y (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy_ge) hlt
    dsimp only at hstrict
    rw [← unitTriangularLattice_def] at hstrict
    linarith
  rw [hx_eq, hy_eq, ← unitTriangularLattice_def] at hiso
  exact hiso

end MontgomeryMinimalTheta

end ZLattice

end
