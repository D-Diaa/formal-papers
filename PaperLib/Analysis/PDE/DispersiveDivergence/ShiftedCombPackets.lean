module

public import PaperLib.Analysis.PDE.DispersiveDivergence.ShiftedCombCore

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.PDE.DispersiveDivergence.ShiftedCombScale

/-!
# Unified Base-$S$ Shifted-Comb Product Wave-Packet Families

Unified construction of single-scale product wave-packet families on
$\mathbb{R}^n = \mathbb{R}^m \times \mathbb{R} \times \mathbb{R}^{d - 1}$ ($d = n - m \ge 2$)
with base-$S$ shifted frequency combs, establishing arbitrarily small total $H^s$ energy,
small-time Schrödinger amplitude lower bounds on a separated single-scale cube family, and
uniform $\alpha'$-Frostman cube-counting estimates under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.exists_singleScale_shiftedComb_family`: existence of a uniform
  counting constant $C_0 > 0$ such that for every energy tolerance $\eta > 0$, time horizon
  $\delta > 0$, and maximum cube radius $r_{\max} > 0$, there exist a separated single-scale cube
  family $F$ with radius $\le r_{\max}$ and finitely many integrable frequency packets
  $f_1, \dots, f_K \in \mathrm{PaperLib.DispersiveDivergence.DispersiveSobolevSpace}\; n\; s$ with
  $\sum_j \|f_j\|_{H^s}^2 < \eta$, small-time Schrödinger amplitude $> 1$ on every cube of $F$,
  and the $\alpha'$-Frostman counting bound at all radii $r \in [F.\mathrm{radius}, 1]$.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812.
* R. Lucà and K. M. Rogers, *Coherence on fractals versus pointwise convergence for the
  Schrödinger equation*, Comm. Math. Phys. **351** (2017), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace

namespace PaperLib.DispersiveDivergence

public section

noncomputable section

private lemma rpow_gt_of_gt_max {a B R : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hR : max 1 (B ^ (1 / a)) < R) : B < R ^ a := by
  have h2 : B ^ (1 / a) < R := lt_of_le_of_lt (le_max_right _ _) hR
  have h3 : (B ^ (1 / a)) ^ a < R ^ a := Real.rpow_lt_rpow (Real.rpow_nonneg hB.le _) h2 ha
  rwa [← Real.rpow_mul hB.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h3

/-! ### Section 1: Phase Decomposition, Wave Packets, Energy Bound, and Covering -/

namespace ShiftedCombScale

private lemma comb_phase_decomp (C : ShiftedCombScale)
    (p : ℕ) (b : Fin (C.d - 1) → Fin C.S) (j : Fin (C.d - 1)) (q : ℕ) :
    let N_t : ℤ := -((p * C.step₁ : ℕ) : ℤ) * (C.S : ℤ) ^ (C.d - 1) +
      ∑ r : Fin (C.d - 1), ((b r).1 : ℤ) * (C.S : ℤ) ^ r.1
    let t : ℝ := (N_t : ℝ) * C.Δt
    ∃ M_int : ℤ,
      C.cComb j q b * C.D₀ + 2 * C.rShift j * C.D₀ * t = (M_int : ℝ) * (2 * Real.pi) := by
  intro N_t t
  have hSp : (0 : ℝ) < (C.S : ℝ) := Nat.cast_pos.mpr C.S_pos
  have hpowp : (0 : ℝ) < (C.S : ℝ) ^ (j.1 + 1) := pow_pos hSp _
  let high_sum : ℤ := ∑ r : Fin (C.d - 1),
    if j.1 + 1 ≤ r.1 then ((b r).1 : ℤ) * (C.S : ℤ) ^ (r.1 - (j.1 + 1)) else 0
  let M_int : ℤ := (q : ℤ) - ((p * C.step₁ : ℕ) : ℤ) * (C.S : ℤ) ^ (C.d - 1 - (j.1 + 1)) +
    high_sum
  refine ⟨M_int, ?_⟩
  have hNt_split : (N_t : ℝ) / (C.S : ℝ) ^ (j.1 + 1) =
      -((p * C.step₁ : ℕ) : ℝ) * (C.S : ℝ) ^ (C.d - 1 - (j.1 + 1)) +
        (high_sum : ℝ) + C.θShift j b := by
    have hterm1 : (C.S : ℝ) ^ (j.1 + 1) *
        (-((p * C.step₁ : ℕ) : ℝ) * (C.S : ℝ) ^ (C.d - 1 - (j.1 + 1))) =
        -((p * C.step₁ : ℕ) : ℝ) * (C.S : ℝ) ^ (C.d - 1) := by
      have hexp : j.1 + 1 + (C.d - 1 - (j.1 + 1)) = C.d - 1 := by omega
      calc (C.S : ℝ) ^ (j.1 + 1) *
            (-((p * C.step₁ : ℕ) : ℝ) * (C.S : ℝ) ^ (C.d - 1 - (j.1 + 1)))
          = -((p * C.step₁ : ℕ) : ℝ) *
              ((C.S : ℝ) ^ (j.1 + 1) * (C.S : ℝ) ^ (C.d - 1 - (j.1 + 1))) := by ring
        _ = -((p * C.step₁ : ℕ) : ℝ) * (C.S : ℝ) ^ (C.d - 1) := by rw [← pow_add, hexp]
    have hterm_hi : (C.S : ℝ) ^ (j.1 + 1) * (high_sum : ℝ) =
        ∑ r : Fin (C.d - 1), if j.1 + 1 ≤ r.1 then ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 else 0 := by
      dsimp [high_sum]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · have hexp : j.1 + 1 + (r.1 - (j.1 + 1)) = r.1 := by omega
        calc (C.S : ℝ) ^ (j.1 + 1) * (((b r).1 : ℝ) * (C.S : ℝ) ^ (r.1 - (j.1 + 1)))
            = ((b r).1 : ℝ) * ((C.S : ℝ) ^ (j.1 + 1) * (C.S : ℝ) ^ (r.1 - (j.1 + 1))) := by ring
          _ = ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 := by rw [← pow_add, hexp]
      · ring
    have hterm_lo : (C.S : ℝ) ^ (j.1 + 1) * C.θShift j b =
        ∑ r : Fin (C.d - 1), if ¬ j.1 + 1 ≤ r.1 then ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 else 0 := by
      have h1 : (C.S : ℝ) ^ (j.1 + 1) * C.θShift j b =
          ∑ r : Fin (j.1 + 1), ((b ⟨r.1, by omega⟩).1 : ℝ) * (C.S : ℝ) ^ r.1 := by
        rw [C.θ_shift_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp : (C.S : ℝ) ^ (j.1 + 1) = (C.S : ℝ) ^ r.1 * (C.S : ℝ) ^ (j.1 + 1 - r.1) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]; field_simp [(pow_pos hSp _).ne']
      rw [h1]; symm; rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun r hr ↦ ⟨r.1, by have hlt : ¬ j.1 + 1 ≤ r.1 := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ ↦ ⟨⟨r.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum_all : (∑ r : Fin (C.d - 1),
        if j.1 + 1 ≤ r.1 then ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 else 0) +
        (∑ r : Fin (C.d - 1),
        if ¬ j.1 + 1 ≤ r.1 then ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 else 0) =
        ∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : j.1 + 1 ≤ r.1 <;> simp [hr]
    have hmul_eq : (N_t : ℝ) = (C.S : ℝ) ^ (j.1 + 1) *
        (-((p * C.step₁ : ℕ) : ℝ) * (C.S : ℝ) ^ (C.d - 1 - (j.1 + 1)) +
          (high_sum : ℝ) + C.θShift j b) := by
      rw [mul_add, mul_add, hterm1, hterm_hi, hterm_lo, add_assoc, hsum_all]
      dsimp [N_t]; push_cast; ring
    rw [hmul_eq, mul_div_cancel_left₀ _ hpowp.ne']
  have hcomb_D : C.cComb j q b * C.D₀ = ((q : ℝ) - C.θShift j b) * (2 * Real.pi) := by
    rw [C.c_comb_def]; field_simp [C.D₀_pos.ne']
  have hshift_D : 2 * C.rShift j * C.D₀ * t =
      ((N_t : ℝ) / (C.S : ℝ) ^ (j.1 + 1)) * (2 * Real.pi) := by
    dsimp [t]; rw [C.R_shift_def, C.Δt_def]; field_simp [C.D₀_pos.ne', hpowp.ne']
  rw [hcomb_D, hshift_D, hNt_split]
  dsimp [M_int]; push_cast; ring

private def sobolevConst (n m : ℕ) (s : ℝ) : ℝ :=
  ((2 * Real.pi) ^ n)⁻¹ * (5 * (n : ℝ)) ^ s * (4 * (4 * Real.pi) ^ (2 * n)) *
    ((64 : ℝ) ^ (m + 1) * (4096 * (n : ℝ)) ^ (n - m - 1))

private lemma sobolevConst_pos {n m : ℕ} (hn : 2 ≤ n) (s : ℝ) : 0 < sobolevConst n m s := by
  have _hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp [sobolevConst]; positivity [Real.pi_pos]

private def packetVol (C : ShiftedCombScale) : ℝ :=
  C.lm ^ C.m * C.L₁ * ((C.M : ℝ) * C.δTooth) ^ (C.d - 1)

private lemma packetVol_pos (C : ShiftedCombScale) : 0 < C.packetVol := by
  have hMp : (0 : ℝ) < (C.M : ℝ) := Nat.cast_pos.mpr C.M_pos
  dsimp [packetVol]; positivity [C.L_m_pos, C.L₁_pos, C.δ_tooth_bounds.1]

private def packetAmp (C : ShiftedCombScale) : ℝ := 2 * (4 * Real.pi) ^ C.n / C.packetVol

private lemma packetAmp_pos (C : ShiftedCombScale) : 0 < C.packetAmp :=
  div_pos (by positivity [Real.pi_pos]) C.packetVol_pos

private def gComb (C : ShiftedCombScale) (j : Fin (C.d - 1)) (y : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 C.M,
    (Set.Ioc (C.rShift j + C.D₀ * (k : ℝ))
      (C.rShift j + C.D₀ * (k : ℝ) + C.δTooth)).indicator (fun _ ↦ (1 : ℂ)) y

private lemma R_shift_bounds (C : ShiftedCombScale) (j : Fin (C.d - 1)) :
    0 < C.rShift j ∧ C.rShift j ≤ C.R / 16 := by
  have hSp : (1 : ℝ) ≤ (C.S : ℝ) := Nat.one_le_cast.mpr C.S_pos
  have hpow : (1 : ℝ) ≤ (C.S : ℝ) ^ (j.1 + 1) := one_le_pow₀ hSp
  rw [C.R_shift_def]
  refine ⟨div_pos (by linarith [C.D₀_pos]) (by positivity), ?_⟩
  exact (div_le_self (by linarith [C.D₀_pos]) hpow).trans (by linarith [C.D₀_bounds.2])

private lemma exists_packet_for_translate (C : ShiftedCombScale) (a : Fin C.m → Fin C.pm) :
    ∃ fa : DispersiveSobolevSpace C.n C.s,
      Integrable (fa : EuclideanSpace ℝ (Fin C.n) → ℂ) volume ∧
      ‖fa‖ ^ 2 ≤ ((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
        C.packetAmp ^ 2 * C.packetVol ∧
      ∀ (x : EuclideanSpace ℝ (Fin C.n)) (t : ℝ),
        ∫ ξ : EuclideanSpace ℝ (Fin C.n),
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * fa ξ =
        (C.packetAmp : ℂ) *
          (∏ l : Fin C.m, ∫ y : ℝ,
            Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn (Sum.inl l)) * y +
              t * y ^ 2 : ℝ) : ℂ)) *
            (Set.Ioc 0 C.lm).indicator
              (fun y ↦ Complex.exp (-(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ)))) y) *
          (∫ y : ℝ,
            Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))) * y +
              t * y ^ 2 : ℝ) : ℂ)) *
            (Set.Ioc C.R (C.R + C.L₁)).indicator (fun _ ↦ (1 : ℂ)) y) *
          (∏ j : Fin (C.d - 1), ∫ y : ℝ,
            Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))) * y +
              t * y ^ 2 : ℝ) : ℂ)) * C.gComb j y) := by
  let S_comb : Fin (C.d - 1) → Set ℝ := fun j ↦
    ⋃ k ∈ Finset.Icc 1 C.M, Set.Ioc (C.rShift j + C.D₀ * (k : ℝ))
      (C.rShift j + C.D₀ * (k : ℝ) + C.δTooth)
  have hcomb_disj : ∀ j (k₁ k₂ : ℕ), k₁ ≠ k₂ →
      Disjoint (Set.Ioc (C.rShift j + C.D₀ * (k₁ : ℝ))
          (C.rShift j + C.D₀ * (k₁ : ℝ) + C.δTooth))
        (Set.Ioc (C.rShift j + C.D₀ * (k₂ : ℝ))
          (C.rShift j + C.D₀ * (k₂ : ℝ) + C.δTooth)) := fun j k₁ k₂ hne ↦ by
    rw [Set.disjoint_left]; intro y hy1 hy2
    have hδD : C.δTooth < C.D₀ :=
      C.δ_tooth_bounds.2.trans_lt (by linarith [C.D₀_bounds.1, Real.pi_gt_three])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [hy1.2, hy2.1, C.D₀_pos]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      nlinarith [hy1.1, hy2.2, C.D₀_pos]
  have hS_comb_vol : ∀ j, volume (S_comb j) = ENNReal.ofReal ((C.M : ℝ) * C.δTooth) := fun j ↦ by
    dsimp [S_comb]
    rw [measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hcomb_disj j k₁ k₂ hne)
      (fun _ _ ↦ measurableSet_Ioc)]
    simp only [Real.volume_Ioc, add_sub_cancel_left, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  let S_g : Fin C.n → Set ℝ := fun i ↦
    match (shiftedCombSplitEquiv C.hmn).symm i with
    | Sum.inl _ => Set.Ioc 0 C.lm
    | Sum.inr (Sum.inl ()) => Set.Ioc C.R (C.R + C.L₁)
    | Sum.inr (Sum.inr j) => S_comb j
  let g : Fin C.n → ℝ → ℂ := fun i ↦
    match (shiftedCombSplitEquiv C.hmn).symm i with
    | Sum.inl l => (Set.Ioc 0 C.lm).indicator
        (fun y ↦ Complex.exp (-(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ))))
    | Sum.inr (Sum.inl ()) => (Set.Ioc C.R (C.R + C.L₁)).indicator (fun _ ↦ (1 : ℂ))
    | Sum.inr (Sum.inr j) => C.gComb j
  have hL_le_R : C.lm ≤ C.R := by
    have h1 : C.R ^ (1 / 2 : ℝ) ≤ C.R := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le C.R_ge_one (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [C.L_m_def]; linarith [C.R_pos]
  have hL1_le_R : C.L₁ ≤ C.R := hL_le_R
  have hS_meas : ∀ i, MeasurableSet (S_g i) := fun i ↦ by
    dsimp [S_g]; cases (shiftedCombSplitEquiv C.hmn).symm i with
    | inl _ => exact measurableSet_Ioc
    | inr u => cases u with
      | inl _ => exact measurableSet_Ioc
      | inr j => exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc
  have hS_fin : ∀ i, volume (S_g i) < ⊤ := fun i ↦ by
    dsimp [S_g]; cases (shiftedCombSplitEquiv C.hmn).symm i with
    | inl _ => rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    | inr u => cases u with
      | inl _ => rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      | inr j => rw [hS_comb_vol j]; exact ENNReal.ofReal_lt_top
  have hS_sub : ∀ i, S_g i ⊆ Set.Icc (-(2 * C.R)) (2 * C.R) := fun i y hy ↦ by
    dsimp [S_g] at hy
    cases h : (shiftedCombSplitEquiv C.hmn).symm i with
    | inl _ =>
      rw [h] at hy; dsimp only at hy
      exact ⟨by linarith [hy.1, C.R_pos], by linarith [hy.2, hL_le_R, C.R_pos]⟩
    | inr u => cases u with
      | inl u' =>
        cases u'; rw [h] at hy; dsimp only at hy
        exact ⟨by linarith [hy.1, C.R_pos], by linarith [hy.2, hL1_le_R]⟩
      | inr j =>
        rw [h] at hy; dsimp only at hy
        rcases Set.mem_iUnion₂.mp hy with ⟨k, hk, hyk⟩
        have hk_le : (k : ℝ) ≤ (C.M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hDk_nn : 0 ≤ C.D₀ * (k : ℝ) := mul_nonneg C.D₀_pos.le (Nat.cast_nonneg _)
        have htop : C.rShift j + C.D₀ * (k : ℝ) + C.δTooth ≤ C.R := by
          have h1 : C.D₀ * (k : ℝ) ≤ (C.M : ℝ) * C.D₀ := by nlinarith [C.D₀_pos]
          linarith [(C.R_shift_bounds j).2, h1, C.M_mul_D₀_bounds.2, C.δ_tooth_bounds.2, C.hR64]
        exact ⟨by linarith [hyk.1, (C.R_shift_bounds j).1, hDk_nn, C.R_pos],
          by linarith [hyk.2, htop, C.R_pos]⟩
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    dsimp [g]; cases (shiftedCombSplitEquiv C.hmn).symm i with
    | inl l =>
      exact (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.measurable_ofReal.comp
          (measurable_const.mul measurable_id))).neg)).indicator measurableSet_Ioc
    | inr u => cases u with
      | inl _ => exact measurable_const.indicator measurableSet_Ioc
      | inr j =>
        exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
  have hg_bd : ∀ i y, ‖g i y‖ ≤ 1 := fun i y ↦ by
    dsimp [g]; cases (shiftedCombSplitEquiv C.hmn).symm i with
    | inl l =>
      by_cases hy : y ∈ Set.Ioc 0 C.lm
      · simp only [Set.indicator_of_mem hy]
        rw [show -(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ)) =
            ((-(C.ym (a l) * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · simp [hy]
    | inr u => cases u with
      | inl _ => by_cases hy : y ∈ Set.Ioc C.R (C.R + C.L₁) <;> simp [hy]
      | inr j =>
        dsimp [gComb]
        by_cases hy : ∃ k ∈ Finset.Icc 1 C.M,
            y ∈ Set.Ioc (C.rShift j + C.D₀ * (k : ℝ))
              (C.rShift j + C.D₀ * (k : ℝ) + C.δTooth)
        · rcases hy with ⟨k, hk, hyk⟩
          rw [Finset.sum_eq_single k (fun k' _ hne ↦ by
            have hnot : y ∉ Set.Ioc (C.rShift j + C.D₀ * (k' : ℝ))
                (C.rShift j + C.D₀ * (k' : ℝ) + C.δTooth) :=
              Set.disjoint_left.mp (hcomb_disj j k k' hne.symm) hyk
            simp [hnot]) (fun h ↦ (h hk).elim)]
          simp [hyk]
        · push Not at hy
          rw [Finset.sum_eq_zero fun k hk ↦ by simp [hy k hk]]
          simp
  have hg_supp : ∀ i y, y ∉ S_g i → g i y = 0 := fun i y hy ↦ by
    dsimp [S_g, g] at hy ⊢
    cases h : (shiftedCombSplitEquiv C.hmn).symm i with
    | inl _ => rw [h] at hy; simp [hy]
    | inr u => cases u with
      | inl u' => cases u'; rw [h] at hy; simp [hy]
      | inr j =>
        rw [h] at hy; dsimp [S_comb] at hy; simp only [Set.mem_iUnion] at hy; push Not at hy
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hy k hk]
  obtain ⟨fa, hfa_int, hfa_norm, hfa_osc⟩ :=
    exists_product_wavePacket C.hs0.le C.packetAmp_pos.le (by linarith [C.R_pos])
      g S_g hS_meas hS_fin hS_sub hg_meas hg_bd hg_supp
  have hvol_prod : ∏ i : Fin C.n, (volume (S_g i)).toReal = C.packetVol := by
    rw [← Fintype.prod_equiv (shiftedCombSplitEquiv C.hmn)
      (fun x ↦ (volume (S_g (shiftedCombSplitEquiv C.hmn x))).toReal)
      (fun i ↦ (volume (S_g i)).toReal) (fun _ ↦ rfl)]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hunit : (∏ x : Unit,
        (volume (S_g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl x))))).toReal) =
        (volume (S_g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))))).toReal :=
      Fintype.prod_unique _
    rw [hunit]
    have h1 : ∏ l : Fin C.m, (volume (S_g (shiftedCombSplitEquiv C.hmn (Sum.inl l)))).toReal =
        C.lm ^ C.m := by simp [S_g, Real.volume_Ioc, C.L_m_pos.le]
    have h2 : (volume (S_g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))))).toReal =
      C.L₁ := by
      simp [S_g, Real.volume_Ioc, C.L₁_pos.le]
    have h3 : ∏ j : Fin (C.n - C.m - 1),
          (volume (S_g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))))).toReal =
        ((C.M : ℝ) * C.δTooth) ^ (C.d - 1) := by
      have hnn : 0 ≤ (C.M : ℝ) * C.δTooth := mul_nonneg (Nat.cast_nonneg _) C.δ_tooth_bounds.1.le
      calc ∏ j : Fin (C.n - C.m - 1),
            (volume (S_g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))))).toReal
          = ∏ _j : Fin (C.n - C.m - 1), ((C.M : ℝ) * C.δTooth) :=
            Finset.prod_congr rfl fun j _ ↦ by
              simp only [S_g, Equiv.symm_apply_apply, hS_comb_vol j, ENNReal.toReal_ofReal hnn]
        _ = ((C.M : ℝ) * C.δTooth) ^ (C.d - 1) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, C.d_def]
    dsimp [packetVol]; rw [h1, h2, h3, ← mul_assoc]
  refine ⟨fa, hfa_int, hvol_prod ▸ hfa_norm, fun x t ↦ ?_⟩
  rw [hfa_osc x t]
  have hprod_osc := Fintype.prod_equiv (shiftedCombSplitEquiv C.hmn)
    (fun u ↦ ∫ y : ℝ, Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn u) * y +
      t * y ^ 2 : ℝ) : ℂ)) * g (shiftedCombSplitEquiv C.hmn u) y)
    (fun i ↦ ∫ y : ℝ, Complex.exp (Complex.I * ((x i * y + t * y ^ 2 : ℝ) : ℂ)) * g i y)
    (fun _ ↦ rfl)
  rw [← hprod_osc, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hunit : (∏ u : Unit, ∫ y : ℝ,
      Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl u))) * y +
        t * y ^ 2 : ℝ) : ℂ)) * g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl u))) y) =
      ∫ y : ℝ, Complex.exp (Complex.I *
        ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))) * y + t * y ^ 2 : ℝ) : ℂ)) *
        g (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))) y := Fintype.prod_unique _
  rw [hunit]; simp only [g, Equiv.symm_apply_apply, ← mul_assoc]; rfl

private lemma sobolev_energy_le (C : ShiftedCombScale) :
    (Fintype.card (Fin C.m → Fin C.pm) : ℝ) *
      (((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
        C.packetAmp ^ 2 * C.packetVol) ≤
    sobolevConst C.n C.m C.s *
      C.R ^ (2 * C.s - (((C.m + 1 : ℕ) : ℝ) / 2 - C.cm +
        ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) := by
  have hR0 : 0 ≤ C.R := C.R_pos.le
  have hnp : (0 : ℝ) < (C.n : ℝ) := C.n_pos_real
  have hK_le : (Fintype.card (Fin C.m → Fin C.pm) : ℝ) ≤ C.R ^ C.cm := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    calc (C.pm : ℝ) ^ C.m ≤ (C.R ^ C.u) ^ C.m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) C.P_m_bounds.2 _
      _ = C.R ^ ((C.m : ℝ) * C.u) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, mul_comm]
      _ = C.R ^ C.cm := by rw [C.m_mul_u]
  have hwt : (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s ≤ (5 * (C.n : ℝ)) ^ C.s * C.R ^ (2 * C.s) := by
    have h1 : 1 + (C.n : ℝ) * (2 * C.R) ^ 2 ≤ (5 * (C.n : ℝ)) * C.R ^ 2 := by
      have hn : (2 : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast C.n_ge_two
      nlinarith [C.hR64]
    calc (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s
        ≤ ((5 * (C.n : ℝ)) * C.R ^ 2) ^ C.s := Real.rpow_le_rpow (by positivity) h1 C.hs0.le
      _ = (5 * (C.n : ℝ)) ^ C.s * (C.R ^ 2) ^ C.s := Real.mul_rpow (by positivity) (sq_nonneg _)
      _ = (5 * (C.n : ℝ)) ^ C.s * C.R ^ (2 * C.s) := by
          rw [← Real.rpow_natCast C.R 2, ← Real.rpow_mul hR0]; push_cast; rfl
  have hV_ge : ((64 : ℝ) ^ (C.m + 1) * (4096 * (C.n : ℝ)) ^ (C.d - 1))⁻¹ *
      C.R ^ (((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ)) ≤ C.packetVol := by
    have hMδ : (4096 * (C.n : ℝ))⁻¹ * C.R ^ (1 - C.ρ) ≤ (C.M : ℝ) * C.δTooth := by
      rw [C.δ_tooth_def]
      have h1 : C.R ^ (1 - C.ρ) / 8 * (1 / (512 * (C.n : ℝ))) ≤
          (C.M : ℝ) * (1 / (512 * (C.n : ℝ))) :=
        mul_le_mul_of_nonneg_right C.M_bounds.1 (by positivity)
      have h2 : (4096 * (C.n : ℝ))⁻¹ * C.R ^ (1 - C.ρ) =
          C.R ^ (1 - C.ρ) / 8 * (1 / (512 * (C.n : ℝ))) := by field_simp [hnp.ne']; ring
      linarith
    have hMδ_pow : ((4096 * (C.n : ℝ)) ^ (C.d - 1))⁻¹ *
        C.R ^ (((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ)) ≤ ((C.M : ℝ) * C.δTooth) ^ (C.d - 1) := by
      have hpow_eq : ((4096 * (C.n : ℝ))⁻¹ * C.R ^ (1 - C.ρ)) ^ (C.d - 1) =
          ((4096 * (C.n : ℝ)) ^ (C.d - 1))⁻¹ * C.R ^ (((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ)) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast (C.R ^ (1 - C.ρ)), ← Real.rpow_mul hR0,
          mul_comm (1 - C.ρ)]
      rw [← hpow_eq]
      exact pow_le_pow_left₀ (by positivity) hMδ _
    have hLm_pow : ((64 : ℝ) ^ (C.m + 1))⁻¹ * C.R ^ (((C.m + 1 : ℕ) : ℝ) / 2) =
        C.lm ^ C.m * C.L₁ := by
      have h1 : ((64 : ℝ) ^ (C.m + 1))⁻¹ = (1 / 64 : ℝ) ^ C.m * (1 / 64 : ℝ) := by
        rw [← pow_succ, one_div, inv_pow]
      have h2 : C.R ^ (((C.m + 1 : ℕ) : ℝ) / 2) =
          (C.R ^ (1 / 2 : ℝ)) ^ C.m * C.R ^ (1 / 2 : ℝ) := by
        rw [← pow_succ, ← Real.rpow_natCast (C.R ^ (1 / 2 : ℝ)), ← Real.rpow_mul hR0]
        congr 1; ring
      rw [C.L_m_def, C.L₁_def, mul_pow, h1, h2]; ring
    dsimp [packetVol]
    calc ((64 : ℝ) ^ (C.m + 1) * (4096 * (C.n : ℝ)) ^ (C.d - 1))⁻¹ *
          C.R ^ (((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))
        = (((64 : ℝ) ^ (C.m + 1))⁻¹ * C.R ^ (((C.m + 1 : ℕ) : ℝ) / 2)) *
            (((4096 * (C.n : ℝ)) ^ (C.d - 1))⁻¹ *
              C.R ^ (((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) := by
          rw [mul_inv, Real.rpow_add C.R_pos]; ring
      _ ≤ (C.lm ^ C.m * C.L₁) * ((C.M : ℝ) * C.δTooth) ^ (C.d - 1) := by
          rw [hLm_pow]
          exact mul_le_mul_of_nonneg_left hMδ_pow (by positivity [C.L_m_pos, C.L₁_pos])
  have hA2V : C.packetAmp ^ 2 * C.packetVol ≤ (4 * (4 * Real.pi) ^ (2 * C.n)) *
      ((64 : ℝ) ^ (C.m + 1) * (4096 * (C.n : ℝ)) ^ (C.d - 1)) *
      C.R ^ (-(((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) := by
    have hEq : C.packetAmp ^ 2 * C.packetVol = (4 * (4 * Real.pi) ^ (2 * C.n)) * C.packetVol⁻¹ := by
      dsimp [packetAmp]; rw [div_pow, mul_pow, ← pow_mul, mul_comm C.n 2]
      field_simp [C.packetVol_pos.ne']; ring
    have hVinv : C.packetVol⁻¹ ≤ ((64 : ℝ) ^ (C.m + 1) * (4096 * (C.n : ℝ)) ^ (C.d - 1)) *
        C.R ^ (-(((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) := by
      have hpos_lhs : 0 < ((64 : ℝ) ^ (C.m + 1) * (4096 * (C.n : ℝ)) ^ (C.d - 1))⁻¹ *
          C.R ^ (((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ)) := by
        positivity [C.R_pos]
      have hinv := inv_anti₀ hpos_lhs hV_ge
      rwa [mul_inv, inv_inv, ← Real.rpow_neg hR0] at hinv
    rw [hEq, mul_assoc (4 * (4 * Real.pi) ^ (2 * C.n))]
    exact mul_le_mul_of_nonneg_left hVinv (by positivity [Real.pi_pos])
  have hstep1 : (Fintype.card (Fin C.m → Fin C.pm) : ℝ) *
      (((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
        (C.packetAmp ^ 2 * C.packetVol)) ≤
      C.R ^ C.cm * (((2 * Real.pi) ^ C.n)⁻¹ *
        ((5 * (C.n : ℝ)) ^ C.s * C.R ^ (2 * C.s)) *
        ((4 * (4 * Real.pi) ^ (2 * C.n)) *
          ((64 : ℝ) ^ (C.m + 1) * (4096 * (C.n : ℝ)) ^ (C.d - 1)) *
          C.R ^ (-(((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))))) := by
    have _hpi : 0 ≤ ((2 * Real.pi) ^ C.n)⁻¹ := by positivity [Real.pi_pos]
    have hA2V_nn : 0 ≤ C.packetAmp ^ 2 * C.packetVol := by positivity [C.packetVol_pos]
    gcongr
  have hexp : C.R ^ C.cm * C.R ^ (2 * C.s) *
      C.R ^ (-(((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) =
      C.R ^ (2 * C.s - (((C.m + 1 : ℕ) : ℝ) / 2 - C.cm +
        ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) := by
    rw [← Real.rpow_add C.R_pos, ← Real.rpow_add C.R_pos]; congr 1; ring
  calc (Fintype.card (Fin C.m → Fin C.pm) : ℝ) *
        (((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
          C.packetAmp ^ 2 * C.packetVol)
      = (Fintype.card (Fin C.m → Fin C.pm) : ℝ) *
          (((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
            (C.packetAmp ^ 2 * C.packetVol)) := by ring
    _ ≤ _ := hstep1
    _ = sobolevConst C.n C.m C.s *
          (C.R ^ C.cm * C.R ^ (2 * C.s) *
            C.R ^ (-(((C.m + 1 : ℕ) : ℝ) / 2 + ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ)))) := by
        dsimp [sobolevConst]; rw [C.d_sub_one_eq]; ring
    _ = _ := by rw [hexp]

private lemma exists_packets_and_cover (C : ShiftedCombScale) :
    ∃ f : Fin (Fintype.card (Fin C.m → Fin C.pm)) → DispersiveSobolevSpace C.n C.s,
      (∀ k, Integrable (f k : EuclideanSpace ℝ (Fin C.n) → ℂ) volume) ∧
      (∑ k, ‖f k‖ ^ 2) ≤ sobolevConst C.n C.m C.s *
        C.R ^ (2 * C.s - (((C.m + 1 : ℕ) : ℝ) / 2 - C.cm +
          ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ))) ∧
      ∀ (i : Fin C.cubeFamily.card) (x : EuclideanSpace ℝ (Fin C.n)),
        x ∈ closedInfCube (C.cubeFamily.center i) C.cubeFamily.radius →
        ∃ (k : Fin (Fintype.card (Fin C.m → Fin C.pm))) (t : ℝ),
          |t| ≤ 1 / C.R ∧
          1 < ‖((2 * Real.pi) ^ C.n : ℝ)⁻¹ •
            ∫ ξ : EuclideanSpace ℝ (Fin C.n),
              Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * f k ξ‖ := by
  choose fa hfa_int hfa_norm hfa_osc using C.exists_packet_for_translate
  let eA := Fintype.equivFin (Fin C.m → Fin C.pm)
  refine ⟨fun k ↦ fa (eA.symm k), fun k ↦ hfa_int (eA.symm k), ?_, ?_⟩
  · calc ∑ k : Fin (Fintype.card (Fin C.m → Fin C.pm)), ‖fa (eA.symm k)‖ ^ 2
        ≤ ∑ _k : Fin (Fintype.card (Fin C.m → Fin C.pm)),
            ((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
              C.packetAmp ^ 2 * C.packetVol :=
          Finset.sum_le_sum fun k _ ↦ hfa_norm (eA.symm k)
      _ = (Fintype.card (Fin C.m → Fin C.pm) : ℝ) *
            (((2 * Real.pi) ^ C.n)⁻¹ * (1 + (C.n : ℝ) * (2 * C.R) ^ 2) ^ C.s *
              C.packetAmp ^ 2 * C.packetVol) := by simp
      _ ≤ _ := C.sobolev_energy_le
  · intro i x hx
    let idx : Idx C := (Fintype.equivFin (Idx C)).symm i
    let a : Fin C.m → Fin C.pm := fun l ↦ (idx.1 l).1
    let p_idx : Fin C.P₁ := idx.2.1.1
    let p_nat : ℕ := C.pMin + p_idx.1
    let b : Fin (C.d - 1) → Fin C.S := idx.2.2.2
    let N_t : ℤ := -((p_nat * C.step₁ : ℕ) : ℤ) * (C.S : ℤ) ^ (C.d - 1) +
      ∑ r : Fin (C.d - 1), ((b r).1 : ℤ) * (C.S : ℤ) ^ r.1
    let t : ℝ := (N_t : ℝ) * C.Δt
    have hsum_b : 0 ≤ ∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 ∧
        ∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 < (C.S : ℝ) ^ (C.d - 1) := by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
      exact_mod_cast baseS_sum_lt b
    have hΔt_pos : 0 < C.Δt := div_pos (by positivity [Real.pi_pos]) (sq_pos_of_pos C.D₀_pos)
    have ht_eq : 2 * C.R * t = -C.x1Center p_idx +
        2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt := by
      dsimp [t, N_t, p_nat]; rw [C.x₁_center_def, C.H₁_def, C.h₁_def, C.Δt_blk_def]; push_cast; ring
    have ht_abs : |t| ≤ 1 / C.R := by
      have h2Rt : |2 * C.R * t| ≤ 1 := by
        rw [ht_eq]
        have hx1 := C.x₁_center_bounds p_idx
        have hblk : 2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt ≤
            C.H₁ := by
          have h1 : (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt ≤ C.ΔtBlk := by
            rw [C.Δt_blk_def]; exact mul_le_mul_of_nonneg_right hsum_b.2.le hΔt_pos.le
          have h2 : C.h₁ ≤ C.H₁ := by
            rw [C.H₁_def]; have : (1 : ℝ) ≤ (C.step₁ : ℝ) := by exact_mod_cast le_max_left 1 _
            nlinarith [C.h₁_pos]
          have h3 : 2 * C.R * ((∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt) ≤
              C.h₁ := by
            rw [C.h₁_def]; exact mul_le_mul_of_nonneg_left h1 (by linarith [C.R_pos])
          linarith [show 2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt =
            2 * C.R * ((∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt) by ring]
        have hnn : 0 ≤ 2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt :=
          mul_nonneg (mul_nonneg (by linarith [C.R_pos]) hsum_b.1) hΔt_pos.le
        rw [abs_le]; constructor <;> linarith [C.H₁_le_sixteenth]
      rw [abs_mul, abs_of_pos (by linarith [C.R_pos] : 0 < 2 * C.R)] at h2Rt
      rw [le_div_iff₀ C.R_pos]; linarith
    refine ⟨eA a, t, ht_abs, ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply, hfa_osc a x t, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos (by positivity [Real.pi_pos]) C.n)),
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg C.packetAmp_pos.le,
      norm_prod, norm_prod]
    have h4ρ_ne : 4 * C.ρR ≠ 0 := by linarith [C.ρ_R_pos]
    have hm_ge : ∀ l : Fin C.m, C.lm / 2 ≤
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn (Sum.inl l)) * y +
            t * y ^ 2 : ℝ) : ℂ)) *
          (Set.Ioc 0 C.lm).indicator
            (fun y ↦ Complex.exp (-(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ)))) y‖ := fun l ↦ by
      set xl := x (shiftedCombSplitEquiv C.hmn (Sum.inl l))
      have heq_int : (∫ y : ℝ, Complex.exp (Complex.I * ((xl * y + t * y ^ 2 : ℝ) : ℂ)) *
          (Set.Ioc 0 C.lm).indicator
            (fun y ↦ Complex.exp (-(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ)))) y) =
          ∫ y in Set.Ioc 0 C.lm,
            Complex.exp (Complex.I * (((xl - C.ym (a l)) * y + t * y ^ 2 : ℝ) : ℂ)) := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Set.Ioc 0 C.lm
        · simp only [Set.indicator_of_mem hy, ← Complex.exp_add]; congr 1; push_cast; ring
        · simp [hy]
      rw [heq_int]
      have hdist : |xl - C.ym (a l)| ≤ C.wm := by
        have hxi := abs_le.mp (mem_closedInfCube_iff.mp hx
          (shiftedCombSplitEquiv C.hmn (Sum.inl l)))
        simp only [cubeFamily_center, cubeFamily_radius] at hxi
        rw [show (Fintype.equivFin (Idx C)).symm i = idx from rfl, C.rawCenter_inl] at hxi
        have hq_le : ((idx.1 l).2.1 : ℝ) + 1 ≤ (C.qm : ℝ) := by exact_mod_cast (idx.1 l).2.2
        have hq_hi : ((idx.1 l).2.1 : ℝ) * (4 * C.ρR) ≤ C.wm - 4 * C.ρR := by
          calc ((idx.1 l).2.1 : ℝ) * (4 * C.ρR)
              ≤ ((C.qm : ℝ) - 1) * (4 * C.ρR) := by nlinarith [C.ρ_R_pos]
            _ ≤ (C.wm / (4 * C.ρR) - 1) * (4 * C.ρR) := by nlinarith [C.Q_m_bounds.2, C.ρ_R_pos]
            _ = C.wm - 4 * C.ρR := by rw [sub_mul, div_mul_cancel₀ _ h4ρ_ne, one_mul]
        have h4ρ : 4 * C.ρR ≤ C.wm := by
          have h1 : (1 : ℝ) ≤ (C.qm : ℝ) := Nat.one_le_cast.mpr C.Q_m_pos
          exact (one_le_div (by linarith [C.ρ_R_pos])).mp (h1.trans C.Q_m_bounds.2)
        have hq_nn : 0 ≤ ((idx.1 l).2.1 : ℝ) * (4 * C.ρR) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [C.ρ_R_pos])
        rw [C.c_m_coord_def] at hxi; dsimp [a] at hxi ⊢
        rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2]
      have h := norm_integral_exp_Ioc_ge (a := 0) (b := C.lm) (c₀ := 0)
        (φ := fun y ↦ (xl - C.ym (a l)) * y + t * y ^ 2) C.L_m_pos.le
        ((measurable_const.mul measurable_id).add
          (measurable_const.mul (measurable_id.pow_const 2)))
        (fun y hy ↦ by
          rw [sub_zero]
          have h1 : |(xl - C.ym (a l)) * y| ≤ 1 / 16 := by
            rw [abs_mul, abs_of_pos hy.1]
            calc |xl - C.ym (a l)| * y
                ≤ C.wm * C.lm := mul_le_mul hdist hy.2 hy.1.le (le_trans (abs_nonneg _) hdist)
              _ ≤ (1 / (16 * C.lm)) * C.lm :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) C.L_m_pos.le
              _ = 1 / 16 := by field_simp [C.L_m_pos.ne']
          have h2 : |t * y ^ 2| ≤ 1 / 4096 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
            have hy2 : y ^ 2 ≤ C.lm ^ 2 := sq_le_sq.mpr
              (by rw [abs_of_pos hy.1, abs_of_pos C.L_m_pos]; exact hy.2)
            have hLm2 : C.lm ^ 2 = C.R / 4096 := by
              rw [C.L_m_def, mul_pow, ← Real.rpow_natCast (C.R ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_mul C.R_pos.le]
              norm_num; ring
            calc |t| * y ^ 2 ≤ (1 / C.R) * (C.R / 4096) :=
                  mul_le_mul ht_abs (hLm2 ▸ hy2) (sq_nonneg _) (by positivity [C.R_pos])
              _ = 1 / 4096 := by field_simp [C.R_pos.ne']
          exact (abs_add_le _ _).trans (by linarith))
      simpa [sub_zero] using h
    have hlong_ge : C.L₁ / 2 ≤
        ‖∫ y : ℝ, Complex.exp (Complex.I *
            ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))) * y + t * y ^ 2 : ℝ) : ℂ)) *
          (Set.Ioc C.R (C.R + C.L₁)).indicator (fun _ ↦ (1 : ℂ)) y‖ := by
      set x₁ := x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ())))
      have heq_int : (∫ y : ℝ, Complex.exp (Complex.I * ((x₁ * y + t * y ^ 2 : ℝ) : ℂ)) *
            (Set.Ioc C.R (C.R + C.L₁)).indicator (fun _ ↦ (1 : ℂ)) y) =
          ∫ y in Set.Ioc C.R (C.R + C.L₁),
            Complex.exp (Complex.I * ((x₁ * y + t * y ^ 2 : ℝ) : ℂ)) := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Set.Ioc C.R (C.R + C.L₁) <;> simp [hy]
      rw [heq_int]
      have hdist : |x₁ - C.x1Center p_idx| ≤ C.w₁ := by
        have hxi := abs_le.mp (mem_closedInfCube_iff.mp hx
          (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))))
        simp only [cubeFamily_center, cubeFamily_radius] at hxi
        rw [show (Fintype.equivFin (Idx C)).symm i = idx from rfl, C.rawCenter_long] at hxi
        have hq_le : (idx.2.1.2.1 : ℝ) + 1 ≤ (C.Q₁ : ℝ) := by exact_mod_cast idx.2.1.2.2
        have hq_hi : (idx.2.1.2.1 : ℝ) * (4 * C.ρR) ≤ C.w₁ - 4 * C.ρR := by
          calc (idx.2.1.2.1 : ℝ) * (4 * C.ρR)
              ≤ ((C.Q₁ : ℝ) - 1) * (4 * C.ρR) := by nlinarith [C.ρ_R_pos]
            _ ≤ (C.w₁ / (4 * C.ρR) - 1) * (4 * C.ρR) := by nlinarith [C.Q₁_bounds.2, C.ρ_R_pos]
            _ = C.w₁ - 4 * C.ρR := by rw [sub_mul, div_mul_cancel₀ _ h4ρ_ne, one_mul]
        have h4ρ : 4 * C.ρR ≤ C.w₁ :=
          (one_le_div (by linarith [C.ρ_R_pos])).mp
            ((Nat.one_le_cast.mpr C.Q₁_pos).trans C.Q₁_bounds.2)
        have hq_nn : 0 ≤ (idx.2.1.2.1 : ℝ) * (4 * C.ρR) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith [C.ρ_R_pos])
        rw [C.c₁_coord_def] at hxi; dsimp [p_idx] at hxi ⊢
        rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2]
      have hlin_bd : |x₁ + 2 * C.R * t| * C.L₁ ≤ 1 / 8 := by
        have hblk_bd : |2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt| *
            C.L₁ ≤ 1 / 16 := by
          rcases eq_or_lt_of_le C.hκ0 with hκ | hκ
          · have hS1 : C.S = 1 := by simp [C.S_def, ← hκ]
            have hzero : ∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1 = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by
                have : (b r).1 = 0 := by have := (b r).2; omega
                simp [this]
            rw [hzero]; norm_num
          · have hnn : 0 ≤
              2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt :=
              mul_nonneg (mul_nonneg (by linarith [C.R_pos]) hsum_b.1) hΔt_pos.le
            rw [abs_of_nonneg hnn]
            have h1 : 2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt ≤
                C.h₁ := by
              rw [C.h₁_def, C.Δt_blk_def]
              have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_b.2.le hΔt_pos.le)
                (by linarith [C.R_pos] : 0 ≤ 2 * C.R)
              linarith
            calc 2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt * C.L₁
                ≤ C.h₁ * C.L₁ := mul_le_mul_of_nonneg_right h1 C.L₁_pos.le
              _ ≤ 4 * Real.pi * C.R ^ (-(2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ)) *
                    ((1 / 64 : ℝ) * C.R ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right C.h₁_le C.L₁_pos.le
              _ = (Real.pi / 16) * C.R ^ (3 / 2 + ((C.n - C.m - 1 : ℕ) : ℝ) * C.κ - 2 * C.ρ) := by
                  have hr : C.R ^ (-(2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ)) *
                      C.R ^ (1 / 2 : ℝ) =
                      C.R ^ (3 / 2 + ((C.n - C.m - 1 : ℕ) : ℝ) * C.κ - 2 * C.ρ) := by
                    rw [← Real.rpow_add C.R_pos, d_sub_one_eq]; congr 1; ring
                  calc _ = (Real.pi / 16) * (C.R ^ (-(2 * C.ρ - 1 - ((C.d - 1 : ℕ) : ℝ) * C.κ)) *
                        C.R ^ (1 / 2 : ℝ)) := by ring
                    _ = _ := by rw [hr]
              _ ≤ 1 / 16 := C.hR_κ_time hκ
        have htri : |x₁ + 2 * C.R * t| ≤ |x₁ - C.x1Center p_idx| +
            |2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt| := by
          rw [ht_eq, show x₁ + (-C.x1Center p_idx +
            2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt) =
            (x₁ - C.x1Center p_idx) +
            2 * C.R * (∑ r : Fin (C.d - 1), ((b r).1 : ℝ) * (C.S : ℝ) ^ r.1) * C.Δt by ring]
          exact abs_add_le _ _
        have hw1L : C.w₁ * C.L₁ = 1 / 32 := by rw [C.w₁_def]; field_simp [C.L₁_pos.ne']
        nlinarith [C.L₁_pos]
      have h := norm_integral_exp_Ioc_ge (a := C.R) (b := C.R + C.L₁)
        (c₀ := x₁ * C.R + t * C.R ^ 2) (φ := fun y ↦ x₁ * y + t * y ^ 2)
        (by linarith [C.L₁_pos])
        ((measurable_const.mul measurable_id).add
          (measurable_const.mul (measurable_id.pow_const 2)))
        (fun y hy ↦ by
          have hv0 : 0 < y - C.R := by linarith [hy.1]
          have hv1 : y - C.R ≤ C.L₁ := by linarith [hy.2]
          have hid : x₁ * y + t * y ^ 2 - (x₁ * C.R + t * C.R ^ 2) =
              (x₁ + 2 * C.R * t) * (y - C.R) + t * (y - C.R) ^ 2 := by ring
          rw [hid]
          have h1 : |(x₁ + 2 * C.R * t) * (y - C.R)| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hv0]
            exact (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)).trans hlin_bd
          have h2 : |t * (y - C.R) ^ 2| ≤ 1 / 4096 := by
            rw [abs_mul, abs_of_nonneg (a := (y - C.R) ^ 2) (sq_nonneg _)]
            have hv2 : (y - C.R) ^ 2 ≤ C.L₁ ^ 2 := sq_le_sq.mpr
              (by rw [abs_of_pos hv0, abs_of_pos C.L₁_pos]; exact hv1)
            have hL12 : C.L₁ ^ 2 = C.R / 4096 := by
              rw [C.L₁_def, mul_pow, ← Real.rpow_natCast (C.R ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_mul C.R_pos.le]
              norm_num; ring
            calc |t| * (y - C.R) ^ 2 ≤ (1 / C.R) * (C.R / 4096) :=
                  mul_le_mul ht_abs (hL12 ▸ hv2) (sq_nonneg _) (by positivity [C.R_pos])
              _ = 1 / 4096 := by field_simp [C.R_pos.ne']
          exact (abs_add_le _ _).trans (by linarith))
      simpa [add_sub_cancel_left] using h
    have hcomb_ge : ∀ j : Fin (C.d - 1), (C.M : ℝ) * C.δTooth / 2 ≤
        ‖∫ y : ℝ, Complex.exp (Complex.I *
            ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))) * y + t * y ^ 2 : ℝ) : ℂ)) *
          C.gComb j y‖ := fun j ↦ by
      set xj := x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j)))
      let q_nat : ℕ := C.qLo + (idx.2.2.1 j).1
      obtain ⟨M_int, hM_int⟩ := C.comb_phase_decomp p_nat b j q_nat
      have hxj_dist : |xj - C.cComb j q_nat b| ≤ C.ρR := by
        have hxi := mem_closedInfCube_iff.mp hx (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j)))
        simp only [cubeFamily_center, cubeFamily_radius] at hxi
        rw [show (Fintype.equivFin (Idx C)).symm i = idx from rfl, C.rawCenter_comb] at hxi
        exact hxi
      have hxj_abs : |xj| ≤ 1 := by
        have hc := C.c_comb_bounds j (idx.2.2.1 j) b
        have h1 := abs_le.mp hxj_dist
        rw [abs_le]; constructor <;> linarith [hc.1, hc.2, C.ρ_R_le_eighth]
      refine norm_integral_comb_ge C.δ_tooth_bounds.1
        (a := fun k ↦ C.rShift j + C.D₀ * (k : ℝ))
        (c₀ := xj * C.rShift j + t * (C.rShift j) ^ 2)
        (m_k := fun k ↦ (k : ℤ) * M_int + ((k : ℤ) ^ 2) * N_t) fun k hk v hv ↦ ?_
      have hk_le : (k : ℝ) ≤ (C.M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hDt : C.D₀ ^ 2 * t = (N_t : ℝ) * (2 * Real.pi) := by
        dsimp [t]; rw [C.Δt_def]; field_simp [C.D₀_pos.ne']
      have hid : xj * (C.rShift j + C.D₀ * (k : ℝ) + v) +
          t * (C.rShift j + C.D₀ * (k : ℝ) + v) ^ 2 -
          (xj * C.rShift j + t * (C.rShift j) ^ 2) -
          (((k : ℤ) * M_int + ((k : ℤ) ^ 2) * N_t : ℤ) : ℝ) * (2 * Real.pi) =
          (k : ℝ) * (xj - C.cComb j q_nat b) * C.D₀ +
            v * (xj + 2 * t * (C.rShift j + C.D₀ * (k : ℝ))) + t * v ^ 2 := by
        push_cast
        have h1 : (k : ℝ) * (xj * C.D₀ + 2 * C.rShift j * C.D₀ * t) -
            (k : ℝ) * (M_int : ℝ) * (2 * Real.pi) =
            (k : ℝ) * (xj - C.cComb j q_nat b) * C.D₀ := by
          calc (k : ℝ) * (xj * C.D₀ + 2 * C.rShift j * C.D₀ * t) -
                (k : ℝ) * (M_int : ℝ) * (2 * Real.pi)
              = (k : ℝ) * (xj * C.D₀ + 2 * C.rShift j * C.D₀ * t -
                  (M_int : ℝ) * (2 * Real.pi)) := by ring
            _ = _ := by rw [← hM_int]; ring
        have h2 : (k : ℝ) ^ 2 * (C.D₀ ^ 2 * t) - (k : ℝ) ^ 2 * (N_t : ℝ) * (2 * Real.pi) = 0 := by
          rw [hDt]; ring
        linarith
      rw [hid]
      have hMp : (0 : ℝ) < (C.M : ℝ) := Nat.cast_pos.mpr C.M_pos
      have hD0_nn : 0 ≤ C.D₀ := C.D₀_pos.le
      have hterm1 : |(k : ℝ) * (xj - C.cComb j q_nat b) * C.D₀| ≤ 1 / 256 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos C.D₀_pos]
        calc (k : ℝ) * |xj - C.cComb j q_nat b| * C.D₀
            ≤ (C.M : ℝ) * C.ρR * C.D₀ := by gcongr
          _ = 1 / 256 := by rw [C.ρ_R_def]; field_simp [hMp.ne', C.D₀_pos.ne']
      have hterm2 : |v * (xj + 2 * t * (C.rShift j + C.D₀ * (k : ℝ)))| ≤ 3 / 1024 := by
        have hbase_le : C.rShift j + C.D₀ * (k : ℝ) ≤ C.R := by
          have h1 : C.D₀ * (k : ℝ) ≤ (C.M : ℝ) * C.D₀ := by nlinarith [C.D₀_pos]
          linarith [(C.R_shift_bounds j).2, h1, C.M_mul_D₀_bounds.2, C.R_pos]
        have hbase_nn : 0 ≤ C.rShift j + C.D₀ * (k : ℝ) :=
          add_nonneg (C.R_shift_bounds j).1.le (mul_nonneg C.D₀_pos.le (Nat.cast_nonneg _))
        have hinner : |xj + 2 * t * (C.rShift j + C.D₀ * (k : ℝ))| ≤ 3 := by
          have h2t : |2 * t * (C.rShift j + C.D₀ * (k : ℝ))| ≤ 2 := by
            have h2R_nn : 0 ≤ 2 * (1 / C.R) := by positivity [C.R_pos]
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hbase_nn]
            calc 2 * |t| * (C.rShift j + C.D₀ * (k : ℝ))
                ≤ 2 * (1 / C.R) * C.R := by gcongr
              _ = 2 := by field_simp [C.R_pos.ne']
          exact (abs_add_le _ _).trans (by linarith)
        rw [abs_mul, abs_of_pos hv.1]
        calc v * |xj + 2 * t * (C.rShift j + C.D₀ * (k : ℝ))|
            ≤ C.δTooth * 3 := mul_le_mul hv.2 hinner (abs_nonneg _) C.δ_tooth_bounds.1.le
          _ ≤ 3 / 1024 := by linarith [C.δ_tooth_bounds.2]
      have hterm3 : |t * v ^ 2| ≤ 1 / 64 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
        have hv1 : v ≤ 1 := hv.2.trans (by linarith [C.δ_tooth_bounds.2])
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1]
        have ht64 : |t| ≤ 1 / 64 := ht_abs.trans (by
          rw [div_le_div_iff₀ C.R_pos (by norm_num)]; linarith [C.hR64])
        nlinarith [abs_nonneg t]
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
    have hprod_m : (C.lm / 2) ^ C.m ≤ ∏ l : Fin C.m,
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((x (shiftedCombSplitEquiv C.hmn (Sum.inl l)) * y +
            t * y ^ 2 : ℝ) : ℂ)) *
          (Set.Ioc 0 C.lm).indicator
            (fun y ↦ Complex.exp (-(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ)))) y‖ := by
      calc (C.lm / 2) ^ C.m = ∏ _l : Fin C.m, (C.lm / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ by linarith [C.L_m_pos])
            (fun l _ ↦ hm_ge l)
    have hprod_comb : ((C.M : ℝ) * C.δTooth / 2) ^ (C.d - 1) ≤ ∏ j : Fin (C.d - 1),
        ‖∫ y : ℝ, Complex.exp (Complex.I *
            ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))) * y + t * y ^ 2 : ℝ) : ℂ)) *
          C.gComb j y‖ := by
      calc ((C.M : ℝ) * C.δTooth / 2) ^ (C.d - 1) =
            ∏ _j : Fin (C.d - 1), ((C.M : ℝ) * C.δTooth / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ by positivity [C.δ_tooth_bounds.1])
            (fun j _ ↦ hcomb_ge j)
    have htot : 2 ≤ ((2 * Real.pi) ^ C.n)⁻¹ * (C.packetAmp * (C.lm / 2) ^ C.m * (C.L₁ / 2) *
        ((C.M : ℝ) * C.δTooth / 2) ^ (C.d - 1)) := by
      have hn_sum : C.m + 1 + (C.d - 1) = C.n := by rw [C.d_def]; have := C.hmn; omega
      have hV_half : (C.lm / 2) ^ C.m * (C.L₁ / 2) * ((C.M : ℝ) * C.δTooth / 2) ^ (C.d - 1) =
          C.packetVol / (2 : ℝ) ^ C.n := by
        dsimp [packetVol]; rw [div_pow, div_pow]
        have h2pow : (2 : ℝ) ^ C.m * 2 * (2 : ℝ) ^ (C.d - 1) = (2 : ℝ) ^ C.n := by
          rw [← pow_succ, ← pow_add, hn_sum]
        calc C.lm ^ C.m / 2 ^ C.m * (C.L₁ / 2) *
              (((C.M : ℝ) * C.δTooth) ^ (C.d - 1) / 2 ^ (C.d - 1))
            = (C.lm ^ C.m * C.L₁ * ((C.M : ℝ) * C.δTooth) ^ (C.d - 1)) /
                ((2 : ℝ) ^ C.m * 2 * (2 : ℝ) ^ (C.d - 1)) := by ring
          _ = _ := by rw [h2pow]
      have h4pi : (4 * Real.pi) ^ C.n = (2 : ℝ) ^ C.n * (2 * Real.pi) ^ C.n := by
        rw [← mul_pow]; congr 1; ring
      rw [mul_assoc C.packetAmp, mul_assoc C.packetAmp, hV_half]
      dsimp [packetAmp]; rw [h4pi]
      have hpi_ne : (2 * Real.pi) ^ C.n ≠ 0 := (pow_pos (by positivity [Real.pi_pos]) _).ne'
      have h2_ne : (2 : ℝ) ^ C.n ≠ 0 := (pow_pos two_pos _).ne'
      field_simp [C.packetVol_pos.ne', hpi_ne, h2_ne]; exact le_rfl
    have hmono : ((2 * Real.pi) ^ C.n)⁻¹ * (C.packetAmp * (C.lm / 2) ^ C.m * (C.L₁ / 2) *
          ((C.M : ℝ) * C.δTooth / 2) ^ (C.d - 1)) ≤
        ((2 * Real.pi) ^ C.n)⁻¹ * (C.packetAmp *
          (∏ l : Fin C.m, ‖∫ y : ℝ, Complex.exp (Complex.I *
            ((x (shiftedCombSplitEquiv C.hmn (Sum.inl l)) * y + t * y ^ 2 : ℝ) : ℂ)) *
            (Set.Ioc 0 C.lm).indicator
              (fun y ↦ Complex.exp (-(Complex.I * ((C.ym (a l) * y : ℝ) : ℂ)))) y‖) *
          ‖∫ y : ℝ, Complex.exp (Complex.I *
            ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ()))) * y + t * y ^ 2 : ℝ) : ℂ)) *
            (Set.Ioc C.R (C.R + C.L₁)).indicator (fun _ ↦ (1 : ℂ)) y‖ *
          (∏ j : Fin (C.d - 1), ‖∫ y : ℝ, Complex.exp (Complex.I *
            ((x (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j))) * y + t * y ^ 2 : ℝ) : ℂ)) *
            C.gComb j y‖)) := by
      have hL1p : 0 ≤ C.L₁ / 2 := by linarith [C.L₁_pos]
      have hAp : 0 ≤ C.packetAmp := C.packetAmp_pos.le
      have hMδp : 0 ≤ ((C.M : ℝ) * C.δTooth / 2) ^ (C.d - 1) := by positivity [C.δ_tooth_bounds.1]
      gcongr
    linarith

/-! ### Section 2: Frostman Cube-Counting Bound -/

private def frostmanConst (n m : ℕ) (α' : ℝ) : ℝ :=
  (64 : ℝ) ^ α' * (3072 : ℝ) ^ m * 2560 * (192 : ℝ) ^ (n - m - 1)

private lemma frostmanConst_ge_one (n m : ℕ) {α' : ℝ} (hα'0 : 0 < α') :
    1 ≤ frostmanConst n m α' := by
  have h1 : (1 : ℝ) ≤ (64 : ℝ) ^ α' := Real.one_le_rpow (by norm_num) hα'0.le
  have h2 : (1 : ℝ) ≤ (3072 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (192 : ℝ) ^ (n - m - 1) := one_le_pow₀ (by norm_num)
  dsimp [frostmanConst]
  calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
    _ ≤ (64 : ℝ) ^ α' * (3072 : ℝ) ^ m * 2560 * (192 : ℝ) ^ (n - m - 1) := by gcongr; norm_num

private lemma min_one_rpow_half_mul (C : ShiftedCombScale) {r θ : ℝ}
    (hr : r ≤ C.R ^ (-θ)) :
    min (1 : ℝ) (C.R ^ (1 / 2 : ℝ) * r) ≤ C.R ^ (-max 0 (θ - 1 / 2)) := by
  rcases le_or_gt θ (1 / 2) with hle | hgt
  · rw [max_eq_left (by linarith), neg_zero, Real.rpow_zero]; exact min_le_left _ _
  · rw [max_eq_right (by linarith)]
    calc min (1 : ℝ) (C.R ^ (1 / 2 : ℝ) * r)
        ≤ C.R ^ (1 / 2 : ℝ) * r := min_le_right _ _
      _ ≤ C.R ^ (1 / 2 : ℝ) * C.R ^ (-θ) :=
          mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg C.R_pos.le _)
      _ = C.R ^ (-(θ - 1 / 2)) := by rw [← Real.rpow_add C.R_pos]; congr 1; ring

private lemma card_m_coord_le (C : ShiftedCombScale) {z r θ : ℝ}
    (hr_lo : C.ρR ≤ r) (hr_eff : r ≤ C.R ^ (-θ)) :
    ((@Finset.filter (Fin C.pm × Fin C.qm)
        (fun pq ↦ |C.cmCoord pq.1 pq.2 - z| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ((C.pm : ℝ) * (C.qm : ℝ)) *
        (3072 * C.R ^ (-(min θ C.u + max 0 (θ - 1 / 2)))) := by
  have hPm_p : (0 : ℝ) < (C.pm : ℝ) := Nat.cast_pos.mpr C.P_m_pos
  have hQm_p : (0 : ℝ) < (C.qm : ℝ) := Nat.cast_pos.mpr C.Q_m_pos
  have hρ_pos := C.ρ_R_pos
  have hL : 0 ≤ r + C.ρR := by linarith
  have hwm_nn : 0 ≤ C.wm := le_trans (by positivity [C.R_pos]) C.w_m_bounds.1
  have hts := card_twoScale_in_Icc_le C.ym C.cmCoord
    (Δ_a := 1 / (2 * (C.pm : ℝ))) (Δ_b := 4 * C.ρR) (w := C.wm) (z := z) (L := r + C.ρR)
    (by positivity) (by linarith) hwm_nn hL
    (fun a q ↦ by
      rw [C.c_m_coord_def, add_sub_cancel_left, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
      exact C.q_mul_four_ρ_le_wm q)
    (fun a₁ a₂ ha ↦ C.y_m_sep ha)
    (fun a q₁ q₂ hq ↦ by
      have h1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
        have : (q₁.1 : ℤ) ≠ (q₂.1 : ℤ) := fun h ↦ hq (Fin.ext (by exact_mod_cast h))
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
      rw [C.c_m_coord_def, C.c_m_coord_def]
      rw [show C.ym a + (q₁.1 : ℝ) * (4 * C.ρR) - (C.ym a + (q₂.1 : ℝ) * (4 * C.ρR)) =
          ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * (4 * C.ρR) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < 4 * C.ρR)]
      exact le_mul_of_one_le_left (by linarith) h1)
  simp only [Fintype.card_fin] at hts
  have ha_bd : min (C.pm : ℝ) (1 + 2 * (r + C.ρR + C.wm) / (1 / (2 * (C.pm : ℝ)))) ≤
      (C.pm : ℝ) * (24 * C.R ^ (-min θ C.u)) := by
    have h4Pw : 4 * (C.pm : ℝ) * C.wm ≤ 1 / 2 := by
      have hwm : C.wm ≤ 1 / (8 * (C.pm : ℝ)) := min_le_left _ _
      calc 4 * (C.pm : ℝ) * C.wm ≤ 4 * (C.pm : ℝ) * (1 / (8 * (C.pm : ℝ))) := by gcongr
        _ = 1 / 2 := by field_simp [hPm_p.ne']; ring
    have hRu_inv : (C.pm : ℝ)⁻¹ ≤ 2 * C.R ^ (-C.u) := by
      have hprod : C.R ^ C.u * C.R ^ (-C.u) = 1 := by rw [← Real.rpow_add C.R_pos]; simp
      rw [inv_le_iff_one_le_mul₀ hPm_p]
      nlinarith [C.P_m_bounds.1, hprod, Real.rpow_pos_of_pos C.R_pos (-C.u)]
    have h1 : 1 + 2 * (r + C.ρR + C.wm) / (1 / (2 * (C.pm : ℝ))) ≤
        (C.pm : ℝ) * (8 * r + 16 * C.R ^ (-C.u)) := by
      have heq : 2 * (r + C.ρR + C.wm) / (1 / (2 * (C.pm : ℝ))) =
          4 * (C.pm : ℝ) * (r + C.ρR) + 4 * (C.pm : ℝ) * C.wm := by
        field_simp [hPm_p.ne']; ring
      have hPm_inv : 1 ≤ (C.pm : ℝ) * (2 * C.R ^ (-C.u)) := by
        rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hPm_p).mp hRu_inv
      rw [heq]; nlinarith [C.P_m_bounds.1, Real.rpow_pos_of_pos C.R_pos (-C.u)]
    have h2 : 8 * r + 16 * C.R ^ (-C.u) ≤ 24 * C.R ^ (-min θ C.u) := by
      have hr1 : r ≤ C.R ^ (-min θ C.u) :=
        hr_eff.trans (Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_left _ _)))
      have hu1 : C.R ^ (-C.u) ≤ C.R ^ (-min θ C.u) :=
        Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_right _ _))
      linarith
    exact (min_le_right _ _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hPm_p.le))
  have hb_bd : min (C.qm : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) ≤
      (C.qm : ℝ) * (128 * C.R ^ (-max 0 (θ - 1 / 2))) := by
    have hfrac : 1 + 2 * (r + C.ρR) / (4 * C.ρR) ≤
      128 * (C.qm : ℝ) * (C.R ^ (1 / 2 : ℝ) * r) := by
      have h1 : 1 + 2 * (r + C.ρR) / (4 * C.ρR) ≤ 2 * (r / C.ρR) := by
        have hle1 : 1 ≤ r / C.ρR := (one_le_div hρ_pos).mpr hr_lo
        have heq : 2 * (r + C.ρR) / (4 * C.ρR) = (r / C.ρR) / 2 + 1 / 2 := by
          field_simp [hρ_pos.ne']; ring
        linarith
      have hprod : C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add C.R_pos]; norm_num
      have hQm_lo : (1 / 64 : ℝ) * C.R ^ (-1 / 2 : ℝ) / C.ρR ≤ (C.qm : ℝ) := by
        calc (1 / 64 : ℝ) * C.R ^ (-1 / 2 : ℝ) / C.ρR
            = ((1 / 8 : ℝ) * C.R ^ (-1 / 2 : ℝ)) / (8 * C.ρR) := by ring
          _ ≤ C.wm / (8 * C.ρR) := div_le_div_of_nonneg_right C.w_m_bounds.1 (by linarith)
          _ ≤ (C.qm : ℝ) := C.Q_m_bounds.1
      have hmul := mul_le_mul_of_nonneg_right hQm_lo
        (mul_nonneg (Real.rpow_nonneg C.R_pos.le (1 / 2 : ℝ)) (by linarith : 0 ≤ r))
      have hsimpl : ((1 / 64 : ℝ) * C.R ^ (-1 / 2 : ℝ) / C.ρR) * (C.R ^ (1 / 2 : ℝ) * r) =
          (1 / 64 : ℝ) * (r / C.ρR) := by
        calc _ = (1 / 64 : ℝ) * (C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ)) * (r / C.ρR) := by ring
          _ = (1 / 64 : ℝ) * (r / C.ρR) := by rw [hprod, mul_one]
      linarith
    have hmin_le : min (C.qm : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) ≤
        (C.qm : ℝ) * (128 * min (1 : ℝ) (C.R ^ (1 / 2 : ℝ) * r)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 128),
        mul_min_of_nonneg _ _ hQm_p.le, le_min_iff]
      exact ⟨(min_le_left _ _).trans (by nlinarith), (min_le_right _ _).trans (by linarith)⟩
    exact hmin_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (C.min_one_rpow_half_mul hr_eff) (by norm_num)) hQm_p.le)
  have hmin_nn : 0 ≤ min (C.qm : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) :=
    le_min hQm_p.le (by positivity)
  calc ((@Finset.filter (Fin C.pm × Fin C.qm)
          (fun pq ↦ |C.cmCoord pq.1 pq.2 - z| ≤ r + C.ρR)
          (Classical.decPred _) Finset.univ).card : ℝ)
      ≤ min (C.pm : ℝ) (1 + 2 * (r + C.ρR + C.wm) / (1 / (2 * (C.pm : ℝ)))) *
          min (C.qm : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) := hts
    _ ≤ ((C.pm : ℝ) * (24 * C.R ^ (-min θ C.u))) *
          ((C.qm : ℝ) * (128 * C.R ^ (-max 0 (θ - 1 / 2)))) :=
        mul_le_mul ha_bd hb_bd hmin_nn (by positivity [C.R_pos])
    _ = ((C.pm : ℝ) * (C.qm : ℝ)) *
          (3072 * (C.R ^ (-min θ C.u) * C.R ^ (-max 0 (θ - 1 / 2)))) := by ring
    _ = ((C.pm : ℝ) * (C.qm : ℝ)) *
          (3072 * C.R ^ (-(min θ C.u + max 0 (θ - 1 / 2)))) := by
        rw [← Real.rpow_add C.R_pos]; congr 2; ring_nf

private lemma card_long_le (C : ShiftedCombScale) {z r θ : ℝ}
    (hr_lo : C.ρR ≤ r) (hr_eff : r ≤ C.R ^ (-θ)) :
    ((@Finset.filter (Fin C.P₁ × Fin C.Q₁)
        (fun pq ↦ |C.c1Coord pq.1 pq.2 - z| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ((C.P₁ : ℝ) * (C.Q₁ : ℝ)) *
        (2560 * C.R ^ (-(min θ C.p₁ + max 0 (θ - 1 / 2)))) := by
  have hP1_p : (0 : ℝ) < (C.P₁ : ℝ) := Nat.cast_pos.mpr C.P₁_pos
  have hQ1_p : (0 : ℝ) < (C.Q₁ : ℝ) := Nat.cast_pos.mpr C.Q₁_pos
  have hρ_pos := C.ρ_R_pos
  have hL : 0 ≤ r + C.ρR := by linarith
  have hts := card_twoScale_in_Icc_le C.x1Center C.c1Coord
    (Δ_a := C.H₁) (Δ_b := 4 * C.ρR) (w := C.w₁) (z := z) (L := r + C.ρR)
    C.H₁_pos (by linarith) C.w₁_pos.le hL
    (fun p q ↦ by
      rw [C.c₁_coord_def, add_sub_cancel_left, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
      exact C.q_mul_four_ρ_le_w₁ q)
    (fun p₁' p₂' hp ↦ C.x₁_center_sep hp)
    (fun p q₁ q₂ hq ↦ by
      have h1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
        have : (q₁.1 : ℤ) ≠ (q₂.1 : ℤ) := fun h ↦ hq (Fin.ext (by exact_mod_cast h))
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
      rw [C.c₁_coord_def, C.c₁_coord_def]
      rw [show C.x1Center p + (q₁.1 : ℝ) * (4 * C.ρR) - (C.x1Center p +
        (q₂.1 : ℝ) * (4 * C.ρR)) =
          ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * (4 * C.ρR) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < 4 * C.ρR)]
      exact le_mul_of_one_le_left (by linarith) h1)
  simp only [Fintype.card_fin] at hts
  have ha_bd : min (C.P₁ : ℝ) (1 + 2 * (r + C.ρR + C.w₁) / C.H₁) ≤
      (C.P₁ : ℝ) * (320 * C.R ^ (-min θ C.p₁)) := by
    have hHP_ge : (1 / 8 : ℝ) ≤ (C.P₁ : ℝ) * C.H₁ := (div_le_iff₀ C.H₁_pos).mp C.P₁_bounds.1
    have hP1_inv : (C.P₁ : ℝ)⁻¹ ≤ 192 * C.R ^ (-C.p₁) := by
      have h8pi : 8 + 4 * Real.pi ≤ 24 := by linarith [Real.pi_lt_four]
      have hH_le : C.H₁ ≤ 24 * C.R ^ (-C.p₁) :=
        C.H₁_bounds.2.2.trans (mul_le_mul_of_nonneg_right h8pi (Real.rpow_nonneg C.R_pos.le _))
      rw [inv_le_iff_one_le_mul₀ hP1_p]
      nlinarith [hHP_ge, hH_le, C.P₁_pos]
    have h1 : 1 + 2 * (r + C.ρR + C.w₁) / C.H₁ ≤ (C.P₁ : ℝ) * (32 * r + 288 * C.R ^ (-C.p₁)) := by
      have hwH : 2 * C.w₁ / C.H₁ ≤ 1 / 2 := by
        rw [div_le_iff₀ C.H₁_pos]; linarith [C.H₁_bounds.1]
      have hrH : 2 * (r + C.ρR) / C.H₁ ≤ 32 * (C.P₁ : ℝ) * r := by
        rw [div_le_iff₀ C.H₁_pos]; nlinarith [hHP_ge]
      have hP1_ge : 1 ≤ (C.P₁ : ℝ) * (192 * C.R ^ (-C.p₁)) := by
        rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hP1_p).mp hP1_inv
      have hsplit : 2 * (r + C.ρR + C.w₁) / C.H₁ = 2 * (r + C.ρR) / C.H₁ + 2 * C.w₁ / C.H₁ := by
        ring
      linarith
    have h2 : 32 * r + 288 * C.R ^ (-C.p₁) ≤ 320 * C.R ^ (-min θ C.p₁) := by
      have hr1 : r ≤ C.R ^ (-min θ C.p₁) :=
        hr_eff.trans (Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_left _ _)))
      have hp1 : C.R ^ (-C.p₁) ≤ C.R ^ (-min θ C.p₁) :=
        Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_right _ _))
      linarith
    exact (min_le_right _ _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hP1_p.le))
  have hb_bd : min (C.Q₁ : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) ≤
      (C.Q₁ : ℝ) * (8 * C.R ^ (-max 0 (θ - 1 / 2))) := by
    have hfrac : 1 + 2 * (r + C.ρR) / (4 * C.ρR) ≤ 8 * (C.Q₁ : ℝ) * (C.R ^ (1 / 2 : ℝ) * r) := by
      have h1 : 1 + 2 * (r + C.ρR) / (4 * C.ρR) ≤ 2 * (r / C.ρR) := by
        have hle1 : 1 ≤ r / C.ρR := (one_le_div hρ_pos).mpr hr_lo
        have heq : 2 * (r + C.ρR) / (4 * C.ρR) = (r / C.ρR) / 2 + 1 / 2 := by
          field_simp [hρ_pos.ne']; ring
        linarith
      have hprod : C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add C.R_pos]; norm_num
      have hQ1_lo : (1 / 4 : ℝ) * C.R ^ (-1 / 2 : ℝ) / C.ρR ≤ (C.Q₁ : ℝ) := by
        have h := C.Q₁_bounds.1; rw [C.w₁_eq] at h
        have heq : 2 * C.R ^ (-1 / 2 : ℝ) / (8 * C.ρR) =
          (1 / 4 : ℝ) * C.R ^ (-1 / 2 : ℝ) / C.ρR := by
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hQ1_lo
        (mul_nonneg (Real.rpow_nonneg C.R_pos.le (1 / 2 : ℝ)) (by linarith : 0 ≤ r))
      have hsimpl : ((1 / 4 : ℝ) * C.R ^ (-1 / 2 : ℝ) / C.ρR) * (C.R ^ (1 / 2 : ℝ) * r) =
          (1 / 4 : ℝ) * (r / C.ρR) := by
        calc _ = (1 / 4 : ℝ) * (C.R ^ (1 / 2 : ℝ) * C.R ^ (-1 / 2 : ℝ)) * (r / C.ρR) := by ring
          _ = (1 / 4 : ℝ) * (r / C.ρR) := by rw [hprod, mul_one]
      linarith
    have hmin_le : min (C.Q₁ : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) ≤
        (C.Q₁ : ℝ) * (8 * min (1 : ℝ) (C.R ^ (1 / 2 : ℝ) * r)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8),
        mul_min_of_nonneg _ _ hQ1_p.le, le_min_iff]
      exact ⟨(min_le_left _ _).trans (by nlinarith), (min_le_right _ _).trans (by linarith)⟩
    exact hmin_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (C.min_one_rpow_half_mul hr_eff) (by norm_num)) hQ1_p.le)
  have hmin_nn : 0 ≤ min (C.Q₁ : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) :=
    le_min hQ1_p.le (by positivity)
  calc ((@Finset.filter (Fin C.P₁ × Fin C.Q₁)
          (fun pq ↦ |C.c1Coord pq.1 pq.2 - z| ≤ r + C.ρR)
          (Classical.decPred _) Finset.univ).card : ℝ)
      ≤ min (C.P₁ : ℝ) (1 + 2 * (r + C.ρR + C.w₁) / C.H₁) *
          min (C.Q₁ : ℝ) (1 + 2 * (r + C.ρR) / (4 * C.ρR)) := hts
    _ ≤ ((C.P₁ : ℝ) * (320 * C.R ^ (-min θ C.p₁))) *
          ((C.Q₁ : ℝ) * (8 * C.R ^ (-max 0 (θ - 1 / 2)))) :=
        mul_le_mul ha_bd hb_bd hmin_nn (by positivity [C.R_pos])
    _ = ((C.P₁ : ℝ) * (C.Q₁ : ℝ)) *
          (2560 * (C.R ^ (-min θ C.p₁) * C.R ^ (-max 0 (θ - 1 / 2)))) := by ring
    _ = ((C.P₁ : ℝ) * (C.Q₁ : ℝ)) *
          (2560 * C.R ^ (-(min θ C.p₁ + max 0 (θ - 1 / 2)))) := by
        rw [← Real.rpow_add C.R_pos]; congr 2; ring_nf

private def c_comb_prefix (C : ShiftedCombScale) {k : ℕ} (j : Fin k) (q : ℕ)
    (b : Fin k → Fin C.S) : ℝ :=
  (2 * Real.pi / C.D₀) *
    ((q : ℝ) - ∑ r : Fin (j.1 + 1), ((b ⟨r.1, by omega⟩).1 : ℝ) / (C.S : ℝ) ^ (j.1 + 1 - r.1))

private lemma card_comb_prefix_le (C : ShiftedCombScale)
    (z_comb : Fin (C.d - 1) → ℝ) {r θ : ℝ}
    (hr_lo : C.ρR ≤ r) (hr_eff : r ≤ C.R ^ (-θ)) :
    ∀ (k : ℕ) (hk : k ≤ C.d - 1),
      ((@Finset.filter ((Fin k → Fin C.qComb) × (Fin k → Fin C.S))
          (fun qb ↦ ∀ j : Fin k, |C.c_comb_prefix j (C.qLo + (qb.1 j).1) qb.2 -
            z_comb ⟨j.1, by omega⟩| ≤ r + C.ρR)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤
        (((C.qComb : ℝ) * (C.S : ℝ)) * (192 * C.R ^ (-min θ (C.ρ + C.κ)))) ^ k := by
  classical
  have hQ_p : (0 : ℝ) < (C.qComb : ℝ) := Nat.cast_pos.mpr C.Q_comb_pos
  have hS_p : (0 : ℝ) < (C.S : ℝ) := Nat.cast_pos.mpr C.S_pos
  have hSD_ge : (1 / 2 : ℝ) * C.R ^ (C.ρ + C.κ) ≤ (C.S : ℝ) * C.D₀ := by
    have h1 := mul_le_mul_of_nonneg_right C.S_bounds.1 C.D₀_pos.le
    rw [C.D₀_def, mul_assoc, ← Real.rpow_add C.R_pos, add_comm C.κ C.ρ] at h1; exact h1
  have hSD_inv : ((C.S : ℝ) * C.D₀)⁻¹ ≤ 2 * C.R ^ (-(C.ρ + C.κ)) := by
    have hprod : C.R ^ (C.ρ + C.κ) * C.R ^ (-(C.ρ + C.κ)) = 1 := by
      rw [← Real.rpow_add C.R_pos]; simp
    rw [inv_le_iff_one_le_mul₀ (mul_pos hS_p C.D₀_pos)]
    nlinarith [hSD_ge, hprod, Real.rpow_pos_of_pos C.R_pos (-(C.ρ + C.κ))]
  have hQS_lo : (C.S : ℝ) * C.D₀ / (16 * Real.pi) ≤ (C.qComb : ℝ) * (C.S : ℝ) := by
    have := mul_le_mul_of_nonneg_right C.Q_comb_bounds.1 hS_p.le
    linarith [show C.D₀ / (16 * Real.pi) * (C.S : ℝ) = (C.S : ℝ) * C.D₀ / (16 * Real.pi) by ring]
  have hQS' : (C.S : ℝ) * C.D₀ ≤ (C.qComb : ℝ) * (C.S : ℝ) * (16 * Real.pi) :=
    (div_le_iff₀ (by positivity [Real.pi_pos])).mp hQS_lo
  let B : ℝ := ((C.qComb : ℝ) * (C.S : ℝ)) * (192 * C.R ^ (-min θ (C.ρ + C.κ)))
  have hB_ge : 1 + 2 * (r + C.ρR) / (2 * Real.pi / ((C.S : ℝ) * C.D₀)) ≤ B := by
    have hr0 : 0 ≤ r := le_trans C.ρ_R_pos.le hr_lo
    have hSDp : 0 ≤ (C.S : ℝ) * C.D₀ := by positivity [C.D₀_pos]
    have h1 : 1 + 2 * (r + C.ρR) / (2 * Real.pi / ((C.S : ℝ) * C.D₀)) ≤
        1 + (C.S : ℝ) * C.D₀ * r := by
      have heq : 2 * (r + C.ρR) / (2 * Real.pi / ((C.S : ℝ) * C.D₀)) =
          (r + C.ρR) * ((C.S : ℝ) * C.D₀) / Real.pi := by
        field_simp [Real.pi_ne_zero, hS_p.ne', C.D₀_pos.ne']
      rw [heq]
      have h2 : (r + C.ρR) * ((C.S : ℝ) * C.D₀) / Real.pi ≤ (C.S : ℝ) * C.D₀ * r := by
        rw [div_le_iff₀ Real.pi_pos]
        have h2r : (r + C.ρR) * ((C.S : ℝ) * C.D₀) ≤ 2 * r * ((C.S : ℝ) * C.D₀) :=
          mul_le_mul_of_nonneg_right (by linarith) hSDp
        have h3r : 2 * r * ((C.S : ℝ) * C.D₀) ≤ Real.pi * r * ((C.S : ℝ) * C.D₀) := by
          have : 2 * r ≤ Real.pi * r :=
            mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hr0
          exact mul_le_mul_of_nonneg_right this hSDp
        linarith
      linarith
    have h2 : 1 + (C.S : ℝ) * C.D₀ * r ≤
        ((C.qComb : ℝ) * (C.S : ℝ)) * (32 * Real.pi * C.R ^ (-(C.ρ + C.κ)) +
          16 * Real.pi * r) := by
      have hQS_1 : 1 ≤ ((C.qComb : ℝ) * (C.S : ℝ)) * (32 * Real.pi * C.R ^ (-(C.ρ + C.κ))) := by
        have hSD1 : 1 ≤ (2 * C.R ^ (-(C.ρ + C.κ))) * ((C.S : ℝ) * C.D₀) :=
          (inv_le_iff_one_le_mul₀ (mul_pos hS_p C.D₀_pos)).mp hSD_inv
        nlinarith [hQS', Real.rpow_pos_of_pos C.R_pos (-(C.ρ + C.κ))]
      have hQS_r : (C.S : ℝ) * C.D₀ * r ≤ ((C.qComb : ℝ) * (C.S : ℝ)) * (16 * Real.pi * r) := by
        nlinarith [hQS']
      linarith
    have h3 : 32 * Real.pi * C.R ^ (-(C.ρ + C.κ)) + 16 * Real.pi * r ≤
        192 * C.R ^ (-min θ (C.ρ + C.κ)) := by
      have hr1 : r ≤ C.R ^ (-min θ (C.ρ + C.κ)) :=
        hr_eff.trans (Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_left _ _)))
      have hq1 : C.R ^ (-(C.ρ + C.κ)) ≤ C.R ^ (-min θ (C.ρ + C.κ)) :=
        Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg (min_le_right _ _))
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.pi_pos, Real.rpow_pos_of_pos C.R_pos (-(C.ρ + C.κ))]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  intro k
  induction k with
  | zero =>
    intro _
    have hle : (@Finset.filter ((Fin 0 → Fin C.qComb) × (Fin 0 → Fin C.S))
        (fun qb ↦ ∀ j : Fin 0, |C.c_comb_prefix j (C.qLo + (qb.1 j).1) qb.2 -
          z_comb ⟨j.1, by omega⟩| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ).card ≤ 1 := by
      calc _ ≤ Fintype.card ((Fin 0 → Fin C.qComb) × (Fin 0 → Fin C.S)) := Finset.card_le_univ _
        _ = 1 := by simp
    have hler : ((@Finset.filter ((Fin 0 → Fin C.qComb) × (Fin 0 → Fin C.S))
        (fun qb ↦ ∀ j : Fin 0, |C.c_comb_prefix j (C.qLo + (qb.1 j).1) qb.2 -
          z_comb ⟨j.1, by omega⟩| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 := by exact_mod_cast hle
    exact hler.trans_eq (pow_zero _).symm
  | succ k ih =>
    intro hk
    let S_all := @Finset.filter ((Fin (k + 1) → Fin C.qComb) × (Fin (k + 1) → Fin C.S))
      (fun qb ↦ ∀ j : Fin (k + 1), |C.c_comb_prefix j (C.qLo + (qb.1 j).1) qb.2 -
        z_comb ⟨j.1, by omega⟩| ≤ r + C.ρR)
      (Classical.decPred _) Finset.univ
    let S_pre := @Finset.filter ((Fin k → Fin C.qComb) × (Fin k → Fin C.S))
      (fun qb ↦ ∀ j : Fin k, |C.c_comb_prefix j (C.qLo + (qb.1 j).1) qb.2 -
        z_comb ⟨j.1, by omega⟩| ≤ r + C.ρR)
      (Classical.decPred _) Finset.univ
    let stepVal : (Fin k → Fin C.S) → Fin C.qComb × Fin C.S → ℝ := fun b_pre p ↦
      (2 * Real.pi / C.D₀) * (((C.qLo + p.1.1 : ℕ) : ℝ) -
        ((∑ r' : Fin k, ((b_pre r').1 : ℝ) / (C.S : ℝ) ^ (k + 1 - r'.1)) +
          (p.2.1 : ℝ) / (C.S : ℝ)))
    let fiber : ((Fin k → Fin C.qComb) × (Fin k → Fin C.S)) → Finset (Fin C.qComb × Fin C.S) :=
      fun qb_pre ↦ @Finset.filter (Fin C.qComb × Fin C.S)
        (fun p ↦ |stepVal qb_pre.2 p - z_comb ⟨k, by omega⟩| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ
    have hfiber_bd : ∀ qb_pre, ((fiber qb_pre).card : ℝ) ≤ B := fun qb_pre ↦ by
      let c_pre : ℝ := ∑ r' : Fin k, ((qb_pre.2 r').1 : ℝ) / (C.S : ℝ) ^ (k + 1 - r'.1)
      have hsep : ∀ p₁ p₂ : Fin C.qComb × Fin C.S, p₁ ≠ p₂ →
          2 * Real.pi / ((C.S : ℝ) * C.D₀) ≤ |stepVal qb_pre.2 p₁ - stepVal qb_pre.2 p₂| :=
        fun p₁ p₂ hne ↦ by
          have heq : stepVal qb_pre.2 p₁ - stepVal qb_pre.2 p₂ =
              (2 * Real.pi / C.D₀) * ((p₁.1.1 : ℝ) - (c_pre + (p₁.2.1 : ℝ) / (C.S : ℝ))) -
                (2 * Real.pi / C.D₀) * ((p₂.1.1 : ℝ) - (c_pre + (p₂.2.1 : ℝ) / (C.S : ℝ))) := by
            dsimp [stepVal, c_pre]; push_cast; ring
          rw [heq]; exact comb_digit_sep C.S_pos C.D₀_pos hne
      exact (card_separated_in_Icc_le (stepVal qb_pre.2)
        (div_pos (by positivity [Real.pi_pos]) (mul_pos hS_p C.D₀_pos))
        (by linarith [C.ρ_R_pos]) hsep).trans hB_ge
    have hcard_le : S_all.card ≤ (S_pre.sigma fiber).card := by
      refine Finset.card_le_card_of_injOn
        (fun qb ↦ ⟨(fun j ↦ qb.1 j.castSucc, fun j ↦ qb.2 j.castSucc),
          (qb.1 (Fin.last k), qb.2 (Fin.last k))⟩)
        (fun qb hqb ↦ ?_) (fun qb₁ _ qb₂ _ heq ↦ ?_)
      · have hcond := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hqb).2
        refine Finset.mem_sigma.mpr
          ⟨(@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩,
            (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · simpa [c_comb_prefix] using hcond j.castSucc
        · have hlast := hcond (Fin.last k)
          have hval : C.c_comb_prefix (Fin.last k) (C.qLo + (qb.1 (Fin.last k)).1) qb.2 =
              stepVal (fun j ↦ qb.2 j.castSucc) (qb.1 (Fin.last k), qb.2 (Fin.last k)) := by
            dsimp [c_comb_prefix, stepVal]
            rw [Fin.sum_univ_castSucc]
            simp [Fin.val_last]
          simpa [hval] using hlast
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hq_pre, hb_pre⟩, hq_last, hb_last⟩
        refine Prod.ext (funext fun j ↦ Fin.lastCases hq_last (fun j' ↦ congrFun hq_pre j') j)
          (funext fun j ↦ Fin.lastCases hb_last (fun j' ↦ congrFun hb_pre j') j)
    have hsigma : ((S_pre.sigma fiber).card : ℝ) = ∑ qb ∈ S_pre, ((fiber qb).card : ℝ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    have hB_nn : 0 ≤ B := by positivity [C.R_pos]
    calc (S_all.card : ℝ) ≤ ((S_pre.sigma fiber).card : ℝ) := by exact_mod_cast hcard_le
      _ = ∑ qb ∈ S_pre, ((fiber qb).card : ℝ) := hsigma
      _ ≤ ∑ _qb ∈ S_pre, B := Finset.sum_le_sum fun qb _ ↦ hfiber_bd qb
      _ = (S_pre.card : ℝ) * B := by simp
      _ ≤ B ^ k * B := mul_le_mul_of_nonneg_right (ih (by omega)) hB_nn
      _ = B ^ (k + 1) := by ring

private lemma frostman_count_le (C : ShiftedCombScale)
    (z : EuclideanSpace ℝ (Fin C.n)) {r : ℝ} (hr_lo : C.ρR ≤ r) (hr_hi : r ≤ 1) :
    ((@Finset.filter (Fin C.cubeFamily.card)
        (fun i ↦ (closedInfCube (C.cubeFamily.center i) C.cubeFamily.radius ∩
          closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      frostmanConst C.n C.m C.α' * (C.cubeFamily.card : ℝ) * r ^ C.α' := by
  classical
  rcases eq_or_lt_of_le hr_hi with rfl | hr_lt
  · rw [Real.one_rpow, mul_one]
    have hle : ((@Finset.filter (Fin C.cubeFamily.card)
        (fun i ↦ (closedInfCube (C.cubeFamily.center i) C.cubeFamily.radius ∩
          closedInfCube z 1).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ (C.cubeFamily.card : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hC1 : 1 ≤ frostmanConst C.n C.m C.α' := frostmanConst_ge_one C.n C.m C.hα'0
    nlinarith [Nat.cast_nonneg (α := ℝ) C.cubeFamily.card]
  · let r_eff : ℝ := max r (C.R ^ (-1 : ℝ))
    have hR_gt1 : 1 < C.R := by linarith [C.hR64]
    have hlogR : 0 < Real.log C.R := Real.log_pos hR_gt1
    have hr_eff_pos : 0 < r_eff :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos C.R_pos _) (le_max_right _ _)
    have hr_eff_lt1 : r_eff < 1 := max_lt hr_lt (by
      rw [Real.rpow_neg_one]; exact inv_lt_one_of_one_lt₀ hR_gt1)
    let θ : ℝ := -Real.log r_eff / Real.log C.R
    have hθ_pos : 0 < θ := div_pos (neg_pos.mpr (Real.log_neg hr_eff_pos hr_eff_lt1)) hlogR
    have hθ_le1 : θ ≤ 1 := by
      rw [div_le_one hlogR]
      have h1 : -Real.log C.R ≤ Real.log r_eff := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos C.R_pos _) (le_max_right r (C.R ^ (-1 : ℝ)))
        rwa [Real.log_rpow C.R_pos, neg_one_mul] at h
      linarith
    have hR_θ : C.R ^ (-θ) = r_eff := by
      rw [Real.rpow_def_of_pos C.R_pos]
      have heq : Real.log C.R * -θ = Real.log r_eff := by dsimp [θ]; field_simp [hlogR.ne']
      rw [heq, Real.exp_log hr_eff_pos]
    have hr_le_eff : r ≤ C.R ^ (-θ) := hR_θ.symm ▸ le_max_left _ _
    let Sm_coord : Fin C.m → Finset (Fin C.pm × Fin C.qm) := fun l ↦
      @Finset.filter (Fin C.pm × Fin C.qm)
        (fun pq ↦ |C.cmCoord pq.1 pq.2 - z (shiftedCombSplitEquiv C.hmn (Sum.inl l))| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ
    let Sm : Finset (Fin C.m → Fin C.pm × Fin C.qm) := Fintype.piFinset Sm_coord
    let S1 : Finset (Fin C.P₁ × Fin C.Q₁) :=
      @Finset.filter (Fin C.P₁ × Fin C.Q₁)
        (fun pq ↦ |C.c1Coord pq.1 pq.2 -
          z (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ())))| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ
    let Scomb : Finset ((Fin (C.d - 1) → Fin C.qComb) × (Fin (C.d - 1) → Fin C.S)) :=
      @Finset.filter ((Fin (C.d - 1) → Fin C.qComb) × (Fin (C.d - 1) → Fin C.S))
        (fun qb ↦ ∀ j : Fin (C.d - 1),
          |C.c_comb_prefix j (C.qLo + (qb.1 j).1) qb.2 -
            z (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j)))| ≤ r + C.ρR)
        (Classical.decPred _) Finset.univ
    have hcard_prod : (@Finset.filter (Fin C.cubeFamily.card)
        (fun i ↦ (closedInfCube (C.cubeFamily.center i) C.cubeFamily.radius ∩
          closedInfCube z r).Nonempty)
        (Classical.decPred _) Finset.univ).card ≤ (Sm ×ˢ (S1 ×ˢ Scomb)).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ (Fintype.equivFin (Idx C)).symm i)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Fintype.equivFin (Idx C)).symm.injective h)
      rcases (Finset.mem_filter.mp hi).2 with ⟨y, hy1, hy2⟩
      have hcoord : ∀ k : Fin C.n,
          |C.rawCenter ((Fintype.equivFin (Idx C)).symm i) k - z k| ≤ r + C.ρR := fun k ↦ by
        have h1 := mem_closedInfCube_iff.mp hy1 k
        have h2 := mem_closedInfCube_iff.mp hy2 k
        simp only [cubeFamily_center, cubeFamily_radius] at h1
        have htri := abs_sub_le (C.rawCenter ((Fintype.equivFin (Idx C)).symm i) k) (y k) (z k)
        rw [abs_sub_comm (C.rawCenter _ k) (y k)] at htri
        linarith
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun l ↦ ?_,
        Finset.mem_product.mpr ⟨(@Finset.mem_filter _ _ (Classical.decPred _)).mpr
            ⟨Finset.mem_univ _, ?_⟩,
          (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
            ⟨Finset.mem_univ _, fun j ↦ ?_⟩⟩⟩
      · refine (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [C.rawCenter_inl] using hcoord (shiftedCombSplitEquiv C.hmn (Sum.inl l))
      · simpa [C.rawCenter_long] using hcoord (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ())))
      · simpa [C.rawCenter_comb, C.c_comb_def, c_comb_prefix, C.θ_shift_def] using
          hcoord (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j)))
    have hSm_bd : (Sm.card : ℝ) ≤ ((C.pm : ℝ) * (C.qm : ℝ)) ^ C.m *
        ((3072 : ℝ) ^ C.m * C.R ^ (-((C.m : ℝ) * (min θ C.u + max 0 (θ - 1 / 2))))) := by
      have hpi : (Sm.card : ℝ) = ∏ l : Fin C.m, ((Sm_coord l).card : ℝ) := by
        dsimp [Sm]; rw [Fintype.card_piFinset]; push_cast; rfl
      rw [hpi]
      calc ∏ l : Fin C.m, ((Sm_coord l).card : ℝ)
          ≤ ∏ _l : Fin C.m, (((C.pm : ℝ) * (C.qm : ℝ)) *
              (3072 * C.R ^ (-(min θ C.u + max 0 (θ - 1 / 2))))) :=
            prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ Nat.cast_nonneg _)
              (fun l _ ↦ C.card_m_coord_le hr_lo hr_le_eff)
        _ = (((C.pm : ℝ) * (C.qm : ℝ)) *
              (3072 * C.R ^ (-(min θ C.u + max 0 (θ - 1 / 2))))) ^ C.m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ((C.pm : ℝ) * (C.qm : ℝ)) ^ C.m *
              ((3072 : ℝ) ^ C.m * C.R ^ (-((C.m : ℝ) * (min θ C.u + max 0 (θ - 1 / 2))))) := by
            rw [mul_pow, mul_pow (3072 : ℝ), ← Real.rpow_natCast (C.R ^ _) C.m,
              ← Real.rpow_mul C.R_pos.le]
            congr 2; ring_nf
    have hS1_bd := C.card_long_le
      (z := z (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inl ())))) hr_lo hr_le_eff
    have hScomb_bd : (Scomb.card : ℝ) ≤ ((C.qComb : ℝ) * (C.S : ℝ)) ^ (C.d - 1) *
        ((192 : ℝ) ^ (C.d - 1) * C.R ^ (-(((C.d - 1 : ℕ) : ℝ) * min θ (C.ρ + C.κ)))) := by
      have h := C.card_comb_prefix_le
        (fun j ↦ z (shiftedCombSplitEquiv C.hmn (Sum.inr (Sum.inr j)))) hr_lo hr_le_eff (C.d - 1)
        le_rfl
      have hpow : (((C.qComb : ℝ) * (C.S : ℝ)) * (192 * C.R ^ (-min θ (C.ρ + C.κ)))) ^ (C.d - 1) =
          ((C.qComb : ℝ) * (C.S : ℝ)) ^ (C.d - 1) *
            ((192 : ℝ) ^ (C.d - 1) * C.R ^ (-(((C.d - 1 : ℕ) : ℝ) * min θ (C.ρ + C.κ)))) := by
        rw [mul_pow, mul_pow (192 : ℝ), ← Real.rpow_natCast (C.R ^ _) (C.d - 1),
          ← Real.rpow_mul C.R_pos.le]
        congr 2; ring_nf
      exact h.trans_eq hpow
    have hF_card := C.cubeFamily_card_real
    have hexp_sum : C.R ^ (-((C.m : ℝ) * (min θ C.u + max 0 (θ - 1 / 2)))) *
        C.R ^ (-(min θ C.p₁ + max 0 (θ - 1 / 2))) *
        C.R ^ (-(((C.d - 1 : ℕ) : ℝ) * min θ (C.ρ + C.κ))) =
        C.R ^ (-shiftedCombDecayExp C.n C.m C.cm C.ρ C.κ θ) := by
      rw [← Real.rpow_add C.R_pos, ← Real.rpow_add C.R_pos]
      congr 1; rw [shiftedCombDecayExp_def, C.u_def, C.p₁_def, C.d_def]; ring
    have hfrost_rpow : C.R ^ (-shiftedCombDecayExp C.n C.m C.cm C.ρ C.κ θ) ≤
        (64 : ℝ) ^ C.α' * r ^ C.α' := by
      have hfrost := C.hα'_frost θ ⟨hθ_pos, hθ_le1⟩
      have hreff_le : r_eff ≤ 64 * r := max_le (by linarith [C.ρ_R_pos]) (by
        have h1 : C.R ^ (-1 : ℝ) = 64 * (1 / (64 * C.R)) := by
          rw [Real.rpow_neg_one]; field_simp [C.R_pos.ne']
        linarith [C.ρ_R_bounds.1])
      calc C.R ^ (-shiftedCombDecayExp C.n C.m C.cm C.ρ C.κ θ)
          ≤ C.R ^ (-(C.α' * θ)) :=
            Real.rpow_le_rpow_of_exponent_le C.R_ge_one (neg_le_neg hfrost)
        _ = (C.R ^ (-θ)) ^ C.α' := by rw [← Real.rpow_mul C.R_pos.le]; congr 1; ring
        _ = r_eff ^ C.α' := by rw [hR_θ]
        _ ≤ (64 * r) ^ C.α' := Real.rpow_le_rpow hr_eff_pos.le hreff_le C.hα'0.le
        _ = (64 : ℝ) ^ C.α' * r ^ C.α' := Real.mul_rpow (by norm_num) (le_trans C.ρ_R_pos.le hr_lo)
    have hprod_card : ((Sm ×ˢ (S1 ×ˢ Scomb)).card : ℝ) =
        (Sm.card : ℝ) * ((S1.card : ℝ) * (Scomb.card : ℝ)) := by
      simp only [Finset.card_product, Nat.cast_mul]
    calc ((@Finset.filter (Fin C.cubeFamily.card)
            (fun i ↦ (closedInfCube (C.cubeFamily.center i) C.cubeFamily.radius ∩
              closedInfCube z r).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ)
        ≤ ((Sm ×ˢ (S1 ×ˢ Scomb)).card : ℝ) := by exact_mod_cast hcard_prod
      _ = (Sm.card : ℝ) * ((S1.card : ℝ) * (Scomb.card : ℝ)) := hprod_card
      _ ≤ (((C.pm : ℝ) * (C.qm : ℝ)) ^ C.m *
            ((3072 : ℝ) ^ C.m * C.R ^ (-((C.m : ℝ) * (min θ C.u + max 0 (θ - 1 / 2)))))) *
          ((((C.P₁ : ℝ) * (C.Q₁ : ℝ)) *
            (2560 * C.R ^ (-(min θ C.p₁ + max 0 (θ - 1 / 2))))) *
          (((C.qComb : ℝ) * (C.S : ℝ)) ^ (C.d - 1) *
            ((192 : ℝ) ^ (C.d - 1) * C.R ^ (-(((C.d - 1 : ℕ) : ℝ) * min θ (C.ρ + C.κ)))))) := by
          gcongr
      _ = ((3072 : ℝ) ^ C.m * 2560 * (192 : ℝ) ^ (C.n - C.m - 1)) * (C.cubeFamily.card : ℝ) *
            C.R ^ (-shiftedCombDecayExp C.n C.m C.cm C.ρ C.κ θ) := by
          rw [hF_card, ← hexp_sum, C.d_sub_one_eq]; ring
      _ ≤ ((3072 : ℝ) ^ C.m * 2560 * (192 : ℝ) ^ (C.n - C.m - 1)) * (C.cubeFamily.card : ℝ) *
            ((64 : ℝ) ^ C.α' * r ^ C.α') := by
          gcongr
      _ = frostmanConst C.n C.m C.α' * (C.cubeFamily.card : ℝ) * r ^ C.α' := by
          dsimp [frostmanConst]; ring

end ShiftedCombScale

/-! ### Section 3: Main Theorem -/

/-- **Unified Base-$S$ Shifted-Comb Product Wave-Packet Family**: for any $n \ge m + 2$,
Sobolev regularity $s > 0$ below the shifted-comb energy threshold, and Frostman exponent
$\alpha' > 0$ below `shiftedCombDecayExp` on $(0, 1]$, there exists a uniform counting constant
$C_0 > 0$ such that for every energy tolerance $\eta > 0$, time horizon $\delta > 0$, and
maximum radius $r_{\max} > 0$, one can construct a separated single-scale cube family $F$ with
radius $\le r_{\max}$ and finitely many integrable frequency packets
$f : \mathrm{Fin}\, K \to \mathrm{PaperLib.DispersiveDivergence.DispersiveSobolevSpace}\; n\; s$
having total squared $H^s$-norm $< \eta$, small-time Schrödinger amplitude $> 1$ on every cube of
$F$, and the $\alpha'$-Frostman cube-counting bound at every radius $r \in [F.\mathrm{radius},
  1]$. -/
theorem exists_singleScale_shiftedComb_family {n m : ℕ} (hmn : m + 2 ≤ n)
    {s c_m ρ κ α' : ℝ}
    (hs0 : 0 < s)
    (hcm0 : 0 ≤ c_m) (hcm_zero : m = 0 → c_m = 0)
    (hcm_hi : 1 ≤ m → c_m / (m : ℝ) ≤ 1 / 2)
    (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1)
    (hκ0 : 0 ≤ κ) (hκ_hi : κ < 1 - ρ)
    (hκ_time : 0 < κ → ((n - m - 1 : ℕ) : ℝ) * κ < 2 * ρ - 3 / 2)
    (hhs : 2 * s < ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ))
    (hα'0 : 0 < α')
    (hα'_frost : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, α' * θ ≤ shiftedCombDecayExp n m c_m ρ κ θ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (η δ r_max : ℝ), 0 < η → 0 < δ → 0 < r_max →
        ∃ (F : SingleScaleCubeFamily n) (K : ℕ)
          (f : Fin K → DispersiveSobolevSpace n s),
          F.radius ≤ r_max ∧
          (∀ j : Fin K, Integrable (f j : EuclideanSpace ℝ (Fin n) → ℂ) volume) ∧
          (∑ j : Fin K, ‖f j‖ ^ 2) < η ∧
          (∀ i : Fin F.card, ∀ x ∈ closedInfCube (F.center i) F.radius,
            ∃ (j : Fin K) (t : ℝ), |t| < δ ∧
              1 < ‖((2 * Real.pi) ^ n : ℝ)⁻¹ •
                ∫ ξ : EuclideanSpace ℝ (Fin n),
                  Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * f j ξ‖) ∧
          (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), F.radius ≤ r → r ≤ 1 →
            ((@Finset.filter (Fin F.card)
              (fun i ↦ (closedInfCube (F.center i) F.radius ∩ closedInfCube z r).Nonempty)
              (Classical.decPred _) Finset.univ).card : ℝ) ≤
              C₀ * (F.card : ℝ) * r ^ α') := by
  refine ⟨ShiftedCombScale.frostmanConst n m α',
    lt_of_lt_of_le zero_lt_one (ShiftedCombScale.frostmanConst_ge_one n m hα'0), ?_⟩
  intro η δ r_max hη hδ hrmax
  let p₁ : ℝ := min (2 * ρ - 1 - ((n - m - 1 : ℕ) : ℝ) * κ) (1 / 2)
  have hp₁_pos : 0 < p₁ := by
    refine lt_min ?_ (by norm_num)
    rcases eq_or_lt_of_le hκ0 with hκ | hκ
    · rw [← hκ]; linarith
    · linarith [hκ_time hκ]
  let E_pos : ℝ := ((m + 1 : ℕ) : ℝ) / 2 - c_m + ((n - m - 1 : ℕ) : ℝ) * (1 - ρ) - 2 * s
  have hE_pos : 0 < E_pos := by dsimp [E_pos]; linarith
  have hCsob_pos : 0 < ShiftedCombScale.sobolevConst n m s :=
    ShiftedCombScale.sobolevConst_pos (by omega) s
  let R₁ : ℝ := max 64 (max (1 / δ) (1 / (32 * r_max)))
  let R₂ : ℝ := max (max 1 ((8 : ℝ) ^ (1 / (1 - ρ))))
    (max (max 1 ((32 * Real.pi) ^ (1 / ρ)))
      (max (max 1 ((16 * (8 + 4 * Real.pi)) ^ (1 / p₁)))
        (max 1 ((ShiftedCombScale.sobolevConst n m s / η) ^ (1 / E_pos)))))
  let R₃ : ℝ := if _hκ : 0 < κ then
      max (max 1 ((2 : ℝ) ^ (1 / κ)))
        (max (max 1 ((8 : ℝ) ^ (1 / (1 - ρ - κ))))
          (max 1 (Real.pi ^ (1 / (2 * ρ - 3 / 2 - ((n - m - 1 : ℕ) : ℝ) * κ)))))
    else 1
  let R : ℝ := max R₁ (max R₂ R₃) + 1
  have hR_gt1 : R₁ < R := by dsimp [R]; linarith [le_max_left R₁ (max R₂ R₃)]
  have hR_gt2 : R₂ < R := by
    dsimp [R]; linarith [le_trans (le_max_left R₂ R₃) (le_max_right R₁ (max R₂ R₃))]
  have hR_gt3 : R₃ < R := by
    dsimp [R]; linarith [le_trans (le_max_right R₂ R₃) (le_max_right R₁ (max R₂ R₃))]
  have hR64 : 64 ≤ R := (le_max_left _ _).trans hR_gt1.le
  have hR_pos : 0 < R := by linarith
  have hR_δ : 1 / δ < R := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hR_gt1
  have hR_rmax : 1 / (32 * r_max) ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR_gt1.le
  have hR_1mρ : 8 ≤ R ^ (1 - ρ) :=
    (rpow_gt_of_gt_max (by linarith : 0 < 1 - ρ) (by norm_num : (0 : ℝ) < 8)
      (lt_of_le_of_lt (le_max_left _ _) hR_gt2)).le
  have hR_ρ : 32 * Real.pi ≤ R ^ ρ :=
    (rpow_gt_of_gt_max (by linarith : 0 < ρ) (by positivity [Real.pi_pos])
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hR_gt2)).le
  have hR_p₁ : 16 * (8 + 4 * Real.pi) ≤ R ^ p₁ :=
    (rpow_gt_of_gt_max hp₁_pos (by positivity [Real.pi_pos])
      (lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        hR_gt2)).le
  have hR_sob : ShiftedCombScale.sobolevConst n m s / η < R ^ E_pos :=
    rpow_gt_of_gt_max hE_pos (div_pos hCsob_pos hη)
      (lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        hR_gt2)
  have hR_κ : 0 < κ → 2 ≤ R ^ κ := fun hκ ↦ (rpow_gt_of_gt_max hκ (by norm_num)
    (lt_of_le_of_lt (by simp only [R₃, hκ, ↓reduceDIte]; exact le_max_left _ _) hR_gt3)).le
  have hR_κ_gap : 0 < κ → 8 ≤ R ^ (1 - ρ - κ) := fun hκ ↦ (rpow_gt_of_gt_max (by linarith)
    (by norm_num) (lt_of_le_of_lt (by
      simp only [R₃, hκ, ↓reduceDIte]; exact (le_max_left _ _).trans (le_max_right _ _)) hR_gt3)).le
  have hR_κ_time : 0 < κ →
      (Real.pi / 16) * R ^ (3 / 2 + ((n - m - 1 : ℕ) : ℝ) * κ - 2 * ρ) ≤ 1 / 16 := fun hκ ↦ by
    have ha : 0 < 2 * ρ - 3 / 2 - ((n - m - 1 : ℕ) : ℝ) * κ := by linarith [hκ_time hκ]
    have hpi : Real.pi < R ^ (2 * ρ - 3 / 2 - ((n - m - 1 : ℕ) : ℝ) * κ) :=
      rpow_gt_of_gt_max ha Real.pi_pos (lt_of_le_of_lt (by
        simp only [R₃, hκ, ↓reduceDIte]; exact (le_max_right _ _).trans (le_max_right _ _)) hR_gt3)
    have hprod : R ^ (2 * ρ - 3 / 2 - ((n - m - 1 : ℕ) : ℝ) * κ) *
        R ^ (3 / 2 + ((n - m - 1 : ℕ) : ℝ) * κ - 2 * ρ) = 1 := by
      rw [← Real.rpow_add hR_pos]; ring_nf; exact Real.rpow_zero R
    nlinarith [Real.rpow_pos_of_pos hR_pos (3 / 2 + ((n - m - 1 : ℕ) : ℝ) * κ - 2 * ρ)]
  let C : ShiftedCombScale :=
    { n, m, hmn, s, cm := c_m, ρ, κ, α', R, hs0, hcm0, hcm_zero, hcm_hi, hρ_lo, hρ_hi, hκ0, hκ_hi,
      hκ_time, hα'0, hα'_frost, hR64, hR_1mρ, hR_ρ, hR_p₁, hR_κ, hR_κ_gap, hR_κ_time }
  obtain ⟨f, hf_int, hf_norm, hf_cover⟩ := C.exists_packets_and_cover
  refine ⟨C.cubeFamily, Fintype.card (Fin C.m → Fin C.pm), f, ?_, hf_int, ?_, ?_,
    fun z _ hr_lo hr_hi ↦ C.frostman_count_le z hr_lo hr_hi⟩
  · exact C.ρ_R_bounds.2.trans ((div_le_iff₀ (by positivity)).mpr
      (by have := (div_le_iff₀ (by positivity : 0 < 32 * r_max)).mp hR_rmax; linarith))
  · have hprod : R ^ E_pos * R ^ (-E_pos) = 1 := by rw [← Real.rpow_add hR_pos]; simp
    have hlt_η : ShiftedCombScale.sobolevConst n m s * R ^ (-E_pos) < η := by
      have h1 : ShiftedCombScale.sobolevConst n m s < R ^ E_pos * η := (div_lt_iff₀ hη).mp hR_sob
      nlinarith [hprod, Real.rpow_pos_of_pos hR_pos (-E_pos)]
    have heq_exp : 2 * C.s - (((C.m + 1 : ℕ) : ℝ) / 2 - C.cm +
        ((C.d - 1 : ℕ) : ℝ) * (1 - C.ρ)) = -E_pos := by rw [C.d_def]; dsimp [C, E_pos]; ring
    exact hf_norm.trans_lt (heq_exp ▸ hlt_η)
  · intro i x hx
    obtain ⟨j, t, ht, hamp⟩ := hf_cover i x hx
    exact ⟨j, t, ht.trans_lt ((div_lt_iff₀ hR_pos).mpr
      (by have := (div_lt_iff₀ hδ).mp hR_δ; linarith)), hamp⟩

end

end

end PaperLib.DispersiveDivergence
